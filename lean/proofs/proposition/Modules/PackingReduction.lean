import PackingCover
import PackingMetric
import PackingTerminals

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A repeated length-two path between two cubic vertices. -/
def CubicTwin (a b : V) : Prop :=
  a ≠ b ∧ (∀ z, G.Adj a z ↔ G.Adj b z) ∧
    ∃ u v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧ NeighborPair G a u v

omit [DecidableEq V] in
theorem CubicTwin.symm {a b : V} (h : CubicTwin G a b) : CubicTwin G b a := by
  obtain ⟨ne, same, u, v, uv, uc, vc, pair⟩ := h
  exact ⟨ne.symm, fun z => (same z).symm, u, v, uv, uc, vc, fun z => (same z).symm.trans (pair z)⟩

theorem CubicTwin.degree_eq_two {a b : V} (h : CubicTwin G a b) : G.degree a = 2 := by
  obtain ⟨_, _, u, v, uv, _, _, pair⟩ := h
  exact NeighborPair.degree_eq_two pair uv

omit [DecidableEq V] in
theorem cubicTwin_of_pair {u v a b : V} (uv : u ≠ v) (ab : a ≠ b)
    (uc : G.degree u = 3) (vc : G.degree v = 3)
    (pa : NeighborPair G a u v) (pb : NeighborPair G b u v) : CubicTwin G a b :=
  ⟨ab, fun z => (pa z).trans (pb z).symm, u, v, uv, uc, vc, pa⟩

/-- In a connected component with no packing four-coloring, a common
neighbor in such a pair cannot have two different twins. -/
theorem cubicTwin_unique (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    {a b c : V} (ab : CubicTwin G a b) (ac : CubicTwin G a c) : b = c := by
  by_contra bc
  obtain ⟨ab, eqAB, u, v, _, uc, vc, pa⟩ := ab
  obtain ⟨ac, eqAC, _, _, _, _, _, _⟩ := ac
  apply noPacking
  exact packing_common_triple connected (by omega) (by omega) ab ac bc pa
    (fun z => (eqAB z).symm.trans (pa z)) (fun z => (eqAC z).symm.trans (pa z))

noncomputable def terminalAt (v : V) : Option (TerminalCycle G v) := by
  classical
  exact if h : G.degree v = 3 ∧ Nonempty (TerminalCycle G v)
    then some (Classical.choice h.2) else none

omit [DecidableEq V] in
theorem terminalAt_cubic {v : V} {t : TerminalCycle G v}
    (h : terminalAt G v = some t) : G.degree v = 3 := by
  unfold terminalAt at h
  split at h
  · rename_i good
    exact good.1
  · cases h

omit [DecidableEq V] in
theorem terminalAt_exists {v : V} (cubic : G.degree v = 3)
    (hasTerminal : Nonempty (TerminalCycle G v)) :
    ∃ t, terminalAt G v = some t := by
  unfold terminalAt
  rw [dite_eq_left (show G.degree v = 3 ∧ Nonempty (TerminalCycle G v) from ⟨cubic, hasTerminal⟩)]
  exact ⟨_, rfl⟩

def IsPrivate (x : V) : Prop :=
  ∃ (u : V) (t : TerminalCycle G u), terminalAt G u = some t ∧ x ∈ t.interior

theorem private_degree {x : V} (privateVertex : IsPrivate G x) : G.degree x = 2 := by
  obtain ⟨_, t, _, inside⟩ := privateVertex
  exact t.degree_interior x inside

theorem private_root_unique {x u v : V}
    {a : TerminalCycle G u} {b : TerminalCycle G v}
    (ha : terminalAt G u = some a) (hb : terminalAt G v = some b)
    (xa : x ∈ a.interior) (xb : x ∈ b.interior) : u = v := by
  by_contra different
  exact a.disjoint_interiors different (terminalAt_cubic G ha) (terminalAt_cubic G hb) b x xa xb

theorem twin_not_private {a b : V} (twin : CubicTwin G a b) : ¬ IsPrivate G a := by
  intro hp
  obtain ⟨root, t, _, inside⟩ := hp
  obtain ⟨_, _, u, v, different, uc, vc, pair⟩ := twin
  have left := t.cubic_neighbor_is_root inside ((pair u).mpr (Or.inl rfl)) uc
  have right := t.cubic_neighbor_is_root inside ((pair v).mpr (Or.inr rfl)) vc
  exact different (left.trans right.symm)

def DropsTwin (key : V → ℕ) (a : V) : Prop :=
  ∃ b, CubicTwin G a b ∧ key a < key b

def Core (key : V → ℕ) : Set V :=
  {x | ¬ IsPrivate G x ∧ ¬ DropsTwin G key x}

theorem cubic_kept (key : V → ℕ) {x : V} (cubic : G.degree x = 3) : x ∈ Core G key := by
  refine ⟨?_, ?_⟩
  · intro h
    have := private_degree G h
    omega
  · rintro ⟨b, twin, _⟩
    have := twin.degree_eq_two G
    omega

theorem twin_representative_kept {key : V → ℕ} (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    {a b : V} (twin : CubicTwin G a b) (ordered : key a < key b) :
    b ∈ Core G key := by
  refine ⟨twin_not_private G (twin.symm G), ?_⟩
  rintro ⟨c, next, later⟩
  have eq := cubicTwin_unique G connected noPacking (twin.symm G) next
  rw [← eq] at later
  omega

/-- Contract terminal interiors to their roots and collapse one of
each pair of repeated length-two paths to its retained twin. -/
theorem core_retraction (key : V → ℕ) (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color) :
    ∃ f : V → Core G key,
      (∀ v : Core G key, f v.val = v) ∧
      (∀ u v, G.Adj u v → f u = f v ∨ (G.induce (Core G key)).Adj (f u) (f v)) := by
  classical
  have representative (x : V) : ∃ y : Core G key,
      (x ∈ Core G key → y.val = x) ∧
      (∀ (u : V) (t : TerminalCycle G u), terminalAt G u = some t → x ∈ t.interior → y.val = u) ∧
      (¬ IsPrivate G x → ∀ z, G.Adj y.val z ↔ G.Adj x z) := by
    by_cases privateVertex : IsPrivate G x
    · obtain ⟨u, t, chosen, inside⟩ := privateVertex
      have cubic := terminalAt_cubic G chosen
      refine ⟨⟨u, cubic_kept G key cubic⟩, ?_, ?_, ?_⟩
      · exact fun kept => (kept.1 ⟨u, t, chosen, inside⟩).elim
      · intro v other chosenOther insideOther
        exact private_root_unique G chosen chosenOther inside insideOther
      · exact fun notPrivate => (notPrivate ⟨u, t, chosen, inside⟩).elim
    · by_cases dropped : DropsTwin G key x
      · obtain ⟨y, twin, earlier⟩ := dropped
        refine ⟨⟨y, twin_representative_kept G connected noPacking twin earlier⟩, ?_, ?_, ?_⟩
        · exact fun kept => (kept.2 ⟨y, twin, earlier⟩).elim
        · exact fun u t chosen inside => (privateVertex ⟨u, t, chosen, inside⟩).elim
        · exact fun _ z => (twin.2.1 z).symm
      · refine ⟨⟨x, privateVertex, dropped⟩, fun _ => rfl, ?_, fun _ _ => Iff.rfl⟩
        exact fun u t chosen inside => (privateVertex ⟨u, t, chosen, inside⟩).elim
  choose f fixes roots preserves using representative
  have samePrivate {a b : V} (privateA : IsPrivate G a) (edge : G.Adj a b) : f a = f b := by
    obtain ⟨u, t, chosen, inside⟩ := privateA
    apply Subtype.ext
    rw [roots a u t chosen inside]
    rcases t.interior_closed inside edge with eq | insideB
    · subst b
      exact (fixes u (cubic_kept G key (terminalAt_cubic G chosen))).symm
    · exact (roots b u t chosen insideB).symm
  refine ⟨f, fun x => Subtype.ext (fixes _ x.property), ?_⟩
  intro u v edge
  by_cases pu : IsPrivate G u
  · exact Or.inl (samePrivate pu edge)
  · by_cases pv : IsPrivate G v
    · exact Or.inl (samePrivate pv edge.symm).symm
    · right
      change G.Adj (f u).val (f v).val
      exact (preserves u pu _).mpr ((preserves v pv u).mpr edge.symm).symm

/-- The cycle condition in the frozen conjecture. -/
def OnShortCycle (v : V) : Prop :=
  (∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
  (∃ a b c, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v)

theorem cubic_loses_neighbor {key : V → ℕ} (key_injective : Function.Injective key)
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (short : ∀ v, G.degree v = 3 → OnShortCycle G v) {v : V} (cubic : G.degree v = 3) :
    ∃ a ∉ Core G key, G.Adj v a := by
  rcases cubic_region subcubic zeroSat cubic (short v cubic) with terminal | pair
  · obtain ⟨t, chosen⟩ := terminalAt_exists G cubic terminal
    obtain ⟨a, _, _, interior, _, edge, _⟩ := t.root_neighbors
    exact ⟨a, fun h => h.1 ⟨v, t, chosen, interior⟩, edge⟩
  · obtain ⟨w, wc, vw, a, b, ab, pa, pb⟩ := pair
    have twin := cubicTwin_of_pair G vw ab cubic wc pa pb
    have aEdge := ((pa v).mpr (Or.inl rfl)).symm
    have bEdge := ((pb v).mpr (Or.inl rfl)).symm
    rcases lt_or_gt_of_ne (fun eq => ab (key_injective eq)) with h | h
    · exact ⟨a, fun kept => kept.2 ⟨b, twin, h⟩, aEdge⟩
    · exact ⟨b, fun kept => kept.2 ⟨a, twin.symm G, h⟩, bEdge⟩

/-- After handling the covered component with three common neighbors,
the induced core is a connected graph of maximum degree two. -/
theorem core_degree_two {key : V → ℕ} [DecidablePred (· ∈ Core G key)]
    (key_injective : Function.Injective key) (connected : G.Connected)
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (short : ∀ v, G.degree v = 3 → OnShortCycle G v)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color) :
    (G.induce (Core G key)).Connected ∧
      ∀ v, (G.induce (Core G key)).degree v ≤ 2 := by
  obtain ⟨f, fixed, edges⟩ := core_retraction G key connected noPacking
  exact ⟨induce_connected_of_edge_retraction f fixed edges connected,
    induced_degree_two G subcubic
      (fun _ cubic => cubic_loses_neighbor G key_injective subcubic zeroSat short cubic)⟩

end ZeroSaturatedPacking
