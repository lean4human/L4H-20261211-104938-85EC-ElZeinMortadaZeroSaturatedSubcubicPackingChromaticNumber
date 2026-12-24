import PackingReduction

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsMark (key : V → ℕ) (m : V) : Prop :=
  ∃ erased, CubicTwin G m erased ∧ key erased < key m

omit [DecidableEq V] in
theorem CubicTwin.pair_at {a b u : V} (twin : CubicTwin G a b) (edge : G.Adj a u) :
    ∃ v, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      NeighborPair G a u v ∧ NeighborPair G b u v := by
  obtain ⟨_, same, x, y, xy, xc, yc, pair⟩ := twin
  have other : NeighborPair G b x y := fun z => (same z).symm.trans (pair z)
  rcases (pair u).mp edge with rfl | rfl
  · exact ⟨y, xy, xc, yc, pair, other⟩
  · exact ⟨x, xy.symm, yc, xc,
      fun z => (pair z).trans or_comm, fun z => (other z).trans or_comm⟩

theorem marked_kept {key : V → ℕ} (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    {m : V} (mark : IsMark G key m) : m ∈ Core G key := by
  obtain ⟨e, pair, ordered⟩ := mark
  exact twin_representative_kept G connected noPacking (pair.symm G) ordered

theorem marked_distinct_neighbors {key : V → ℕ} (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    {a b : V} (different : a ≠ b) (markA : IsMark G key a) (markB : IsMark G key b) :
    ∀ u, G.Adj a u → ¬ G.Adj b u := by
  intro u edgeA edgeB
  have retained := marked_kept G connected noPacking markB
  obtain ⟨e, twinA, earlier⟩ := markA
  obtain ⟨f, twinB, _⟩ := markB
  obtain ⟨v, uv, uc, vc, av, ev⟩ := twinA.pair_at G edgeA
  obtain ⟨w, uw, _, _, bw, fw⟩ := twinB.pair_at G edgeB
  have same : v = w := oppositePair_unique (by omega)
    ⟨uv, a, e, twinA.1, av, ev⟩ ⟨uw, b, f, twinB.1, bw, fw⟩
  subst w
  have pair := cubicTwin_of_pair G uv different uc vc av bw
  have eq := cubicTwin_unique G connected noPacking twinA pair
  exact retained.2 ⟨a, pair.symm G, by rwa [← eq]⟩

theorem mark_spacing {key : V → ℕ} (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {a b : V} (different : a ≠ b) (markA : IsMark G key a) (markB : IsMark G key b) :
    (3 : ℕ∞) < G.edist a b := by
  have separate := marked_distinct_neighbors G connected noPacking different markA markB
  obtain ⟨_, atwin, _⟩ := markA
  obtain ⟨_, btwin, _⟩ := markB
  apply separated_marks (C := {v | G.degree v = 3}) different
  · change G.degree b ≠ 3
    rw [btwin.degree_eq_two G]
    decide
  · intro x edge
    obtain ⟨_, _, cubic, _, _, _⟩ := atwin.pair_at G edge
    exact cubic
  · intro x edge
    obtain ⟨_, _, cubic, _, _, _⟩ := btwin.pair_at G edge
    exact cubic
  · exact separate
  · intro u uc v vc edge
    exact zeroSat u v edge uc vc

theorem terminal_root_not_mark_neighbor {key : V → ℕ} {m u : V} (mark : IsMark G key m)
    {t : TerminalCycle G u} (chosen : terminalAt G u = some t) : ¬ G.Adj m u := by
  intro edge
  obtain ⟨e, twin, _⟩ := mark
  obtain ⟨a, b, ab, insideA, insideB, ua, ub⟩ := t.root_neighbors
  have uc := terminalAt_cubic G chosen
  have em := ((twin.2.1 u).mp edge).symm
  have noM := twin_not_private G twin
  have noE := twin_not_private G (twin.symm G)
  rcases neighbor_pairs_intersect (by omega) twin.1 ab edge.symm em ua ub with
    ma | mb | ea | eb
  · exact noM ⟨u, t, chosen, ma.symm ▸ insideA⟩
  · exact noM ⟨u, t, chosen, mb.symm ▸ insideB⟩
  · exact noE ⟨u, t, chosen, ea.symm ▸ insideA⟩
  · exact noE ⟨u, t, chosen, eb.symm ▸ insideB⟩

theorem terminal_root_spacing {key : V → ℕ} {m u : V} (mark : IsMark G key m)
    {t : TerminalCycle G u} (chosen : terminalAt G u = some t)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) :
    (2 : ℕ∞) < G.edist m u := by
  have noEdge := terminal_root_not_mark_neighbor G mark chosen
  obtain ⟨_, twin, _⟩ := mark
  have uc := terminalAt_cubic G chosen
  have md := twin.degree_eq_two G
  have different : m ≠ u := by
    intro eq
    rw [eq] at md
    omega
  apply mark_to_port (C := {v | G.degree v = 3}) different uc
  · exact noEdge
  · intro x edge
    obtain ⟨_, _, cubic, _, _, _⟩ := twin.pair_at G edge
    exact cubic
  · intro x xc y yc edge
    exact zeroSat x y edge xc yc

/-- The graph at the intermediate stage, with terminal cycles still attached. -/
def BeforeTerminals (key : V → ℕ) : Set V := {v | ¬ DropsTwin G key v}

theorem private_before_terminals {key : V → ℕ} {x : V} (privateVertex : IsPrivate G x) :
    x ∈ BeforeTerminals G key := by
  rintro ⟨y, twin, _⟩
  exact twin_not_private G twin privateVertex

theorem before_terminals_retraction (key : V → ℕ) (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color) :
    ∃ f : V → BeforeTerminals G key,
      (∀ v ∈ BeforeTerminals G key, (f v : V) = v) ∧
      (∀ v ∉ BeforeTerminals G key, ∀ z, G.Adj (f v : V) z ↔ G.Adj v z) ∧
      (∀ v ∉ BeforeTerminals G key, IsMark G key (f v : V)) := by
  classical
  have chooseOne (x : V) : ∃ y : BeforeTerminals G key,
      (x ∈ BeforeTerminals G key → y.val = x) ∧
      (x ∉ BeforeTerminals G key → ∀ z, G.Adj y.val z ↔ G.Adj x z) ∧
      (x ∉ BeforeTerminals G key → IsMark G key y.val) := by
    by_cases kept : x ∈ BeforeTerminals G key
    · exact ⟨⟨x, kept⟩, fun _ => rfl, fun h => (h kept).elim, fun h => (h kept).elim⟩
    · have dropped : DropsTwin G key x := by by_contra! h; exact kept h
      obtain ⟨y, twin, ordered⟩ := dropped
      have coreY := twin_representative_kept G connected noPacking twin ordered
      exact ⟨⟨y, coreY.2⟩, fun h => (kept h).elim, fun _ z => (twin.2.1 z).symm,
        fun _ => ⟨x, twin.symm G, ordered⟩⟩
  choose f fixed twins marks using chooseOne
  exact ⟨f, fixed, twins, marks⟩

theorem packing_after_terminals_suffices (key : V → ℕ) (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    {color : BeforeTerminals G key → Fin 4}
    (packing : IsPacking (G.induce (BeforeTerminals G key)) color)
    (markedColor : ∀ v : BeforeTerminals G key, IsMark G key v.val → color v = 0) :
    ∃ color : V → Fin 4, IsPacking G color := by
  obtain ⟨f, fixed, twins, marks⟩ := before_terminals_retraction G key connected noPacking
  exact ⟨color ∘ f, packing_restore_twins f fixed twins packing (fun v h => markedColor _ (marks v h))⟩

/-- The root of a chosen terminal cycle has precisely one retained neighbor. -/
theorem terminal_root_one_neighbor {key : V → ℕ} {u : V} {t : TerminalCycle G u}
    (chosen : terminalAt G u = some t) :
    ∃ w ∈ Core G key, G.Adj u w ∧ ∀ z ∈ Core G key, G.Adj u z → z = w := by
  have degree := terminalAt_cubic G chosen
  obtain ⟨a, b, ab, pa, pb, ua, ub, justEnds⟩ := t.root_neighbors_full
  have outsideA : ¬ a ∈ Core G key := fun h => h.1 ⟨u, t, chosen, pa⟩
  have outsideB : ¬ b ∈ Core G key := fun h => h.1 ⟨u, t, chosen, pb⟩
  have other : ∃ z, G.Adj u z ∧ z ≠ a ∧ z ≠ b := by
    by_contra! absent
    have included : G.neighborFinset u ⊆ ({a, b} : Finset V) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases eq : z = a
      · exact Or.inl eq
      · exact Or.inr (absent z ((G.mem_neighborFinset u z).mp hz) eq)
    have sizes := Finset.card_mono included
    rw [card_neighborFinset_eq_degree, Finset.card_pair ab, degree] at sizes
    omega
  obtain ⟨w, edge, wa, wb⟩ := other
  have retained : w ∈ Core G key := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v, terminal, atV, inside⟩
      have owner := terminal.cubic_neighbor_is_root inside edge.symm degree
      subst v
      rw [chosen, Option.some.injEq] at atV
      subst terminal
      exact (justEnds w inside edge).elim wa wb
    · rintro ⟨y, twin, order⟩
      exact terminal_root_not_mark_neighbor G ⟨w, twin.symm G, order⟩ chosen
        ((twin.2.1 u).mp edge.symm)
  refine ⟨w, retained, edge, ?_⟩
  intro z kept otherEdge
  by_contra zw
  rcases neighbor_pairs_intersect (by omega) ab zw ua ub otherEdge edge with az | aw | bz | bw
  · exact outsideA (az.symm ▸ kept)
  · exact wa aw.symm
  · exact outsideB (bz.symm ▸ kept)
  · exact wb bw.symm

end ZeroSaturatedPacking
