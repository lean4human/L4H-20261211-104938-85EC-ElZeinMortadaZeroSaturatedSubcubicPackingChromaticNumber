import PackingLocal

namespace ZeroSaturatedPacking

open SimpleGraph

/-- A triangle or square whose only possible exterior neighbors are at its root. -/
inductive TerminalCycle {V : Type*} (G : SimpleGraph V) (root : V) where
  | triangle (a b : V) (different : a ≠ b)
      (first : NeighborPair G a root b) (last : NeighborPair G b root a)
  | square (a w b : V) (opposite : root ≠ w) (different : a ≠ b)
      (first : NeighborPair G a root w) (middle : NeighborPair G w a b)
      (last : NeighborPair G b root w)

def TerminalCycle.interior {V : Type*} {G : SimpleGraph V} {root : V}
    (terminal : TerminalCycle G root) : List V :=
  match terminal with
  | .triangle a b _ _ _ => [a, b]
  | .square a w b _ _ _ _ _ => [a, w, b]

theorem NeighborPair.degree_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (pair : NeighborPair G v a b) (different : a ≠ b) : G.degree v = 2 := by
  have exactNeighbors : G.neighborFinset v = {a, b} := by
    ext x
    rw [G.mem_neighborFinset, pair x]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [SimpleGraph.degree, exactNeighbors, Finset.card_pair different]

theorem TerminalCycle.degree_interior {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {root : V}
    (terminal : TerminalCycle G root) (x : V) (inside : x ∈ terminal.interior) :
    G.degree x = 2 := by
  cases terminal with
  | triangle a b distinct first last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    have rootA := ((first root).mpr (Or.inl rfl)).ne.symm
    have rootB := ((last root).mpr (Or.inl rfl)).ne.symm
    rcases inside with rfl | rfl
    · exact NeighborPair.degree_eq_two first rootB
    · exact NeighborPair.degree_eq_two last rootA
  | square a w b opposite distinct first middle last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact NeighborPair.degree_eq_two first opposite
    · exact NeighborPair.degree_eq_two middle distinct
    · exact NeighborPair.degree_eq_two last opposite

/-- Every edge out of a private vertex stays in the attachment or goes to its root. -/
theorem TerminalCycle.interior_closed {V : Type*}
    {G : SimpleGraph V} {root : V} (terminal : TerminalCycle G root)
    {x y : V} (inside : x ∈ terminal.interior) (edge : G.Adj x y) :
    y = root ∨ y ∈ terminal.interior := by
  cases terminal with
  | triangle a b distinct first last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside ⊢
    rcases inside with rfl | rfl
    · exact ((first y).mp edge).elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact ((last y).mp edge).elim Or.inl (fun h => Or.inr (Or.inl h))
  | square a w b opposite distinct first middle last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside ⊢
    rcases inside with rfl | rfl | rfl
    · exact ((first y).mp edge).elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact ((middle y).mp edge).elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inr h)))
    · exact ((last y).mp edge).elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))

theorem TerminalCycle.walk_to_root {V : Type*} {G : SimpleGraph V} {root : V}
    (terminal : TerminalCycle G root) {x : V} (inside : x ∈ terminal.interior) :
    ∃ p : G.Walk x root, ∀ y ∈ p.support, y = root ∨ y ∈ terminal.interior := by
  cases terminal with
  | triangle a b distinct first last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · refine ⟨Walk.cons ((first root).mpr (Or.inl rfl)) Walk.nil, ?_⟩
      simp [interior]
    · refine ⟨Walk.cons ((last root).mpr (Or.inl rfl)) Walk.nil, ?_⟩
      simp [interior]
  | square a w b opposite distinct first middle last =>
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · refine ⟨Walk.cons ((first root).mpr (Or.inl rfl)) Walk.nil, ?_⟩
      simp [interior]
    · refine ⟨Walk.cons ((middle a).mpr (Or.inl rfl))
        (Walk.cons ((first root).mpr (Or.inl rfl)) Walk.nil), ?_⟩
      simp [interior]
    · refine ⟨Walk.cons ((last root).mpr (Or.inl rfl)) Walk.nil, ?_⟩
      simp [interior]

/-- Two attachments rooted at distinct cubic vertices cannot share private vertices. -/
theorem TerminalCycle.disjoint_interiors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (distinct : u ≠ v)
    (uc : G.degree u = 3) (vc : G.degree v = 3)
    (a : TerminalCycle G u) (b : TerminalCycle G v)
    (x : V) (ha : x ∈ a.interior) (hb : x ∈ b.interior) : False := by
  have vOutside : v ∉ a.interior := by
    intro hv
    have := a.degree_interior v hv
    omega
  have walk_stays {s t : V} (p : G.Walk s t)
      (avoids : v ∉ p.support) (inside : s ∈ b.interior) : t ∈ b.interior := by
    induction p with
    | nil => exact inside
    | @cons s m t edge p ih =>
      have tailAvoids : v ∉ p.support := by
        intro hv
        exact avoids (by simp [hv])
      have noHead : m ≠ v := by
        intro eq
        exact tailAvoids (by simpa only [← eq] using p.start_mem_support)
      exact ih tailAvoids ((b.interior_closed inside edge).resolve_left noHead)
  obtain ⟨p, support⟩ := a.walk_to_root ha
  have avoids : v ∉ p.support := fun h => (support v h).elim distinct.symm vOutside
  have inB := walk_stays p avoids hb
  have := b.degree_interior u inB
  omega

/-- A cubic neighbor of a private vertex must be the attachment's root. -/
theorem TerminalCycle.cubic_neighbor_is_root {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (terminal : TerminalCycle G u) {x w : V} (hx : x ∈ terminal.interior)
    (edge : G.Adj x w) (cubic : G.degree w = 3) : w = u := by
  rcases terminal.interior_closed hx edge with root | privateVertex
  · exact root
  · have := terminal.degree_interior w privateVertex
    omega

theorem TerminalCycle.root_neighbors {V : Type*} {G : SimpleGraph V} {u : V}
    (terminal : TerminalCycle G u) :
    ∃ x y, x ≠ y ∧ x ∈ terminal.interior ∧ y ∈ terminal.interior ∧ G.Adj u x ∧ G.Adj u y := by
  cases terminal with
  | triangle a b different first last =>
    exact ⟨a, b, different, by simp [interior], by simp [interior],
      ((first u).mpr (Or.inl rfl)).symm, ((last u).mpr (Or.inl rfl)).symm⟩
  | square a w b opposite different first middle last =>
    exact ⟨a, b, different, by simp [interior], by simp [interior],
      ((first u).mpr (Or.inl rfl)).symm, ((last u).mpr (Or.inl rfl)).symm⟩

/-- Exactly the two ends of the internal path touch the root. -/
theorem TerminalCycle.root_neighbors_full {V : Type*} {G : SimpleGraph V} {u : V}
    (terminal : TerminalCycle G u) :
    ∃ a b, a ≠ b ∧ a ∈ terminal.interior ∧ b ∈ terminal.interior ∧
      G.Adj u a ∧ G.Adj u b ∧
        ∀ x ∈ terminal.interior, G.Adj u x → x = a ∨ x = b := by
  cases terminal with
  | triangle a b different first last =>
    refine ⟨a, b, different, by simp [interior], by simp [interior],
      ((first u).mpr (Or.inl rfl)).symm, ((last u).mpr (Or.inl rfl)).symm, ?_⟩
    simp [interior]
  | square a w b opposite different first middle last =>
    have ua := ((first u).mpr (Or.inl rfl)).symm
    have ub := ((last u).mpr (Or.inl rfl)).symm
    refine ⟨a, b, different, by simp [interior], by simp [interior], ua, ub, ?_⟩
    intro x inside edge
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (((middle u).mp edge.symm).elim ua.ne ub.ne).elim
    · exact Or.inr rfl

theorem cubic_region {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u w, G.Adj u w → G.degree u = 3 → G.degree w ≠ 3)
    (cubic : G.degree v = 3)
    (short :
      (∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
      (∃ a b c, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v)) :
    Nonempty (TerminalCycle G v) ∨ ∃ w, G.degree w = 3 ∧ OppositePair G v w := by
  rcases neighbors_of_triangle_or_square subcubic zeroSat cubic short with
    ⟨a, b, ab, av, bv⟩ | ⟨a, w, b, vw, ab, av, bv, wc | wPrivate⟩
  · exact Or.inl ⟨.triangle a b ab av bv⟩
  · exact Or.inr ⟨w, wc, vw, a, b, ab, av, bv⟩
  · exact Or.inl ⟨.square a w b vw ab av wPrivate bv⟩

/-- Deleting at least one neighbor of every retained cubic vertex
leaves maximum degree at most two. -/
theorem induced_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {keep : Set V} [DecidablePred (· ∈ keep)]
    (subcubic : ∀ x, G.degree x ≤ 3)
    (deleted : ∀ x : keep, G.degree x.val = 3 → ∃ y ∉ keep, G.Adj x.val y) :
    ∀ x : keep, (G.induce keep).degree x ≤ 2 := by
  intro x
  have card := congrArg Finset.card (G.map_neighborFinset_induce x)
  simp only [Finset.card_map, card_neighborFinset_eq_degree] at card
  let original := G.neighborFinset x.val
  let retained := original ∩ keep.toFinset
  have sub : retained ⊆ original := Finset.inter_subset_left
  have old := subcubic x.val
  change (G.induce keep).degree x = retained.card at card
  rw [card]
  by_cases cubic : G.degree x.val = 3
  · obtain ⟨y, outside, edge⟩ := deleted x cubic
    have originalMem : y ∈ original := (G.mem_neighborFinset x.val y).mpr edge
    have notRetained : y ∉ retained := by simp [retained, outside]
    have strict : retained ⊂ original :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => notRetained (eq ▸ originalMem)⟩
    have less := Finset.card_lt_card strict
    change retained.card < G.degree x.val at less
    omega
  · have bound := Finset.card_mono sub
    change retained.card ≤ G.degree x.val at bound
    omega

end ZeroSaturatedPacking
