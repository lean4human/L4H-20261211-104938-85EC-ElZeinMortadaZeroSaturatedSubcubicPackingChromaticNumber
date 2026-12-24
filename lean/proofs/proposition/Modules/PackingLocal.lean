import PackingRestoration

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def NeighborPair (G : SimpleGraph V) (v a b : V) : Prop :=
  ∀ w, G.Adj v w ↔ w = a ∨ w = b

private theorem pair_of_two_neighbors {v a b : V}
    (bound : G.degree v ≤ 2) (different : a ≠ b)
    (left : G.Adj v a) (right : G.Adj v b) : NeighborPair G v a b := by
  have le : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro w h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with eq | eq
    · rw [eq]
      exact (G.mem_neighborFinset v a).mpr left
    · rw [eq]
      exact (G.mem_neighborFinset v b).mpr right
  have eq : ({a, b} : Finset V) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le le
    rw [Finset.card_pair different, ← SimpleGraph.degree]
    exact bound
  intro w
  rw [← G.mem_neighborFinset, ← eq]
  simp

/-- The two non-port vertices of a triangle occupy all of their neighborhoods. -/
theorem triangle_neighbor_pairs {v a b : V}
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u w, G.Adj u w → G.degree u = 3 → G.degree w ≠ 3)
    (cubic : G.degree v = 3)
    (va : G.Adj v a) (ab : G.Adj a b) (bv : G.Adj b v) :
    NeighborPair G a v b ∧ NeighborPair G b v a := by
  have an := zeroSat v a va cubic
  have bn := zeroSat v b bv.symm cubic
  have al := subcubic a
  have bl := subcubic b
  exact ⟨pair_of_two_neighbors (by omega) bv.ne.symm va.symm ab,
    pair_of_two_neighbors (by omega) va.ne bv ab.symm⟩

/-- The two neighbors of a cubic vertex on a four-cycle are open-neighborhood twins.
If the opposite vertex is not cubic, it too occupies all of its cycle edges. -/
theorem square_neighbor_pairs {v a w b : V}
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u z, G.Adj u z → G.degree u = 3 → G.degree z ≠ 3)
    (cubic : G.degree v = 3) (opposite : v ≠ w) (corners : a ≠ b)
    (va : G.Adj v a) (aw : G.Adj a w) (wb : G.Adj w b) (bv : G.Adj b v) :
    NeighborPair G a v w ∧ NeighborPair G b v w ∧
      (G.degree w ≠ 3 → NeighborPair G w a b) := by
  have an := zeroSat v a va cubic
  have bn := zeroSat v b bv.symm cubic
  have al := subcubic a
  have bl := subcubic b
  have wl := subcubic w
  refine ⟨pair_of_two_neighbors (by omega) opposite va.symm aw,
    pair_of_two_neighbors (by omega) opposite bv wb.symm, ?_⟩
  intro wn
  exact pair_of_two_neighbors (by omega) corners aw.symm wb

theorem neighbors_of_triangle_or_square {v : V}
    (subcubic : ∀ x, G.degree x ≤ 3)
    (zeroSat : ∀ u z, G.Adj u z → G.degree u = 3 → G.degree z ≠ 3)
    (cubic : G.degree v = 3)
    (short :
      (∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
      (∃ a b c, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v)) :
    (∃ a b, a ≠ b ∧ NeighborPair G a v b ∧ NeighborPair G b v a) ∨
    (∃ a w b, v ≠ w ∧ a ≠ b ∧ NeighborPair G a v w ∧ NeighborPair G b v w ∧
      (G.degree w = 3 ∨ NeighborPair G w a b)) := by
  rcases short with ⟨a, b, _, _, diff, va, ab, bv⟩ |
    ⟨a, w, b, _, opp, _, _, corners, _, va, aw, wb, bv⟩
  · exact Or.inl ⟨a, b, diff, triangle_neighbor_pairs subcubic zeroSat cubic va ab bv⟩
  · obtain ⟨left, right, last⟩ :=
      square_neighbor_pairs subcubic zeroSat cubic opp corners va aw wb bv
    exact Or.inr ⟨a, w, b, opp, corners, left, right, or_iff_not_imp_left.mpr last⟩

def OppositePair (G : SimpleGraph V) (v w : V) : Prop :=
  v ≠ w ∧ ∃ a b, a ≠ b ∧ NeighborPair G a v w ∧ NeighborPair G b v w

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem oppositePair_symm {v w : V} (p : OppositePair G v w) : OppositePair G w v := by
  obtain ⟨ne, a, b, different, pa, pb⟩ := p
  exact ⟨ne.symm, a, b, different, fun x => (pa x).trans or_comm, fun x => (pb x).trans or_comm⟩

/-- Two pairs of neighbors of a subcubic vertex share a vertex. -/
theorem neighbor_pairs_intersect {v a b c d : V} (bound : G.degree v ≤ 3)
    (ab : a ≠ b) (cd : c ≠ d)
    (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c) (vd : G.Adj v d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra! different
  obtain ⟨ac, ad, bc, bd⟩ := different
  let first : Finset V := {a, b}
  let second : Finset V := {c, d}
  have disjoint : Disjoint first second := by
    apply Finset.disjoint_left.mpr
    intro x hf hs
    change x ∈ ({a, b} : Finset V) at hf
    change x ∈ ({c, d} : Finset V) at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf hs
    rcases hf with rfl | rfl <;> rcases hs with eq | eq
    · exact ac eq
    · exact ad eq
    · exact bc eq
    · exact bd eq
  have included : first ∪ second ⊆ G.neighborFinset v := by
    intro x hx
    have belongs : x = a ∨ x = b ∨ x = c ∨ x = d := by
      simp only [first, second, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      tauto
    apply (G.mem_neighborFinset v x).mpr
    rcases belongs with rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_mono included
  rw [Finset.card_union_of_disjoint disjoint, ← SimpleGraph.degree,
    show first.card = 2 from Finset.card_pair ab,
    show second.card = 2 from Finset.card_pair cd] at card
  omega

/-- The pairs of opposite cubic vertices form a matching.
The degree condition is only needed at the common endpoint of the two pairs. -/
theorem oppositePair_unique {v w z : V} (bound : G.degree v ≤ 3)
    (p : OppositePair G v w) (q : OppositePair G v z) : w = z := by
  obtain ⟨vw, a, b, ab, va, vb⟩ := p
  obtain ⟨_, c, d, cd, vc, vd⟩ := q
  have coincide {x y : V} (p : NeighborPair G x v w) (q : NeighborPair G y v z)
      (xy : x = y) : w = z := by
    have found := (p w).mpr (Or.inr rfl)
    rw [xy] at found
    exact ((q w).mp found).resolve_left vw.symm
  rcases neighbor_pairs_intersect bound ab cd
    ((va v).mpr (Or.inl rfl)).symm ((vb v).mpr (Or.inl rfl)).symm
    ((vc v).mpr (Or.inl rfl)).symm ((vd v).mpr (Or.inl rfl)).symm with ac | ad | bc | bd
  · exact coincide va vc ac
  · exact coincide va vd ad
  · exact coincide vb vc bc
  · exact coincide vb vd bd

section Spacing

variable {W : Type*} {H : SimpleGraph W} {C : Set W}

/-- Two marked vertices with disjoint neighborhoods in an independent set
are at distance at least four. -/
theorem separated_marks {u v : W} (distinct : u ≠ v) (outside : v ∉ C)
    (neighborsU : ∀ w, H.Adj u w → w ∈ C)
    (neighborsV : ∀ w, H.Adj v w → w ∈ C)
    (differentNeighbors : ∀ w, H.Adj u w → ¬ H.Adj v w)
    (independent : ∀ a ∈ C, ∀ b ∈ C, ¬ H.Adj a b) :
    (3 : ℕ∞) < H.edist u v := by
  by_contra! close
  have finite : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) close
  obtain ⟨p, length⟩ := SimpleGraph.exists_walk_of_edist_ne_top finite
  have short : p.length ≤ 3 := ENat.natCast_le_natCast.mp (length.trans_le close)
  clear length close finite
  cases p with
  | nil => exact distinct rfl
  | cons edge p =>
    cases p with
    | nil => exact outside (neighborsU _ edge)
    | cons next p =>
      cases p with
      | nil => exact differentNeighbors _ edge next.symm
      | cons last p =>
        cases p with
        | nil => exact independent _ (neighborsU _ edge) _ (neighborsV _ last.symm) next
        | cons extra p =>
          simp only [SimpleGraph.Walk.length_cons] at short
          omega

/-- A mark is at distance at least three from a nonneighbor in the independent set. -/
theorem mark_to_port {u v : W} (distinct : u ≠ v) (port : v ∈ C)
    (noEdge : ¬ H.Adj u v) (neighborsU : ∀ w, H.Adj u w → w ∈ C)
    (independent : ∀ a ∈ C, ∀ b ∈ C, ¬ H.Adj a b) :
    (2 : ℕ∞) < H.edist u v := by
  by_contra! close
  have finite : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) close
  obtain ⟨p, length⟩ := SimpleGraph.exists_walk_of_edist_ne_top finite
  have short : p.length ≤ 2 := ENat.natCast_le_natCast.mp (length.trans_le close)
  clear length close finite
  cases p with
  | nil => exact distinct rfl
  | cons edge p =>
    cases p with
    | nil => exact noEdge edge
    | cons next p =>
      cases p with
      | nil => exact independent _ (neighborsU _ edge) _ port next
      | cons extra p =>
        simp only [SimpleGraph.Walk.length_cons] at short
        omega

end Spacing

end ZeroSaturatedPacking
