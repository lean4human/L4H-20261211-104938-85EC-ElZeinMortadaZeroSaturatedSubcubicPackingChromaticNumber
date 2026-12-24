import PackingRestoration
import PackingLocal

namespace ZeroSaturatedPacking

open SimpleGraph

/-- Assign threshold one outside a vertex cover and a distinct color to
each of at most three covered vertices. -/
theorem packing_of_small_vertex_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cover : Finset V) (card : cover.card ≤ 3)
    (covers : ∀ u v, G.Adj u v → u ∈ cover ∨ v ∈ cover) :
    ∃ color : V → Fin 4, IsPacking G color := by
  let e := Fintype.equivFin (↥cover)
  have size : Fintype.card (↥cover) ≤ 3 := by simpa using card
  let label (v : V) (hv : v ∈ cover) : Fin 4 :=
    ⟨(e ⟨v, hv⟩).val + 1, by have := (e ⟨v, hv⟩).isLt; omega⟩
  let color (v : V) : Fin 4 := if h : v ∈ cover then label v h else 0
  have inside {u v : V} (hu : u ∈ cover) (hv : v ∈ cover)
      (same : label u hu = label v hv) : u = v := by
    have values := congrArg Fin.val same
    change (e ⟨u, hu⟩).val + 1 = (e ⟨v, hv⟩).val + 1 at values
    have equal : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e.injective equal)
  have nonzero (v : V) (hv : v ∈ cover) : label v hv ≠ 0 := by
    intro h
    have values := congrArg Fin.val h
    change (e ⟨v, hv⟩).val + 1 = 0 at values
    omega
  refine ⟨color, ?_⟩
  intro u v distinct same
  by_cases hu : u ∈ cover
  · by_cases hv : v ∈ cover
    · simp only [color, dite_eq_left hu, dite_eq_left hv] at same
      exact (distinct (inside hu hv same)).elim
    · simp only [color, dite_eq_left hu, dite_eq_right hv] at same
      exact (nonzero u hu same).elim
  · by_cases hv : v ∈ cover
    · simp only [color, dite_eq_right hu, dite_eq_left hv] at same
      exact (nonzero v hv same.symm).elim
    · simp only [color, dite_eq_right hu, threshold]
      exact lt_of_not_ge fun h =>
        (G.edist_le_one_iff_adj_or_eq.mp h).elim
          (fun edge => (covers u v edge).elim hu hv) distinct

private theorem triple_of_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b c : V}
    (bound : G.degree u ≤ 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ua : G.Adj u a) (ub : G.Adj u b) (uc : G.Adj u c) :
    ∀ x, G.Adj u x ↔ x = a ∨ x = b ∨ x = c := by
  have le : ({a, b, c} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact ua
    · exact ub
    · exact uc
  have card : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ab, ac]), Finset.card_pair bc]
  have eq : ({a, b, c} : Finset V) = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le le
    rw [card, ← SimpleGraph.degree]
    exact bound
  intro x
  rw [← G.mem_neighborFinset, ← eq]
  simp

/-- Three common neighbors of an opposite pair close up a whole
connected subcubic component. That component has a two-vertex cover. -/
theorem packing_common_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (connected : G.Connected)
    {u v a b c : V} (ubound : G.degree u ≤ 3) (vbound : G.degree v ≤ 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pa : NeighborPair G a u v) (pb : NeighborPair G b u v) (pc : NeighborPair G c u v) :
    ∃ color : V → Fin 4, IsPacking G color := by
  have uNeighbors := triple_of_neighbors ubound ab ac bc
    ((pa u).mpr (Or.inl rfl)).symm ((pb u).mpr (Or.inl rfl)).symm
    ((pc u).mpr (Or.inl rfl)).symm
  have vNeighbors := triple_of_neighbors vbound ab ac bc
    ((pa v).mpr (Or.inr rfl)).symm ((pb v).mpr (Or.inr rfl)).symm
    ((pc v).mpr (Or.inr rfl)).symm
  let member (x : V) : Prop := x = u ∨ x = v ∨ x = a ∨ x = b ∨ x = c
  have closed (x y : V) (mx : member x) (edge : G.Adj x y) : member y := by
    rcases mx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ((uNeighbors y).mp edge))
    · exact Or.inr (Or.inr ((vNeighbors y).mp edge))
    · exact ((pa y).mp edge).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact ((pb y).mp edge).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact ((pc y).mp edge).elim Or.inl (fun h => Or.inr (Or.inl h))
  have walk_closed {x y : V} (p : G.Walk x y) (mx : member x) : member y := by
    induction p with
    | nil => exact mx
    | cons edge _ ih => exact ih (closed _ _ mx edge)
  refine packing_of_small_vertex_cover G {u, v} (Finset.card_le_two.trans (by decide)) ?_
  intro x y edge
  obtain ⟨p⟩ := connected u x
  have mx := walk_closed p (show member u from Or.inl rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases mx with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ((pa y).mp edge)
  · exact Or.inr ((pb y).mp edge)
  · exact Or.inr ((pc y).mp edge)

end ZeroSaturatedPacking
