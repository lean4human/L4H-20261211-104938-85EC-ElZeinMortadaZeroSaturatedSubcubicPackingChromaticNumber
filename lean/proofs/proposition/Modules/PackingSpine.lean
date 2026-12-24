import Mathlib

namespace ZeroSaturatedPacking

open SimpleGraph

private theorem neighbors_eq_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x a b y : V}
    (bound : G.degree x ≤ 2) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (xy : G.Adj x y) : y = a ∨ y = b := by
  by_contra! neither
  have contained : ({y, a, b} : Finset V) ⊆ G.neighborFinset x := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simpa using ‹G.Adj x _›
  have large := Finset.card_mono contained
  have size : ({y, a, b} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [neither.1, neither.2]),
      Finset.card_pair ab]
  rw [size, ← SimpleGraph.degree] at large
  omega

private theorem longest_chain {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ path : List V, path ≠ [] ∧ path.Nodup ∧ path.IsChain G.Adj ∧
      ∀ other : List V, other.Nodup → other.IsChain G.Adj → other.length ≤ path.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = n
  have one : P 1 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨[v], by simp, List.IsChain.singleton v, rfl⟩
  have atMost : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨l, nodup, chain, len⟩ := Nat.findGreatest_spec atMost one
  have nonempty : l ≠ [] := by
    intro empty
    have positive := Nat.le_findGreatest atMost one
    rw [← len, empty] at positive
    simp at positive
  refine ⟨l, nonempty, nodup, chain, ?_⟩
  intro other ho hc
  rw [len]
  exact Nat.le_findGreatest ho.length_le_card (show P other.length from ⟨other, ho, hc, rfl⟩)

private theorem interior_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {l : List V} (nodup : l.Nodup) (chain : l.IsChain G.Adj)
    {i : ℕ} (left : 0 < i) (right : i + 1 < l.length)
    (bound : G.degree l[i] ≤ 2) (y : V) (edge : G.Adj l[i] y) :
    y = l[i - 1] ∨ y = l[i + 1] := by
  have walk := List.isChain_iff_getElem.mp chain
  have prev : G.Adj l[i - 1] l[i] := by
    simpa only [Nat.sub_add_cancel left] using walk (i - 1) (by omega)
  have next : G.Adj l[i] l[i + 1] := walk i right
  have distinct : l[i - 1] ≠ l[i + 1] := fun eq => by
    have := nodup.getElem_inj_iff.mp eq
    omega
  exact neighbors_eq_of_degree_le_two bound distinct prev.symm next edge

/-- A finite connected graph of maximum degree two has a spanning ordering
whose edges are the successive pairs, possibly with an edge joining the ends. -/
theorem degree_two_spine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (connected : G.Connected)
    (lowDegree : ∀ v, G.degree v ≤ 2) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ (∀ v, v ∈ l) ∧ l.IsChain G.Adj ∧
      ∀ i j : Fin l.length, i.val < j.val → G.Adj l[i.val] l[j.val] →
        j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = l.length) := by
  let _ := connected.nonempty
  obtain ⟨l, nonempty, nodup, chain, maximum⟩ := longest_chain G
  have head_has_no_new_neighbor (v : V) (edge : G.Adj (l.head nonempty) v) : v ∈ l := by
    by_contra outside
    have newNodup : (v :: l).Nodup := List.nodup_cons.mpr ⟨outside, nodup⟩
    have newChain : (v :: l).IsChain G.Adj := by
      apply List.isChain_cons.mpr
      refine ⟨?_, chain⟩
      intro x hx
      rw [List.head?_eq_some_head nonempty] at hx
      have eq : l.head nonempty = x := by simpa using hx
      simpa [← eq] using edge.symm
    have := maximum (v :: l) newNodup newChain
    simp at this
  have last_has_no_new_neighbor (v : V) (edge : G.Adj (l.getLast nonempty) v) : v ∈ l := by
    by_contra outside
    have newNodup : (l ++ [v]).Nodup := by
      simpa using (List.nodup_append.mpr
        ⟨nodup, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy
          subst y
          exact fun eq => outside (eq ▸ hx)⟩ : (l ++ [v]).Nodup)
    have newChain : (l ++ [v]).IsChain G.Adj := by
      apply List.isChain_append.mpr
      refine ⟨chain, List.IsChain.singleton v, ?_⟩
      simp [List.getLast?_eq_some_getLast nonempty, edge]
    have := maximum (l ++ [v]) newNodup newChain
    simp at this
  have closed (u v : V) (hu : u ∈ l) (edge : G.Adj u v) : v ∈ l := by
    obtain ⟨i, hi, ri⟩ := List.getElem_of_mem hu
    subst u
    by_cases first : i = 0
    · subst i
      exact head_has_no_new_neighbor v (by simpa only [List.getElem_zero] using edge)
    by_cases last : i + 1 = l.length
    · apply last_has_no_new_neighbor v
      have eq : l.getLast nonempty = l[i] := by
        rw [List.getLast_eq_getElem nonempty]
        exact nodup.getElem_inj_iff.mpr (by omega)
      rwa [eq]
    obtain eq | eq := interior_neighbors nodup chain (by omega) (by omega)
      (lowDegree l[i]) v edge
    · exact eq ▸ List.getElem_mem _
    · exact eq ▸ List.getElem_mem _
  have path_closed {u v : V} (p : G.Walk u v) (inside : u ∈ l) : v ∈ l := by
    induction p with
    | nil => exact inside
    | cons edge _ ih => exact ih (closed _ _ inside edge)
  have spanning (v : V) : v ∈ l := by
    obtain ⟨p⟩ := connected (l.head nonempty) v
    exact path_closed p (List.head_mem nonempty)
  refine ⟨l, nonempty, nodup, spanning, chain, ?_⟩
  intro i j ordered edge
  have ij : i.val < j.val := ordered
  by_cases successive : j.val = i.val + 1
  · exact Or.inl successive
  right
  constructor
  · by_contra notFirst
    obtain prev | next := interior_neighbors nodup chain (by omega) (by omega)
      (lowDegree l[i.val]) l[j.val] edge
    · have := nodup.getElem_inj_iff.mp prev
      omega
    · exact successive (nodup.getElem_inj_iff.mp next)
  · by_contra notLast
    obtain prev | next := interior_neighbors nodup chain (by omega) (by omega)
      (lowDegree l[j.val]) l[i.val] edge.symm
    · have := nodup.getElem_inj_iff.mp prev
      omega
    · have := nodup.getElem_inj_iff.mp next
      omega

end ZeroSaturatedPacking
