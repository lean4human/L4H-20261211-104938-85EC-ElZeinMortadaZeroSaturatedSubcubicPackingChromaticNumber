import PackingReduction

namespace ZeroSaturatedPacking

open SimpleGraph

theorem edist_of_closed_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    (closed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (a b : S) :
    (G.induce S).edist a b = G.edist a.val b.val := by
  classical
  let f (v : V) : S := if h : v ∈ S then ⟨v, h⟩ else a
  have fixed (u : S) : f u.val = u := by simp [f, u.property]
  apply induce_edist_of_edge_retraction f fixed _ a b
  intro u v edge
  by_cases hu : u ∈ S
  · have hv := closed u hu v edge
    exact Or.inr (by simpa [f, hu, hv] using edge)
  · have hv : v ∉ S := fun hv => hu (closed v hv u edge.symm)
    exact Or.inl (by simp [f, hu, hv])

/-- Packing colorings of all connected components give a packing coloring of the graph. -/
theorem packing_of_components {V : Type*} (G : SimpleGraph V)
    (parts : ∀ c : G.ConnectedComponent, ∃ color : c.supp → Fin 4,
      IsPacking (G.induce c.supp) color) :
    ∃ color : V → Fin 4, IsPacking G color := by
  classical
  choose color packing using parts
  let result (v : V) : Fin 4 := color (G.connectedComponentMk v)
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have atVertex (v : V) (c : G.ConnectedComponent) (hv : G.connectedComponentMk v = c) :
      result v = color c ⟨v, hv⟩ := by subst c; rfl
  refine ⟨result, ?_⟩
  intro u v distinct same
  by_cases comp : G.connectedComponentMk u = G.connectedComponentMk v
  · let c := G.connectedComponentMk u
    let a : c.supp := ⟨u, rfl⟩
    let b : c.supp := ⟨v, comp.symm⟩
    have au : result u = color c a := rfl
    have bv : result v = color c b := atVertex v c comp.symm
    have paths := edist_of_closed_induce
      (fun _ hu _ edge => c.mem_supp_of_adj_mem_supp hu edge) a b
    rw [au, ← paths]
    exact packing c a b (fun eq => distinct (congrArg Subtype.val eq)) (au.symm.trans (same.trans bv))
  · have unreachable : G.edist u v = ⊤ := by
      by_contra! finite
      exact comp (SimpleGraph.ConnectedComponent.sound (SimpleGraph.reachable_of_edist_ne_top finite))
    rw [unreachable]
    have top : ∀ c : Fin 4, threshold c < ⊤ := by decide +kernel
    exact top _

def ConnectedConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v ≤ 3) →
    (∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) →
    (∀ v, G.degree v = 3 → OnShortCycle G v) →
    ∃ color : V → Fin 4, IsPacking G color

end ZeroSaturatedPacking
