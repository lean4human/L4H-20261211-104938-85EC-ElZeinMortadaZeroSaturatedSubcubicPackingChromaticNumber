import Mathlib

namespace ZeroSaturatedPacking

def threshold (color : Fin 4) : ℕ∞ :=
  if color = 0 then 1 else if color = 1 then 2 else if color = 2 then 3 else 4

def IsPacking {V : Type*} (G : SimpleGraph V) (color : V → Fin 4) : Prop :=
  ∀ u v, u ≠ v → color u = color v → threshold (color u) < G.edist u v

private theorem edist_of_hom_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]
    exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    calc
      H.edist (f u) (f v) ≤ ((p.map f).length : ℕ∞) := (p.map f).edist_le
      _ = G.edist u v := by simpa using hp

/-- A homomorphism pulls back a packing coloring if its nonsingleton
fibers have threshold one. -/
theorem packing_pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {color : W → Fin 4} (packing : IsPacking H color)
    (fiber : ∀ u v, u ≠ v → f u = f v → color (f u) = 0) :
    IsPacking G (color ∘ f) := by
  intro u v distinct colorEq
  by_cases same : f u = f v
  · have noAdj : ¬ G.Adj u v := by
      intro edge
      have mapped := f.map_adj edge
      rw [same] at mapped
      exact H.loopless.irrefl _ mapped
    change threshold (color (f u)) < G.edist u v
    rw [fiber u v distinct same]
    simp only [threshold]
    exact lt_of_not_ge fun h => (SimpleGraph.edist_le_one_iff_adj_or_eq.mp h).elim noAdj distinct
  · exact (packing _ _ same colorEq).trans_le (edist_of_hom_le f u v)

/-- Restore a set of deleted vertices by identifying each with a retained
vertex of the same open neighborhood and threshold one. -/
theorem packing_restore_twins {V : Type*} {G : SimpleGraph V} {keep : Set V}
    (repr : V → keep) (fixed : ∀ v ∈ keep, (repr v : V) = v)
    (twins : ∀ v ∉ keep, ∀ w, G.Adj (repr v : V) w ↔ G.Adj v w)
    {color : keep → Fin 4} (packing : IsPacking (G.induce keep) color)
    (marks : ∀ v ∉ keep, color (repr v) = 0) :
    IsPacking G (color ∘ repr) := by
  have all (v w : V) : G.Adj (repr v : V) w ↔ G.Adj v w := by
    by_cases h : v ∈ keep
    · rw [fixed v h]
    · exact twins v h w
  let f : G →g G.induce keep :=
    { toFun := repr
      map_rel' := by
        intro u v edge
        change G.Adj (repr u : V) (repr v : V)
        exact (all u (repr v)).mpr ((all v u).mpr edge.symm).symm }
  apply packing_pullback f packing
  intro u v distinct same
  by_cases uKeep : u ∈ keep
  · by_cases vKeep : v ∈ keep
    · have eq : (repr u : V) = (repr v : V) := congrArg Subtype.val same
      rw [fixed u uKeep, fixed v vKeep] at eq
      exact (distinct eq).elim
    · calc
        color (f u) = color (f v) := congrArg color same
        _ = 0 := marks v vKeep
  · exact marks u uKeep

end ZeroSaturatedPacking
