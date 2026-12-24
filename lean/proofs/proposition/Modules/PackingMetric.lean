import Mathlib

namespace ZeroSaturatedPacking

open SimpleGraph

private theorem collapse_walk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (onEdge : ∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    {u v : V} (p : G.Walk u v) :
    ∃ q : H.Walk (f u) (f v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons a b c edge p ih =>
    obtain ⟨q, bound⟩ := ih
    rcases onEdge a b edge with same | mapped
    · refine ⟨q.copy same.symm rfl, ?_⟩
      rw [Walk.length_copy, Walk.length_cons]
      omega
    · refine ⟨Walk.cons mapped q, ?_⟩
      simpa only [Walk.length_cons, Nat.succ_le_succ_iff] using bound

/-- Mapping edges to edges or collapsing them cannot increase extended distance. -/
theorem edist_of_edge_collapse {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (onEdge : ∀ u v, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    (u v : V) : H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases infinite : G.edist u v = ⊤
  · simp [infinite]
  · obtain ⟨p, length⟩ := SimpleGraph.exists_walk_of_edist_ne_top infinite
    obtain ⟨q, bound⟩ := collapse_walk f onEdge p
    exact q.edist_le.trans ((ENat.natCast_le_natCast.mpr bound).trans_eq length)

private theorem coordinate_distance_le_walk {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (step : ∀ u v, G.Adj u v → (f v - f u).natAbs ≤ 1) {u v : V} (p : G.Walk u v) :
    (f v - f u).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c edge p ih =>
    have split : f c - f a = (f b - f a) + (f c - f b) := by ring
    have next := step a b edge
    rw [split, Walk.length_cons]
    exact (Int.natAbs_add_le _ _).trans (by omega)

/-- An integer coordinate changing by at most one per edge gives a distance lower bound. -/
theorem coordinate_distance_le_edist {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (step : ∀ u v, G.Adj u v → (f v - f u).natAbs ≤ 1) (u v : V) :
    ((f v - f u).natAbs : ℕ∞) ≤ G.edist u v := by
  by_cases infinite : G.edist u v = ⊤
  · simp [infinite]
  · obtain ⟨p, length⟩ := SimpleGraph.exists_walk_of_edist_ne_top infinite
    exact (ENat.natCast_le_natCast.mpr (coordinate_distance_le_walk f step p)).trans_eq length

/-- Retraction by edge collapses preserves the distances in the retained induced graph. -/
theorem induce_edist_of_edge_retraction {V : Type*} {G : SimpleGraph V} {keep : Set V}
    (f : V → keep) (fixed : ∀ u : keep, f u.val = u)
    (onEdge : ∀ u v, G.Adj u v → f u = f v ∨ (G.induce keep).Adj (f u) (f v))
    (u v : keep) : (G.induce keep).edist u v = G.edist u.val v.val := by
  apply le_antisymm
  · simpa only [fixed] using edist_of_edge_collapse f onEdge u.val v.val
  · exact edist_of_edge_collapse Subtype.val (fun _ _ edge => Or.inr edge) u v

/-- Retraction by edge collapses also preserves connectedness. -/
theorem induce_connected_of_edge_retraction {V : Type*} {G : SimpleGraph V} {keep : Set V}
    (f : V → keep) (fixed : ∀ u : keep, f u.val = u)
    (onEdge : ∀ u v, G.Adj u v → f u = f v ∨ (G.induce keep).Adj (f u) (f v))
    (connected : G.Connected) : (G.induce keep).Connected := by
  let _ : Nonempty keep := connected.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨p⟩ := connected u.val v.val
  obtain ⟨q, _⟩ := collapse_walk f onEdge p
  simpa only [fixed] using q.reachable

end ZeroSaturatedPacking
