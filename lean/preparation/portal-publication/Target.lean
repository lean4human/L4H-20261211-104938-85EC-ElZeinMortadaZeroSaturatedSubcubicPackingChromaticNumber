import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) →
    (∀ u v : V, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3) →
    (∀ v : V, G.degree v = 3 →
      (∃ a b : V, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧
        G.Adj v a ∧ G.Adj a b ∧ G.Adj b v) ∨
      (∃ a b c : V, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj v a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c v)) →
    ∃ color : V → Fin 4, ∀ u v : V, u ≠ v → color u = color v →
      if color u = 0 then (1 : ℕ∞) < G.edist u v
      else if color u = 1 then (2 : ℕ∞) < G.edist u v
      else if color u = 2 then (3 : ℕ∞) < G.edist u v
      else (4 : ℕ∞) < G.edist u v
