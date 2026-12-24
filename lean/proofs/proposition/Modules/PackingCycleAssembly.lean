import PackingCycleMarks
import PackingMarks

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem closing_bound {key : V → ℕ} {l : List (Core G key)}
    (long : 3 ≤ l.length) (chain : l.IsChain (G.induce (Core G key)).Adj)
    (closing : G.Adj l[0].val l[l.length - 1].val)
    {i j : Fin l.length} (ordered : i.val ≤ j.val) :
    G.edist l[i.val].val l[j.val].val ≤ ((l.length - (j.val - i.val) : ℕ) : ℕ∞) := by
  have last : l.length - 1 < l.length := by omega
  have toFirst : G.edist l[i.val].val l[0].val ≤ (i.val : ℕ∞) := by
    rw [SimpleGraph.edist_comm]
    simpa only [Nat.sub_zero] using original_chain_bound G chain (Nat.zero_le i.val) i.isLt
  have toLast : G.edist l[l.length - 1].val l[j.val].val ≤
      ((l.length - 1 - j.val : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_comm]
    exact original_chain_bound G chain (by have := j.isLt; omega) last
  have step : G.edist l[0].val l[l.length - 1].val = 1 := G.edist_eq_one_iff_adj.mpr closing
  have amount : i.val + (1 + (l.length - 1 - j.val)) = l.length - (j.val - i.val) := by
    have := j.isLt
    omega
  calc
    G.edist l[i.val].val l[j.val].val ≤
      G.edist l[i.val].val l[0].val + G.edist l[0].val l[j.val].val := G.edist_triangle
    _ ≤ (i.val : ℕ∞) + (1 + ((l.length - 1 - j.val : ℕ) : ℕ∞)) := by
      apply add_le_add toFirst
      calc
        G.edist l[0].val l[j.val].val ≤
          G.edist l[0].val l[l.length - 1].val + G.edist l[l.length - 1].val l[j.val].val :=
            G.edist_triangle
        _ ≤ _ := by rw [step]; exact add_le_add le_rfl toLast
    _ = _ := by
      change (i.val : ℕ∞) + (((1 : ℕ) : ℕ∞) + ((l.length - 1 - j.val : ℕ) : ℕ∞)) = _
      rw [← ENat.natCast_add, ← ENat.natCast_add, amount]

/-- Color the intermediate graph when the core ordering closes into a cycle. -/
theorem pack_closed_core (key : V → ℕ) (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (l : List (Core G key)) (long : 3 ≤ l.length) (nodup : l.Nodup)
    (span : ∀ v : Core G key, v ∈ l) (chain : l.IsChain (G.induce (Core G key)).Adj)
    (closing : G.Adj l[0].val l[l.length - 1].val)
    (order : ∀ i j : Fin l.length, i.val < j.val → G.Adj l[i.val].val l[j.val].val →
      j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = l.length)) :
    ∃ color : BeforeTerminals G key → Fin 4,
      IsPacking (G.induce (BeforeTerminals G key)) color ∧
        ∀ v : BeforeTerminals G key, IsMark G key v.val → color v = 0 := by
  classical
  have nonePrivate (v : V) : ¬ IsPrivate G v := by
    rintro ⟨root, terminal, chosen, _⟩
    have h := cubic_kept G key (terminalAt_cubic G chosen)
    obtain ⟨i, hi, atRoot⟩ := List.getElem_of_mem (span (⟨root, h⟩ : Core G key))
    have eq : l[i].val = root := congrArg Subtype.val atRoot
    subst root
    exact no_terminal_from_closing G long nodup chain closing ⟨i, hi⟩ chosen
  let e : Fin l.length ≃ Core G key :=
    Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp nodup, fun u => by
      obtain ⟨i, hi, found⟩ := List.getElem_of_mem (span u)
      exact ⟨⟨i, hi⟩, found⟩⟩
  let H := (G.induce (Core G key)).comap e
  let marked (i : Fin l.length) : Prop := IsMark G key l[i.val].val
  have spaced : SpacedOnCycle marked := by
    intro i j earlier mi mj
    have different : l[i.val].val ≠ l[j.val].val := by
      intro eq
      have h : l[i.val] = l[j.val] := Subtype.ext eq
      exact (Nat.ne_of_lt earlier) (nodup.getElem_inj_iff.mp h)
    have far := mark_spacing G connected noPacking zeroSat different mi mj
    have forward := original_chain_bound G chain earlier.le j.isLt
    have backward := closing_bound G long chain closing earlier.le
    have a : 3 < j.val - i.val := ENat.natCast_lt_natCast.mp (far.trans_le forward)
    have b : 3 < l.length - (j.val - i.val) := ENat.natCast_lt_natCast.mp (far.trans_le backward)
    omega
  have steps : HasUnitSteps H := unit_steps_of_order order
  obtain ⟨color, good, zero⟩ := pack_spaced_cycle H steps marked spaced
  let restrict (v : BeforeTerminals G key) : Core G key := ⟨v.val, nonePrivate _, v.property⟩
  let f : G.induce (BeforeTerminals G key) →g H :=
    { toFun := e.symm ∘ restrict
      map_rel' := by
        intro u v edge
        change (G.induce (Core G key)).Adj (e (e.symm (restrict u))) (e (e.symm (restrict v)))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact edge }
  refine ⟨color ∘ f, packing_pullback f good ?_, ?_⟩
  · intro u v different same
    have same' : restrict u = restrict v := e.symm.injective same
    exact (different (Subtype.ext (congrArg (fun x : Core G key => x.val) same'))).elim
  · intro v isMark
    apply zero (f v)
    change IsMark G key (e (e.symm (restrict v))).val
    rwa [Equiv.apply_symm_apply]

end ZeroSaturatedPacking
