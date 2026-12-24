import PackingRoles
import PackingSpine

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem indexed_terminal_at_end {key : V → ℕ} {l : List (Core G key)}
    (nodup : l.Nodup) (chain : l.IsChain (G.induce (Core G key)).Adj)
    (i : Fin l.length) {t : TerminalCycle G l[i.val].val}
    (chosen : terminalAt G l[i.val].val = some t) :
    i.val = 0 ∨ i.val + 1 = l.length := by
  by_contra! inside
  have iBound := i.isLt
  have first : 0 < i.val := by omega
  have last : i.val + 1 < l.length := by omega
  have steps := List.isChain_iff_getElem.mp chain
  have prev : G.Adj l[i.val].val l[i.val - 1].val := by
    have edge := steps (i.val - 1) (by omega)
    simpa only [Nat.sub_add_cancel first, SimpleGraph.induce_adj] using edge.symm
  have next : G.Adj l[i.val].val l[i.val + 1].val := steps i.val last
  obtain ⟨_, _, _, unique⟩ := terminal_root_one_neighbor G (key := key) chosen
  have same : l[i.val - 1] = l[i.val + 1] :=
    Subtype.ext ((unique _ (l[i.val - 1]).property prev).trans
      (unique _ (l[i.val + 1]).property next).symm)
  have := nodup.getElem_inj_iff.mp same
  omega

/-- If a spanning path order has an additional closing edge, none of
its vertices can be the root of a terminal attachment. -/
theorem no_terminal_from_closing {key : V → ℕ} {l : List (Core G key)}
    (long : 3 ≤ l.length) (nodup : l.Nodup) (chain : l.IsChain (G.induce (Core G key)).Adj)
    (closing : G.Adj l[0].val l[l.length - 1].val)
    (i : Fin l.length) {t : TerminalCycle G l[i.val].val}
    (chosen : terminalAt G l[i.val].val = some t) : False := by
  rcases indexed_terminal_at_end G nodup chain i chosen with eq | eq
  · have h : l[i.val] = l[0] := nodup.getElem_inj_iff.mpr eq
    have closingAt : G.Adj l[i.val].val l[l.length - 1].val := by simpa only [h] using closing
    have stepAt : G.Adj l[i.val].val l[1].val := by
      simpa only [h, Nat.zero_add, SimpleGraph.induce_adj] using (List.isChain_iff_getElem.mp chain) 0 (by omega)
    obtain ⟨_, _, _, unique⟩ := terminal_root_one_neighbor G (key := key) chosen
    have same : l[1] = l[l.length - 1] :=
      Subtype.ext ((unique _ (l[1]).property stepAt).trans
        (unique _ (l[l.length - 1]).property closingAt).symm)
    have := nodup.getElem_inj_iff.mp same
    omega
  · have h : l[i.val] = l[l.length - 1] := nodup.getElem_inj_iff.mpr (by omega)
    have closingAt : G.Adj l[i.val].val l[0].val := by simpa only [h] using closing.symm
    have iPos : 0 < i.val := by omega
    have stepAt : G.Adj l[i.val].val l[i.val - 1].val := by
      simpa only [Nat.sub_add_cancel iPos, SimpleGraph.induce_adj] using
        ((List.isChain_iff_getElem.mp chain) (i.val - 1) (by omega)).symm
    obtain ⟨_, _, _, unique⟩ := terminal_root_one_neighbor G (key := key) chosen
    have same : l[0] = l[i.val - 1] :=
      Subtype.ext ((unique _ (l[0]).property closingAt).trans
        (unique _ (l[i.val - 1]).property stepAt).symm)
    have := nodup.getElem_inj_iff.mp same
    omega

/-- Walking along successive positions in a spanning order gives
an upper bound on the distance between its vertices. -/
theorem chain_edist_le {W : Type*} {H : SimpleGraph W} {l : List W}
    (chain : l.IsChain H.Adj) {i j : ℕ} (ordered : i ≤ j) (inside : j < l.length) :
    H.edist l[i] l[j] ≤ ((j - i : ℕ) : ℕ∞) := by
  have walks : ∃ p : H.Walk l[i] l[j], p.length = j - i := by
    induction j, ordered using Nat.le_induction with
    | base => exact ⟨Walk.nil, by simp⟩
    | succ j h ih =>
      obtain ⟨p, len⟩ := ih (by omega)
      refine ⟨p.concat (List.isChain_iff_getElem.mp chain j inside), ?_⟩
      rw [Walk.length_concat, len]
      omega
  obtain ⟨p, length⟩ := walks
  rw [← length]
  exact p.edist_le

end ZeroSaturatedPacking
