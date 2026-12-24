import PackingOrder

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem original_chain_bound {key : V → ℕ} {l : List (Core G key)}
    (chain : l.IsChain (G.induce (Core G key)).Adj)
    {i j : ℕ} (ordered : i ≤ j) (inside : j < l.length) :
    G.edist l[i].val l[j].val ≤ ((j - i : ℕ) : ℕ∞) := by
  have lift : G.edist l[i].val l[j].val ≤ (G.induce (Core G key)).edist l[i] l[j] :=
    edist_of_edge_collapse Subtype.val (fun _ _ e => Or.inr e) _ _
  exact lift.trans (chain_edist_le chain ordered inside)

theorem indexed_marks {key : V → ℕ} (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    {l : List (Core G key)} (positive : 0 < l.length) (nodup : l.Nodup)
    (chain : l.IsChain (G.induce (Core G key)).Adj) :
    ∃ marks : List ℕ,
      (∀ x ∈ marks, x < l.length) ∧
      marks.IsChain (fun i j => i + 4 ≤ j) ∧
      (∀ i : Fin l.length, i.val ∈ marks ↔ IsMark G key l[i.val].val) ∧
      (∀ t : TerminalCycle G l[0].val, terminalAt G l[0].val = some t →
        ∀ x ∈ marks, 3 ≤ x) ∧
      (∀ t : TerminalCycle G l[l.length - 1].val, terminalAt G l[l.length - 1].val = some t →
        ∀ x ∈ marks, x + 4 ≤ l.length) := by
  classical
  let selected : List (Fin l.length) :=
    (List.finRange l.length).filter (fun i => decide (IsMark G key l[i.val].val))
  let marks := selected.map (fun i => i.val)
  have belongs (i : Fin l.length) : i ∈ selected ↔ IsMark G key l[i.val].val := by
    simp [selected]
  have mapBelongs (i : Fin l.length) : i.val ∈ marks ↔ IsMark G key l[i.val].val := by
    constructor
    · intro hi
      obtain ⟨j, hj, je⟩ := List.mem_map.mp hi
      have eq : j = i := Fin.ext je
      subst j
      exact (belongs i).mp hj
    · intro mark
      exact List.mem_map.mpr ⟨i, (belongs i).mpr mark, rfl⟩
  have order : selected.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have steps : selected.IsChain (fun a b => a.val + 4 ≤ b.val) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hIndex : i < selected.length := by omega
    let a := selected[i]
    let b := selected[i + 1]
    have earlier : a.val < b.val := List.pairwise_iff_getElem.mp order _ _ hIndex hi (by omega)
    have ha := (belongs a).mp (List.getElem_mem hIndex)
    have hb := (belongs b).mp (List.getElem_mem hi)
    have different : l[a.val].val ≠ l[b.val].val := by
      intro eq
      have vertices : l[a.val] = l[b.val] := Subtype.ext eq
      have := nodup.getElem_inj_iff.mp vertices
      omega
    have bound := original_chain_bound G chain earlier.le b.isLt
    have far := (mark_spacing G connected noPacking zeroSat different ha hb).trans_le bound
    have hgap : 3 < b.val - a.val := ENat.natCast_lt_natCast.mp far
    change a.val + 4 ≤ b.val
    omega
  refine ⟨marks, ?_, (List.isChain_map Fin.val).mpr steps, mapBelongs, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  · intro t chosen x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have mark := (belongs i).mp hi
    have far := terminal_root_spacing G mark chosen zeroSat
    rw [SimpleGraph.edist_comm] at far
    have bound := original_chain_bound G chain (Nat.zero_le i.val) i.isLt
    have hgap : 2 < i.val - 0 := ENat.natCast_lt_natCast.mp (far.trans_le bound)
    omega
  · intro t chosen x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have mark := (belongs i).mp hi
    have far := terminal_root_spacing G mark chosen zeroSat
    have bound := original_chain_bound G chain (show i.val ≤ l.length - 1 by omega) (by omega)
    have hgap : 2 < l.length - 1 - i.val := ENat.natCast_lt_natCast.mp (far.trans_le bound)
    omega

end ZeroSaturatedPacking
