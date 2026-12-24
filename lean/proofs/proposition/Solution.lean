import Target
import PackingComponents
import PackingPathAssembly
import PackingCycleAssembly

open SimpleGraph ZeroSaturatedPacking

/-- The exact frozen target follows from its connected case. -/
theorem ZeroSaturatedPacking.target_of_connected (connectedCase : ConnectedConjecture) : wishpool_target_prop := by
  intro V finite equality G adjacent subcubic zeroSat short
  classical
  suffices ∃ color : V → Fin 4, IsPacking G color by
    obtain ⟨color, packing⟩ := this
    refine ⟨color, ?_⟩
    intro u v distinct same
    have value := packing u v distinct same
    generalize hc : color u = c at value ⊢
    fin_cases c <;> simpa [threshold] using value
  apply packing_of_components G
  intro c
  let H := G.induce c.supp
  have connection : H.Connected := c.connected_toSimpleGraph
  have adjClosed {u v : V} (hu : u ∈ c.supp) (edge : G.Adj u v) : v ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp hu edge
  have degree (u : c.supp) : H.degree u = G.degree u.val :=
    G.degree_induce_of_neighborSet_subset (fun _ edge => adjClosed u.property edge)
  apply connectedCase c.supp H connection
  · intro v
    rw [degree]
    exact subcubic v.val
  · intro u v edge
    rw [degree, degree]
    exact zeroSat u.val v.val edge
  · intro v cubic
    rw [degree] at cubic
    rcases short v.val cubic with ⟨a, b, va, vb, ab, e1, e2, e3⟩ |
        ⟨a, b, d, va, vb, vd, ab, ad, bd, e1, e2, e3, e4⟩
    · let a' : c.supp := ⟨a, adjClosed v.property e1⟩
      let b' : c.supp := ⟨b, adjClosed a'.property e2⟩
      exact Or.inl ⟨a', b', fun eq => va (congrArg Subtype.val eq),
        fun eq => vb (congrArg Subtype.val eq), fun eq => ab (congrArg Subtype.val eq),
        e1, e2, e3⟩
    · let a' : c.supp := ⟨a, adjClosed v.property e1⟩
      let b' : c.supp := ⟨b, adjClosed a'.property e2⟩
      let d' : c.supp := ⟨d, adjClosed b'.property e3⟩
      exact Or.inr ⟨a', b', d', fun eq => va (congrArg Subtype.val eq),
        fun eq => vb (congrArg Subtype.val eq), fun eq => vd (congrArg Subtype.val eq),
        fun eq => ab (congrArg Subtype.val eq), fun eq => ad (congrArg Subtype.val eq),
        fun eq => bd (congrArg Subtype.val eq), e1, e2, e3, e4⟩

theorem ZeroSaturatedPacking.connected_solution :
    ZeroSaturatedPacking.ConnectedConjecture := by
  intro V finite equality G adjacent connected subcubic zeroSat short
  classical
  by_contra noPacking
  let key (v : V) : ℕ := (Fintype.equivFin V v).val
  have keyInjective : Function.Injective key := by
    intro u v equal
    exact (Fintype.equivFin V).injective (Fin.ext equal)
  obtain ⟨coreConnected, coreDegrees⟩ := ZeroSaturatedPacking.core_degree_two G
    keyInjective connected subcubic zeroSat short noPacking
  obtain ⟨l, nonempty, nodup, spans, chain, order⟩ := ZeroSaturatedPacking.degree_two_spine
    (G.induce (ZeroSaturatedPacking.Core G key)) coreConnected coreDegrees
  have positive : 0 < l.length := by
    cases l with
    | nil => exact (nonempty rfl).elim
    | cons _ _ => simp
  by_cases closed : 3 ≤ l.length ∧ G.Adj l[0].val l[l.length - 1].val
  · obtain ⟨c, good, marked⟩ := ZeroSaturatedPacking.pack_closed_core G key connected noPacking
      zeroSat l closed.1 nodup spans chain closed.2 order
    exact noPacking (ZeroSaturatedPacking.packing_after_terminals_suffices G key connected noPacking good marked)
  · have linear (i j : Fin l.length) (earlier : i.val < j.val)
        (edge : G.Adj l[i.val].val l[j.val].val) : j.val = i.val + 1 := by
      rcases order i j earlier edge with consecutive | ⟨first, last⟩
      · exact consecutive
      · by_contra notSuccessive
        have long : 3 ≤ l.length := by omega
        have atFirst : l[i.val] = l[0] := nodup.getElem_inj_iff.mpr first
        have atLast : l[j.val] = l[l.length - 1] := nodup.getElem_inj_iff.mpr (by omega)
        have edgeAtEnds : G.Adj l[0].val l[l.length - 1].val := by
          simpa only [atFirst, atLast] using edge
        exact closed ⟨long, edgeAtEnds⟩
    obtain ⟨c, good, marked⟩ := ZeroSaturatedPacking.pack_open_core G key connected noPacking
      zeroSat l positive nodup spans chain linear
    exact noPacking (ZeroSaturatedPacking.packing_after_terminals_suffices G key connected noPacking good marked)

theorem wishpool_solution : wishpool_target_prop :=
  ZeroSaturatedPacking.target_of_connected ZeroSaturatedPacking.connected_solution
