import PackingLinear
import PackingMarks
import PackingSlots

namespace ZeroSaturatedPacking

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A spanning core order without a closing edge is the spine of the
intermediate graph with terminal cycles still attached. -/
theorem pack_open_core (key : V → ℕ) (connected : G.Connected)
    (noPacking : ¬ ∃ color : V → Fin 4, IsPacking G color)
    (zeroSat : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v ≠ 3)
    (l : List (Core G key)) (positive : 0 < l.length) (nodup : l.Nodup)
    (span : ∀ v : Core G key, v ∈ l) (chain : l.IsChain (G.induce (Core G key)).Adj)
    (order : ∀ i j : Fin l.length, i.val < j.val → G.Adj l[i.val].val l[j.val].val →
      j.val = i.val + 1) :
    ∃ color : BeforeTerminals G key → Fin 4,
      IsPacking (G.induce (BeforeTerminals G key)) color ∧
        ∀ v : BeforeTerminals G key, IsMark G key v.val → color v = 0 := by
  classical
  let leftRoot : V := l[0].val
  let rightRoot : V := l[l.length - 1].val
  let leftTerminal := terminalAt G leftRoot
  let rightTerminal := terminalAt G rightRoot
  let base := l.map Subtype.val
  let A := terminalList leftTerminal
  let B := terminalList rightTerminal
  let labels := base ++ A ++ B
  let index (x : V) := labels.idxOf x
  have noSingletonTerminal (single : l.length = 1) {u : Core G key} {t : TerminalCycle G u.val}
      (chosen : terminalAt G u.val = some t) : False := by
    obtain ⟨v, keeps, edge, _⟩ := terminal_root_one_neighbor G chosen
    obtain ⟨i, hi, eachI⟩ := List.getElem_of_mem (span u)
    obtain ⟨j, hj, eachJ⟩ := List.getElem_of_mem (span (⟨v, keeps⟩ : Core G key))
    have same : i = j := by omega
    subst j
    have equal : u.val = v := congrArg Subtype.val (eachI.symm.trans eachJ)
    exact edge.ne equal
  have private_left {x : V} (mem : x ∈ A) : IsPrivate G x := by
    obtain ⟨t, chosen, inside⟩ := mem_terminalList.mp mem
    exact ⟨leftRoot, t, chosen, inside⟩
  have private_right {x : V} (mem : x ∈ B) : IsPrivate G x := by
    obtain ⟨t, chosen, inside⟩ := mem_terminalList.mp mem
    exact ⟨rightRoot, t, chosen, inside⟩
  have in_terminal {x : V} (privateVertex : IsPrivate G x) : x ∈ A ∨ x ∈ B := by
    obtain ⟨u, terminal, chosen, inside⟩ := privateVertex
    have uCore := cubic_kept G key (terminalAt_cubic G chosen)
    obtain ⟨i, hi, spot⟩ := List.getElem_of_mem (span (⟨u, uCore⟩ : Core G key))
    have eq : l[i].val = u := congrArg Subtype.val spot
    subst u
    let j : Fin l.length := ⟨i, hi⟩
    have position := indexed_terminal_at_end G nodup chain j chosen
    have owns : x ∈ terminalList (terminalAt G l[i].val) :=
      mem_terminalList.mpr ⟨terminal, chosen, inside⟩
    rcases position with first | last
    · left
      have same : l[i] = l[0] := nodup.getElem_inj_iff.mpr first
      have value : l[i].val = l[0].val := congrArg Subtype.val same
      rw [value] at owns
      exact owns
    · right
      have same : l[i] = l[l.length - 1] := nodup.getElem_inj_iff.mpr (by change i + 1 = l.length at last; omega)
      have value : l[i].val = l[l.length - 1].val := congrArg Subtype.val same
      rw [value] at owns
      exact owns
  have base_nodup : base.Nodup := nodup.map Subtype.val_injective
  have not_base {x : V} (p : IsPrivate G x) : x ∉ base := by
    intro hx
    obtain ⟨v, _, eq⟩ := List.mem_map.mp hx
    exact v.property.1 (eq.symm ▸ p)
  have disjoint_ends {x : V} (inA : x ∈ A) (inB : x ∈ B) : False := by
    obtain ⟨a, chosenA, xa⟩ := mem_terminalList.mp inA
    obtain ⟨b, chosenB, xb⟩ := mem_terminalList.mp inB
    have equal := private_root_unique G chosenA chosenB xa xb
    have eq : l[0] = l[l.length - 1] := Subtype.ext equal
    have lastEq := nodup.getElem_inj_iff.mp eq
    exact noSingletonTerminal (by omega) chosenA
  have labels_nodup : labels.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨base_nodup, terminalList_nodup _, ?_⟩,
      terminalList_nodup _, ?_⟩
    · intro x hx y hy same
      subst y
      exact not_base (private_left hy) hx
    · intro x hx y hy same
      subst y
      rcases List.mem_append.mp hx with hBase | hLeft
      · exact not_base (private_right hy) hBase
      · exact disjoint_ends hLeft hy
  have all_listed (v : BeforeTerminals G key) : v.val ∈ labels := by
    by_cases p : IsPrivate G v.val
    · rcases in_terminal p with a | b
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr a)))
      · exact List.mem_append.mpr (Or.inr b)
    · have kept : v.val ∈ Core G key := ⟨p, v.property⟩
      have inBase : v.val ∈ base := List.mem_map.mpr ⟨⟨v.val, kept⟩, span _, rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl inBase)))
  let m : Motif := ⟨l.length, terminalSize leftTerminal, terminalSize rightTerminal,
    List.replicate labels.length 1⟩
  have shape : MotifShape m := by
    refine ⟨positive, ?_, terminalSize_legal _, terminalSize_legal _⟩
    show (List.replicate labels.length 1).length = l.length + _ + _
    simp [labels, base, A, B, m, terminalList_length, Nat.add_assoc]
  have atBase (i : Fin l.length) : index l[i.val].val = i.val := by
    have valid : i.val < labels.length := by
      simp only [labels, base, List.length_append, List.length_map]
      have := i.isLt
      omega
    have found : labels[i.val] = l[i.val].val := by
      change ((base ++ A) ++ B)[i.val] = _
      rw [List.getElem_append_left (by simp [base]; have := i.isLt; omega),
        List.getElem_append_left (by simp [base]), List.getElem_map]
    simpa only [found] using labels_nodup.idxOf_getElem i.val valid
  have atLeft (i : Fin A.length) : index A[i.val] = l.length + i.val := by
    have memA : A[i.val] ∈ A := List.getElem_mem i.isLt
    have outside := not_base (private_left memA)
    change ((base ++ A) ++ B).idxOf A[i.val] = _
    rw [List.idxOf_append_of_mem (List.mem_append.mpr (Or.inr memA)),
      List.idxOf_append_of_notMem outside, (terminalList_nodup leftTerminal).idxOf_getElem _ i.isLt]
    simp [base]
  have atRight (i : Fin B.length) : index B[i.val] = l.length + A.length + i.val := by
    have memB : B[i.val] ∈ B := List.getElem_mem i.isLt
    have outside : B[i.val] ∉ base ++ A := by
      intro belongs
      exact (List.mem_append.mp belongs).elim
        (not_base (private_right memB)) (fun inA => disjoint_ends inA memB)
    change ((base ++ A) ++ B).idxOf B[i.val] = _
    rw [List.idxOf_append_of_notMem outside, (terminalList_nodup rightTerminal).idxOf_getElem _ i.isLt]
    simp [base]
  have leftIndex : index leftRoot = 0 := atBase ⟨0, positive⟩
  have rightIndex : index rightRoot = l.length - 1 := atBase ⟨l.length - 1, by omega⟩
  have private_edge {x y : V} (p : IsPrivate G x) (edge : G.Adj x y) :
      (index x, index y) ∈ edges m ∨ (index y, index x) ∈ edges m := by
    rcases in_terminal p with inA | inB
    · obtain ⟨t, chosen, inside⟩ := mem_terminalList.mp inA
      have eqA : A = t.interior := by simp [A, chosen, terminalList]
      have ltSize : m.left = t.size := by simp [m, chosen, terminalSize]
      have allSlots (i : Fin t.interior.length) :
          index t.interior[i.val] = l.length + i.val := by
        let j : Fin A.length := ⟨i.val, by rw [eqA]; exact i.isLt⟩
        have node : A[j.val] = t.interior[i.val] := by
          simp only [j]
          simp only [eqA]
        simpa only [node, j] using atLeft j
      rcases t.indexed_edge inside edge index 0 l.length leftIndex allSlots with forward | back
      · exact Or.inl ((motif_edge_pieces _ _ _).mpr (Or.inr (Or.inl (by simpa only [ltSize] using forward))))
      · exact Or.inr ((motif_edge_pieces _ _ _).mpr (Or.inr (Or.inl (by simpa only [ltSize] using back))))
    · obtain ⟨t, chosen, inside⟩ := mem_terminalList.mp inB
      have eqB : B = t.interior := by simp [B, chosen, terminalList]
      have rtSize : m.right = t.size := by simp [m, chosen, terminalSize]
      have posA : A.length = m.left - 1 := terminalList_length _
      have allSlots (i : Fin t.interior.length) :
          index t.interior[i.val] = l.length + (m.left - 1) + i.val := by
        let j : Fin B.length := ⟨i.val, by rw [eqB]; exact i.isLt⟩
        have node : B[j.val] = t.interior[i.val] := by
          simp only [j]
          simp only [eqB]
        simpa only [node, j, posA] using atRight j
      rcases t.indexed_edge inside edge index (l.length - 1) (l.length + (m.left - 1))
          rightIndex allSlots with forward | back
      · exact Or.inl ((motif_edge_pieces _ _ _).mpr (Or.inr (Or.inr (by simpa only [rtSize] using forward))))
      · exact Or.inr ((motif_edge_pieces _ _ _).mpr (Or.inr (Or.inr (by simpa only [rtSize] using back))))
  have core_edge (x y : Core G key) (edge : G.Adj x.val y.val) :
      (index x.val, index y.val) ∈ edges m ∨ (index y.val, index x.val) ∈ edges m := by
    obtain ⟨i, hi, eqI⟩ := List.getElem_of_mem (span x)
    obtain ⟨j, hj, eqJ⟩ := List.getElem_of_mem (span y)
    subst x
    subst y
    have ix : index l[i].val = i := atBase ⟨i, hi⟩
    have jx : index l[j].val = j := atBase ⟨j, hj⟩
    rw [ix, jx]
    rcases lt_trichotomy i j with earlier | equal | later
    · exact Or.inl ((motif_edge_pieces _ _ _).mpr (Or.inl ⟨(order ⟨i, hi⟩ ⟨j, hj⟩ earlier edge).symm, by
        have := order ⟨i, hi⟩ ⟨j, hj⟩ earlier edge; change j = i + 1 at this; change i + 1 < l.length; omega⟩))
    · subst j
      exact (edge.ne rfl).elim
    · exact Or.inr ((motif_edge_pieces _ _ _).mpr (Or.inl ⟨(order ⟨j, hj⟩ ⟨i, hi⟩ later edge.symm).symm, by
        have := order ⟨j, hj⟩ ⟨i, hi⟩ later edge.symm; change i = j + 1 at this; change j + 1 < l.length; omega⟩))
  have indexed_edge (u v : BeforeTerminals G key) (edge : G.Adj u.val v.val) :
      (index u.val, index v.val) ∈ edges m ∨ (index v.val, index u.val) ∈ edges m := by
    by_cases privateU : IsPrivate G u.val
    · exact private_edge privateU edge
    · by_cases privateV : IsPrivate G v.val
      · exact (private_edge privateV edge.symm).symm
      · exact core_edge ⟨u.val, privateU, u.property⟩ ⟨v.val, privateV, v.property⟩ edge
  let slot (v : BeforeTerminals G key) : Fin m.word.length :=
    ⟨index v.val, by simpa [m, index] using List.idxOf_lt_length_of_mem (all_listed v)⟩
  have injective : Function.Injective slot := by
    intro u v same
    apply Subtype.ext
    have indexEq : index u.val = index v.val := congrArg Fin.val same
    have atU : labels[index u.val]? = some u.val := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (all_listed u)), List.getElem_idxOf]
    have atV : labels[index v.val]? = some v.val := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (all_listed v)), List.getElem_idxOf]
    rw [indexEq] at atU
    exact Option.some.inj (atU.symm.trans atV)
  let embedding : G.induce (BeforeTerminals G key) →g motifGraph m :=
    { toFun := slot
      map_rel' := by
        intro u v edge
        exact (motif_edge_list_iff _ _ _).mpr
          ⟨fun eq => edge.ne (injective eq), indexed_edge u v edge⟩ }
  obtain ⟨marks, inSpine, spaced, correct, leftFar, rightFar⟩ :=
    indexed_marks G connected noPacking zeroSat positive nodup chain
  have leftRoom (nonzero : m.left ≠ 0) : ∀ i ∈ marks, 3 ≤ i := by
    cases pick : leftTerminal with
    | none => exact (nonzero (by simp [m, pick, terminalSize])).elim
    | some t => exact leftFar t pick
  have rightRoom (nonzero : m.right ≠ 0) : ∀ i ∈ marks, i + 4 ≤ m.spine := by
    cases pick : rightTerminal with
    | none => exact (nonzero (by simp [m, pick, terminalSize])).elim
    | some t => exact rightFar t pick
  have shortEnds (small : m.spine ≤ 2) : m.left = 0 ∨ m.right = 0 := by
    cases pickA : leftTerminal with
    | none => exact Or.inl (by simp [m, pickA, terminalSize])
    | some a =>
      cases pickB : rightTerminal with
      | none => exact Or.inr (by simp [m, pickB, terminalSize])
      | some b =>
        by_cases single : l.length = 1
        · exact (noSingletonTerminal single pickA).elim
        have two : l.length = 2 := by change l.length ≤ 2 at small; omega
        have step : G.Adj leftRoot rightRoot := by
          have lastIndex : l.length - 1 = 1 := by omega
          have same : l[l.length - 1] = l[1] := nodup.getElem_inj_iff.mpr lastIndex
          simpa only [leftRoot, rightRoot, same, SimpleGraph.induce_adj, Nat.zero_add] using
            (List.isChain_iff_getElem.mp chain) 0 (by omega)
        exact (zeroSat leftRoot rightRoot step (terminalAt_cubic G pickA)
          (terminalAt_cubic G pickB)).elim
  obtain ⟨color, packing, markedColor⟩ := packing_linear_motif m shape marks inSpine spaced
    leftRoom rightRoom shortEnds
  refine ⟨color ∘ embedding, packing_pullback embedding packing
    (fun u v different same => (different (injective same)).elim), ?_⟩
  intro v mark
  have kept := marked_kept G connected noPacking mark
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (span (⟨v.val, kept⟩ : Core G key))
  have equal : l[i].val = v.val := congrArg Subtype.val eq
  have idx : index v.val = i := by simpa only [equal] using atBase ⟨i, hi⟩
  have markAt : IsMark G key l[i].val := by simpa only [equal] using mark
  apply markedColor
  change index v.val ∈ marks
  rw [idx]
  exact (correct ⟨i, hi⟩).mpr markAt

end ZeroSaturatedPacking
