import PackingDecorated

namespace ZeroSaturatedPacking

theorem attachment_legal (s : Fin 3) : LegalAttachment (attachmentSize s) := by
  fin_cases s <;> norm_num [LegalAttachment, attachmentSize]

private theorem length_of_safe {m : Motif} (safe : SafeMotif m = true) :
    m.word.length = m.spine + (m.left - 1) + (m.right - 1) :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp safe).2

private theorem motif_range {m : Motif} (safe : SafeMotif m = true) : RangedWord m.word := by
  intro c mem
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  subst c
  exact safe_motif_colors m safe ⟨i, hi⟩

private theorem encode_motif_packing (m : Motif) (range : RangedWord m.word)
    (distance : ∀ u v : Fin m.word.length, u ≠ v → m.word[u.val] = m.word[v.val] →
      (m.word[u.val] : ℕ∞) < (motifGraph m).edist u v) :
    ∃ color : Fin m.word.length → Fin 4, IsPacking (motifGraph m) color ∧
      ∀ i, (color i).val + 1 = m.word[i.val] := by
  have valid (i : Fin m.word.length) := range _ (List.getElem_mem i.isLt)
  let shade (i : Fin m.word.length) : Fin 4 := ⟨m.word[i.val] - 1, by have := valid i; omega⟩
  have values (i : Fin m.word.length) : (shade i).val + 1 = m.word[i.val] := by
    change m.word[i.val] - 1 + 1 = m.word[i.val]
    have := valid i
    omega
  have thresholds : ∀ c : Fin 4, threshold c = (c.val + 1 : ℕ) := by decide +kernel
  refine ⟨shade, ?_, values⟩
  intro u v different same
  have equal : m.word[u.val] = m.word[v.val] := by rw [← values u, same, values]
  rw [thresholds, values]
  exact distance u v different equal

/-- A short checked motif determines a packing coloring of its entire graph. -/
theorem packing_of_checked_motif (m : Motif) (safe : SafeMotif m = true) :
    ∃ color : Fin m.word.length → Fin 4, IsPacking (motifGraph m) color := by
  obtain ⟨color, proof, _⟩ := encode_motif_packing m (motif_range safe) (safe_motif_edist m safe)
  exact ⟨color, proof⟩

/-- Glue checked terminal motifs and arbitrary long marked gaps into
one packing coloring of a decorated path graph. -/
theorem packing_decorated_path (leftSize rightSize : Fin 3) (leftDist rightDist : ℕ)
    (leftLong : 3 ≤ leftDist) (rightLong : 3 ≤ rightDist)
    (middle : List ℕ) (spaced : ∀ d ∈ middle, 4 ≤ d) :
    ∃ m : Motif, MotifShape m ∧ m.spine = leftDist + middle.sum + rightDist + 1 ∧
      m.left = attachmentSize leftSize ∧ m.right = attachmentSize rightSize ∧
      ∃ color : Fin m.word.length → Fin 4, IsPacking (motifGraph m) color ∧
        ∀ i, (i.val = leftDist ∨ ∃ x ∈ markOffsets middle, i.val = leftDist + x) → color i = 0 := by
  obtain ⟨L, R, w, safeL, safeR, leftL, rightL, leftR, rightR, Llong, Rlong,
    wLength, wSafe, wRange, prefixEq, suffixEq, firstMark, otherMarks⟩ :=
    decorated_path_word leftSize rightSize leftDist rightDist leftLong rightLong middle spaced
  let A := L.word.drop L.spine
  let B := R.word.drop R.spine
  let m : Motif := ⟨w.length, attachmentSize leftSize, attachmentSize rightSize, w ++ A ++ B⟩
  have Llength := length_of_safe safeL
  have Rlength := length_of_safe safeR
  have sl : MotifShape L := ⟨by omega, Llength, by rw [leftL]; exact attachment_legal _,
    Or.inl rightL⟩
  have sr : MotifShape R := ⟨by omega, Rlength, Or.inl leftR,
    by rw [rightR]; exact attachment_legal _⟩
  have sameLeft : m.left = L.left := leftL.symm
  have sameRight : m.right = R.right := rightR.symm
  have sizeA : A.length = m.left - 1 := by
    simp only [A, List.length_drop, Llength, rightL, Nat.zero_sub, Nat.add_zero, sameLeft]
    omega
  have sizeB : B.length = m.right - 1 := by
    simp only [B, List.length_drop, Rlength, leftR, Nat.zero_sub, Nat.add_zero, sameRight]
    omega
  have wordEq : m.word = (w ++ A) ++ B := rfl
  have spineEq : m.spine = w.length := rfl
  have shape : MotifShape m := by
    refine ⟨by rw [spineEq, wLength]; omega, ?_, attachment_legal _, attachment_legal _⟩
    simp only [wordEq, List.length_append, spineEq, sizeA, sizeB]
  have leftFits : L.spine ≤ m.spine := by
    have lengths := congrArg List.length prefixEq
    rw [List.length_take, List.length_take_of_le (by omega)] at lengths
    exact lengths ▸ Nat.min_le_right _ _
  have rightFits : R.spine ≤ m.spine := by
    have lengths := congrArg List.length suffixEq
    rw [List.length_drop, List.length_take_of_le (by omega)] at lengths
    omega
  have spineWord : m.word.take m.spine = w := by
    rw [wordEq, spineEq, List.append_assoc, List.take_left]
  have fullRange : RangedWord m.word := by
    intro c mem
    simp only [wordEq, List.mem_append] at mem
    rcases mem with (fromW | fromA) | fromB
    · exact wRange c fromW
    · exact motif_range safeL c (List.mem_of_mem_drop fromA)
    · exact motif_range safeR c (List.mem_of_mem_drop fromB)
  have spine_lookup {i : ℕ} (inside : i < m.spine) : m.word[i]? = w[i]? := by
    rw [spineEq] at inside
    rw [wordEq, List.getElem?_append_left (by simp; omega), List.getElem?_append_left inside]
  have prefix_lookup {i : ℕ} (inside : i < L.spine) : m.word[i]? = L.word[i]? := by
    have eq := congrArg (fun l : List ℕ => l[i]?) prefixEq
    simp only [List.getElem?_take_of_lt inside] at eq
    exact (spine_lookup (by omega)).trans eq
  have suffix_lookup {i : ℕ} (low : m.spine - R.spine ≤ i) (high : i < m.spine) :
      m.word[i]? = R.word[i - (m.spine - R.spine)]? := by
    have small : i - (m.spine - R.spine) < R.spine := by omega
    have eq := congrArg (fun l : List ℕ => l[i - (m.spine - R.spine)]?) suffixEq
    simp only [List.getElem?_drop, List.getElem?_take_of_lt small] at eq
    rw [show w.length - R.spine + (i - (m.spine - R.spine)) = i by omega] at eq
    exact (spine_lookup high).trans eq
  have leftColors (i : Fin m.word.length) (inside : LeftRegion m L i.val) :
      m.word[i.val] = L.word[(leftProjection sl sameLeft i).val] := by
    let j := leftProjection sl sameLeft i
    have eq : m.word[i.val]? = L.word[j.val]? := by
      rcases inside with room | ⟨lo, hi⟩
      · rw [leftProjection_spine sl sameLeft leftFits _ room]
        exact prefix_lookup room
      · rw [leftProjection_tail sl sameLeft _ lo hi]
        change ((w ++ A) ++ B)[i.val]? = _
        rw [List.getElem?_append_left (by simp only [List.length_append, sizeA]; omega),
          List.getElem?_append_right (by omega)]
        dsimp only [A]
        rw [List.getElem?_drop, spineEq]
    simpa only [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.some.injEq] using eq
  have rightColors (i : Fin m.word.length) (inside : RightRegion m R i.val) :
      m.word[i.val] = R.word[(rightProjection shape sr sameRight rightFits i).val] := by
    let j := rightProjection shape sr sameRight rightFits i
    have eq : m.word[i.val]? = R.word[j.val]? := by
      rcases inside with ⟨lo, hi⟩ | atTail
      · rw [rightProjection_spine shape sr sameRight rightFits _ hi]
        exact suffix_lookup lo hi
      · rw [rightProjection_tail shape sr sameRight rightFits _ atTail]
        change ((w ++ A) ++ B)[i.val]? = _
        rw [List.getElem?_append_right (by simp only [List.length_append, sizeA]; omega)]
        dsimp only [B]
        rw [List.getElem?_drop]
        have split : (w ++ A).length = m.spine + (m.left - 1) := by
          rw [List.length_append, sizeA, spineEq]
        exact congrArg (fun index => R.word[R.spine + (i.val - index)]?) split
    simpa only [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.some.injEq] using eq
  have safeSpine : SafeWord (m.word.take m.spine) := spineWord ▸ wSafe
  have safe := decorated_word_safe shape sl sr sameLeft sameRight leftR Llong Rlong leftFits rightFits
    safeL safeR safeSpine (fun i => (fullRange _ (List.getElem_mem i.isLt)).2) leftColors rightColors
  obtain ⟨color, packing, values⟩ := encode_motif_packing m fullRange safe
  refine ⟨m, shape, wLength, rfl, rfl, color, packing, ?_⟩
  intro i mark
  have found : w[i.val]? = some 1 := by
    rcases mark with eq | ⟨x, hx, eq⟩
    · rw [eq]
      exact firstMark
    · rw [eq]
      exact otherMarks x hx
  have inSpine : i.val < m.spine := by
    by_contra! outside
    rw [List.getElem?_eq_none (by omega)] at found
    contradiction
  have foundFull := (spine_lookup inSpine).trans found
  simp only [List.getElem?_eq_getElem i.isLt, Option.some.injEq] at foundFull
  have value := values i
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

end ZeroSaturatedPacking
