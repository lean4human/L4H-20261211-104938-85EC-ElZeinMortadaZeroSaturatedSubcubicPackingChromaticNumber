import PackingGaps

namespace ZeroSaturatedPacking

def RangedWord (w : List ℕ) : Prop :=
  ∀ c ∈ w, 1 ≤ c ∧ c ≤ 4

private theorem motif_word_length {m : Motif} (safe : SafeMotif m = true) :
    m.word.length = m.spine + (m.left - 1) + (m.right - 1) :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp safe).2

private theorem ranged_motif_spine {m : Motif} (safe : SafeMotif m = true) :
    RangedWord (m.word.take m.spine) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hc)
  exact safe_motif_colors m safe ⟨i, hi⟩

private theorem prefix_offsets (A B : List ℕ) :
    markOffsets (A ++ B) = markOffsets A ++ (markOffsets B).map (A.sum + ·) := by
  induction A with
  | nil => simp [markOffsets]
  | cons a A ih =>
    simp only [List.cons_append, markOffsets, List.sum_cons, ih, List.map_append,
      List.map_map, List.cons.injEq, true_and]
    congr 1
    simp [Function.comp_def, Nat.add_assoc]

private theorem positive_offsets {gaps : List ℕ} (long : ∀ d ∈ gaps, 4 ≤ d) :
    ∀ n ∈ markOffsets gaps, 0 < n := by
  cases gaps with
  | nil => simp [markOffsets]
  | cons d ds =>
    have bound := long d (by simp)
    intro n hn
    simp only [markOffsets, List.mem_cons, List.mem_map] at hn
    rcases hn with rfl | ⟨j, _, rfl⟩ <;> omega

private theorem base_distance (d : ℕ) (long : 3 ≤ d) :
    ∃ (r : Fin 4) (extra : ℕ), d = r.val + 3 + extra ∧ (extra = 0 ∨ 4 ≤ extra) := by
  by_cases short : d < 7
  · refine ⟨⟨d - 3, by omega⟩, 0, ?_, Or.inl rfl⟩
    change d = (d - 3) + 3 + 0
    omega
  · exact ⟨0, d - 3, by simp; omega, Or.inr (by omega)⟩

private theorem extension_gaps (n : ℕ) (allowed : n = 0 ∨ 4 ≤ n) :
    ∃ seq : List ℕ, seq.sum = n ∧ (∀ d ∈ seq, 4 ≤ d) ∧ (n = 0 ∨ n ∈ markOffsets seq) := by
  rcases allowed with rfl | long
  · exact ⟨[], by simp, by simp, Or.inl rfl⟩
  · exact ⟨[n], by simp, by simpa using long, Or.inr (by simp [markOffsets])⟩

private theorem stream (initial : List ℕ) (safe : SafeWord initial)
    (ranged : RangedWord initial) (last : initial.drop (initial.length - 4) = state)
    (gaps : List ℕ) (long : ∀ d ∈ gaps, 4 ≤ d) :
    ∃ w : List ℕ, w.length = gaps.sum ∧ SafeWord (initial ++ w) ∧
      RangedWord (initial ++ w) ∧
      (initial ++ w).drop ((initial ++ w).length - 4) = state ∧
      ∀ x ∈ markOffsets gaps, w[x - 1]? = some 1 := by
  by_cases noGaps : gaps = []
  · subst gaps
    exact ⟨[], by simp, by simpa using safe, by simpa using ranged, by simpa using last,
      by simp [markOffsets]⟩
  obtain ⟨w, size, loop, marks⟩ := color_marked_gaps gaps noGaps long
  have safeStream := append_at_state safe (fun i => (ranged _ (List.getElem_mem i.isLt)).2)
    last loop.safe
  refine ⟨w, size, safeStream, ?_, ?_, marks⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (ranged c) (loop.colors c)
  · have length : (initial ++ w).length - 4 = initial.length + (w.length - 4) := by
      simp only [List.length_append]
      have := loop.enough
      omega
    rw [length, ← List.drop_drop]
    simpa using loop.terminal

/-- Glue arbitrary marked gaps to checked endpoint words while preserving
both endpoint templates in the resulting linear word. -/
theorem decorated_path_word (leftSize rightSize : Fin 3) (leftDist rightDist : ℕ)
    (leftLong : 3 ≤ leftDist) (rightLong : 3 ≤ rightDist)
    (middle : List ℕ) (spaced : ∀ d ∈ middle, 4 ≤ d) :
    ∃ (L R : Motif) (w : List ℕ),
      SafeMotif L = true ∧ SafeMotif R = true ∧
      L.left = attachmentSize leftSize ∧ L.right = 0 ∧ R.left = 0 ∧
      R.right = attachmentSize rightSize ∧ 4 ≤ L.spine ∧ 4 ≤ R.spine ∧
      w.length = leftDist + middle.sum + rightDist + 1 ∧
      SafeWord w ∧ RangedWord w ∧
      w.take L.spine = L.word.take L.spine ∧
      w.drop (w.length - R.spine) = R.word.take R.spine ∧
      w[leftDist]? = some 1 ∧
      ∀ x ∈ markOffsets middle, w[leftDist + x]? = some 1 := by
  obtain ⟨rL, extraL, lenL, allowL⟩ := base_distance leftDist leftLong
  obtain ⟨rR, extraR, lenR, allowR⟩ := base_distance rightDist rightLong
  obtain ⟨L, inL, spineL, kindL, otherL⟩ := left_motifs_cover leftSize rL
  obtain ⟨R, inR, spineR, otherR, kindR⟩ := right_motifs_cover rightSize rR
  have leftCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp left_motifs_checked L inL)
  have rightCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp right_motifs_checked R inR)
  let A := L.word.take L.spine
  let B := R.word.take R.spine
  have Lbound := motif_word_length leftCheck.1
  have Rbound := motif_word_length rightCheck.1
  have sizeA : A.length = L.spine := List.length_take_of_le (by omega)
  have sizeB : B.length = R.spine := List.length_take_of_le (by omega)
  have leftState : A.drop (A.length - 4) = state := by
    rw [sizeA]
    exact beq_iff_eq.mp leftCheck.2
  have rightState : B.take 4 = state := by
    dsimp only [B]
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact beq_iff_eq.mp rightCheck.2
  obtain ⟨pre, sumPre, longPre, firstMark⟩ := extension_gaps extraL allowL
  obtain ⟨post, sumPost, longPost, _⟩ := extension_gaps extraR allowR
  have longAll : ∀ d ∈ pre ++ middle ++ post, 4 ≤ d := by
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (pre | between) | post
    · exact longPre d pre
    · exact spaced d between
    · exact longPost d post
  obtain ⟨P, plen, safeAP, rangeAP, stateAP, allMarks⟩ :=
    stream A (safe_motif_spine L leftCheck.1 (by omega)) (ranged_motif_spine leftCheck.1)
      leftState (pre ++ middle ++ post) longAll
  let W := A ++ P ++ B.drop 4
  have lenAP : (A ++ P).length = L.spine + extraL + middle.sum + extraR := by
    simp [sizeA, plen, sumPre, sumPost]
    omega
  have total : W.length = leftDist + middle.sum + rightDist + 1 := by
    show ((A ++ P) ++ B.drop 4).length = _
    simp only [List.length_append, List.length_drop, sizeA, plen, List.sum_append,
      sumPre, sumPost, sizeB]
    omega
  have safe : SafeWord W := by
    change SafeWord ((A ++ P) ++ B.drop 4)
    exact join_terminal_words safeAP (safe_motif_spine R rightCheck.1 (by omega))
      (fun i => (rangeAP _ (List.getElem_mem i.isLt)).2) stateAP rightState
  have ranged : RangedWord W := by
    intro c hc
    have belongs : c ∈ (A ++ P) ++ B.drop 4 := by simpa [W, List.append_assoc] using hc
    rcases List.mem_append.mp belongs with left | right
    · exact rangeAP _ left
    · exact ranged_motif_spine rightCheck.1 _ (List.mem_of_mem_drop right)
  refine ⟨L, R, W, leftCheck.1, rightCheck.1, kindL, otherL, otherR, kindR,
    by omega, by omega, total, safe, ranged, ?_, ?_, ?_, ?_⟩
  · change ((A ++ P) ++ B.drop 4).take L.spine = A
    rw [List.append_assoc, ← sizeA, List.take_left]
  · change ((A ++ P) ++ B.drop 4).drop (W.length - R.spine) = B
    have index : W.length - R.spine = (A ++ P).length - 4 := by
      simp only [W, List.length_append, List.length_drop, sizeB]
      simp only [List.length_append] at lenAP
      omega
    rw [index, List.drop_append_of_le_length (by omega), stateAP, ← rightState, List.take_append_drop]
  · have ap : leftDist < (A ++ P).length := by omega
    change ((A ++ P) ++ B.drop 4)[leftDist]? = _
    rw [List.getElem?_append_left ap]
    rcases firstMark with zero | mark
    · have pos : leftDist = A.length - 1 := by omega
      rw [List.getElem?_append_left (by omega), pos]
      have four := congrArg (fun w : List ℕ => w[3]?) leftState
      simp only [List.getElem?_drop] at four
      rw [show A.length - 4 + 3 = A.length - 1 by omega] at four
      simpa [state] using four
    · have inAll : extraL ∈ markOffsets (pre ++ middle ++ post) := by
        rw [prefix_offsets, prefix_offsets]
        simp only [List.mem_append]
        exact Or.inl (Or.inl mark)
      have ep := positive_offsets longPre _ mark
      rw [List.getElem?_append_right (by omega)]
      rw [show leftDist - A.length = extraL - 1 by omega]
      exact allMarks extraL inAll
  · intro x hx
    have inAll : extraL + x ∈ markOffsets (pre ++ middle ++ post) := by
      rw [prefix_offsets, prefix_offsets, sumPre]
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    have xp : 0 < x := positive_offsets spaced x hx
    have atP := allMarks (extraL + x) inAll
    have inP : extraL + x - 1 < P.length := by
      by_contra! outside
      rw [List.getElem?_eq_none (by omega)] at atP
      contradiction
    have ap : leftDist + x < (A ++ P).length := by
      simp only [List.length_append, sizeA]
      omega
    change ((A ++ P) ++ B.drop 4)[leftDist + x]? = _
    rw [List.getElem?_append_left ap, List.getElem?_append_right (by omega)]
    rw [show leftDist + x - A.length = extraL + x - 1 by omega]
    exact atP

end ZeroSaturatedPacking
