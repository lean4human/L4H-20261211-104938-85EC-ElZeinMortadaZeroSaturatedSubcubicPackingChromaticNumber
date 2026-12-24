import PackingTemplates

namespace ZeroSaturatedPacking

/-- Convert successive spine positions to their gap lengths. -/
def gapsAfter (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - start) :: gapsAfter x xs

theorem gapsAfter_long {start : ℕ} {positions : List ℕ}
    (spaced : (start :: positions).IsChain (fun a b => a + 4 ≤ b)) :
    ∀ d ∈ gapsAfter start positions, 4 ≤ d := by
  induction positions generalizing start with
  | nil => simp [gapsAfter]
  | cons x xs ih =>
    obtain ⟨gap, tail⟩ := List.isChain_cons_cons.mp spaced
    intro d hd
    simp only [gapsAfter, List.mem_cons] at hd
    rcases hd with rfl | ht
    · omega
    · exact ih tail d ht

theorem gapsAfter_offsets {start : ℕ} {positions : List ℕ}
    (spaced : (start :: positions).IsChain (fun a b => a + 4 ≤ b)) :
    ∀ x ∈ positions, start < x ∧ x - start ∈ markOffsets (gapsAfter start positions) := by
  induction positions generalizing start with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨distance, tail⟩ := List.isChain_cons_cons.mp spaced
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | inside
    · exact ⟨by omega, List.mem_cons_self⟩
    · obtain ⟨after, offsets⟩ := ih tail x inside
      refine ⟨by omega, List.mem_cons_of_mem _ (List.mem_map.mpr ?_)⟩
      exact ⟨x - a, offsets, by omega⟩

theorem gapsAfter_sum {start last : ℕ} {middle : List ℕ}
    (spaced : (start :: (middle ++ [last])).IsChain (fun a b => a + 4 ≤ b)) :
    (gapsAfter start (middle ++ [last])).sum = last - start := by
  induction middle generalizing start with
  | nil => simp [gapsAfter]
  | cons a rest ih =>
    have chain : (start :: a :: (rest ++ [last])).IsChain (fun u v => u + 4 ≤ v) := spaced
    obtain ⟨distance, tail⟩ := List.isChain_cons_cons.mp chain
    have position : a ≤ last := by
      have h := gapsAfter_offsets tail last (List.mem_append_right _ (by simp))
      omega
    simp only [List.cons_append, gapsAfter, List.sum_cons, ih tail]
    omega

/-- Color a marked interval supplied as actual ordered positions, including its far endpoint. -/
theorem color_marked_interval {start last : ℕ} {middle : List ℕ}
    (spaced : (start :: (middle ++ [last])).IsChain (fun a b => a + 4 ≤ b)) :
    ∃ word : List ℕ, word.length = last - start ∧ StateLoop word ∧
      ∀ x ∈ middle ++ [last], word[x - start - 1]? = some 1 := by
  have nonempty : gapsAfter start (middle ++ [last]) ≠ [] := by
    cases middle <;> simp [gapsAfter]
  obtain ⟨word, length, loop, marking⟩ :=
    color_marked_gaps _ nonempty (gapsAfter_long spaced)
  exact ⟨word, length.trans (gapsAfter_sum spaced), loop,
    fun x hx => marking (x - start) (gapsAfter_offsets spaced x hx).2⟩

theorem join_terminal_words {L R : List ℕ}
    (leftSafe : SafeWord L) (rightSafe : SafeWord R)
    (leftColors : ∀ i : Fin L.length, L[i.val] ≤ 4)
    (leftState : L.drop (L.length - 4) = state) (rightState : R.take 4 = state) :
    SafeWord (L ++ R.drop 4) := by
  apply append_at_state leftSafe leftColors leftState
  rw [← rightState, List.take_append_drop]
  exact rightSafe

theorem gapsAfter_finish_mem {start : ℕ} {positions : List ℕ}
    (spaced : (start :: positions).IsChain (fun a b => a + 4 ≤ b)) :
    start + (gapsAfter start positions).sum ∈ start :: positions := by
  induction positions generalizing start with
  | nil => simp [gapsAfter]
  | cons x xs ih =>
    obtain ⟨gap, tail⟩ := List.isChain_cons_cons.mp spaced
    have endpoint := ih tail
    have index : start + (gapsAfter start (x :: xs)).sum = x + (gapsAfter x xs).sum := by
      simp only [gapsAfter, List.sum_cons]
      omega
    rw [index]
    exact List.mem_cons_of_mem _ endpoint

end ZeroSaturatedPacking
