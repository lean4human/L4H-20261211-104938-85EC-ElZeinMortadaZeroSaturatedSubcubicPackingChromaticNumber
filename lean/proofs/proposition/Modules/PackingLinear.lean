import PackingConstruct

namespace ZeroSaturatedPacking

private theorem attachment_code {s : ℕ} (legal : LegalAttachment s) :
    ∃ code : Fin 3, s = attachmentSize code := by
  rcases legal with rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

/-- A decorated path with marked vertices separated by four edges has a
packing coloring of threshold one at those marks. An attached root is
at least three edges from any mark. -/
theorem packing_linear_motif (m : Motif) (shape : MotifShape m)
    (marks : List ℕ) (within : ∀ i ∈ marks, i < m.spine)
    (spaced : marks.IsChain (fun a b => a + 4 ≤ b))
    (leftSpacing : m.left ≠ 0 → ∀ i ∈ marks, 3 ≤ i)
    (rightSpacing : m.right ≠ 0 → ∀ i ∈ marks, i + 4 ≤ m.spine)
    (shortEnds : m.spine ≤ 2 → m.left = 0 ∨ m.right = 0) :
    ∃ color : Fin m.word.length → Fin 4, IsPacking (motifGraph m) color ∧
      ∀ i, i.val ∈ marks → color i = 0 := by
  obtain ⟨leftSize, leftEq⟩ := attachment_code shape.left
  obtain ⟨rightSize, rightEq⟩ := attachment_code shape.right
  let leftPad : ℕ := if m.left = 0 then 3 else 0
  let rightPad : ℕ := if m.right = 0 then 3 else 0
  let padded := m.spine + leftPad + rightPad
  let positions := marks.map (leftPad + ·)
  have leftClear (h : m.left ≠ 0) : leftPad = 0 := by simp [leftPad, h]
  have rightClear (h : m.right ≠ 0) : rightPad = 0 := by simp [rightPad, h]
  have notTooShort : 3 ≤ padded := by
    by_contra! small
    rcases shortEnds (by dsimp [padded] at small; omega) with left | right
    · have pad : leftPad = 3 := by simp [leftPad, left]
      dsimp [padded] at small
      omega
    · have pad : rightPad = 3 := by simp [rightPad, right]
      dsimp [padded] at small
      omega
  have shiftedWithin (i : ℕ) (hi : i ∈ positions) : 3 ≤ i ∧ i + 4 ≤ padded := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    have inside := within j hj
    constructor
    · by_cases attached : m.left = 0
      · have pad : leftPad = 3 := by simp [leftPad, attached]
        omega
      · have far := leftSpacing attached j hj
        omega
    · by_cases attached : m.right = 0
      · have pad : rightPad = 3 := by simp [rightPad, attached]
        dsimp [padded]
        omega
      · have far := rightSpacing attached j hj
        dsimp [padded]
        omega
  have shiftedSpaced : positions.IsChain (fun a b => a + 4 ≤ b) := by
    apply (List.isChain_map (leftPad + ·)).mpr
    exact spaced.imp (fun a b h => by omega)
  have transfer (t : Motif) (tShape : MotifShape t)
      (spine : t.spine = padded) (left : t.left = attachmentSize leftSize)
      (right : t.right = attachmentSize rightSize)
      (c : Fin t.word.length → Fin 4) (pack : IsPacking (motifGraph t) c)
      (zero : ∀ i : Fin t.word.length, i.val ∈ positions → c i = 0) :
      ∃ color : Fin m.word.length → Fin 4, IsPacking (motifGraph m) color ∧
        ∀ i, i.val ∈ marks → color i = 0 := by
    obtain ⟨f, inj, position⟩ := padded_motif_embedding shape tShape
      (leftEq.trans left.symm) (rightEq.trans right.symm)
      leftPad rightPad spine leftClear rightClear
    refine ⟨c ∘ f, packing_pullback f pack (fun u v diff eq => (diff (inj eq)).elim), ?_⟩
    intro i hi
    apply zero (f i)
    rw [position i (within _ hi)]
    exact List.mem_map.mpr ⟨i.val, hi, Nat.add_comm _ _⟩
  cases hPos : positions with
  | nil =>
    by_cases long : 7 ≤ padded
    · obtain ⟨t, form, length, left, right, c, pack, _⟩ :=
        packing_decorated_path leftSize rightSize 3 (padded - 4) (by decide) (by omega) [] (by simp)
      have spine : t.spine = padded := by simp at length; omega
      exact transfer t form spine left right c pack (by simp [hPos])
    · let r : Fin 5 := ⟨padded - 2, by omega⟩
      obtain ⟨t, member, spine, left, right⟩ :=
        short_motifs_cover leftSize rightSize r (fun h => by change padded - 2 = 0 at h; omega)
      have spine' : t.spine = padded := by rw [spine]; change padded - 2 + 2 = padded; omega
      have safe := List.all_eq_true.mp short_motifs_checked t member
      have form : MotifShape t :=
        ⟨by omega, beq_iff_eq.mp (Bool.and_eq_true_iff.mp safe).2,
          by rw [left]; exact attachment_legal leftSize, by rw [right]; exact attachment_legal rightSize⟩
      obtain ⟨c, pack⟩ := packing_of_checked_motif t safe
      exact transfer t form spine' left right c pack (by simp [hPos])
  | cons a rest =>
    let gaps := gapsAfter a rest
    let final := a + gaps.sum
    have finalMem : final ∈ positions := hPos.symm ▸ gapsAfter_finish_mem (hPos ▸ shiftedSpaced)
    have finalBound := (shiftedWithin final finalMem).2
    have firstLong := (shiftedWithin a (hPos.symm ▸ List.mem_cons_self)).1
    have chain : (a :: rest).IsChain (fun x y => x + 4 ≤ y) := hPos ▸ shiftedSpaced
    have tailLong : 3 ≤ padded - 1 - final := by omega
    obtain ⟨t, form, length, left, right, c, pack, zero⟩ :=
      packing_decorated_path leftSize rightSize a (padded - 1 - final) firstLong tailLong
        gaps (gapsAfter_long chain)
    have spine : t.spine = padded := by dsimp [final] at finalBound length; omega
    apply transfer t form spine left right c pack
    intro i hi
    apply zero i
    rw [hPos, List.mem_cons] at hi
    rcases hi with first | later
    · exact Or.inl first
    · obtain ⟨greater, offset⟩ := gapsAfter_offsets chain i.val later
      exact Or.inr ⟨i.val - a, offset, by omega⟩

end ZeroSaturatedPacking
