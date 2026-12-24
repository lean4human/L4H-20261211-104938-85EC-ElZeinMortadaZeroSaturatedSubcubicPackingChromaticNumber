import PackingCyclic
import PackingGaps

namespace ZeroSaturatedPacking

open SimpleGraph

def SpacedOnCycle {n : ℕ} (marked : Fin n → Prop) : Prop :=
  ∀ u v : Fin n, u.val < v.val → marked u → marked v →
    4 ≤ v.val - u.val ∧ 4 ≤ n - (v.val - u.val)

private def rotateIndex {n : ℕ} (anchor i : Fin n) : ℕ :=
  if i.val ≤ anchor.val then i.val + (n - 1 - anchor.val) else i.val - (anchor.val + 1)

private def rotateFin {n : ℕ} (anchor i : Fin n) : Fin n :=
  ⟨rotateIndex anchor i, by
    have := anchor.isLt
    have := i.isLt
    unfold rotateIndex
    split <;> omega⟩

private theorem rotate_injective {n : ℕ} (anchor : Fin n) : Function.Injective (rotateFin anchor) := by
  intro u v same
  have eq : rotateIndex anchor u = rotateIndex anchor v := congrArg Fin.val same
  apply Fin.ext
  have := anchor.isLt
  have := u.isLt
  have := v.isLt
  unfold rotateIndex at eq
  split at eq <;> split at eq <;> omega

private theorem rotate_mod {n : ℕ} (anchor i : Fin n) :
    (i.val : ℤ) + ((n - 1 - anchor.val : ℕ) : ℤ) ≡
      ((rotateFin anchor i).val : ℤ) [ZMOD (n : ℤ)] := by
  change _ ≡ ((rotateIndex anchor i : ℕ) : ℤ) [ZMOD (n : ℤ)]
  apply Int.modEq_iff_dvd.mpr
  have := anchor.isLt
  have := i.isLt
  unfold rotateIndex
  split
  · exact ⟨0, by push_cast; omega⟩
  · exact ⟨-1, by omega⟩

private theorem rotate_spacing {n : ℕ} {marked : Fin n → Prop} (spaced : SpacedOnCycle marked)
    (anchor u v : Fin n) (hu : marked u) (hv : marked v)
    (earlier : (rotateFin anchor u).val < (rotateFin anchor v).val) :
    4 ≤ (rotateFin anchor v).val - (rotateFin anchor u).val ∧
      4 ≤ n - ((rotateFin anchor v).val - (rotateFin anchor u).val) := by
  have ub := u.isLt
  have vb := v.isLt
  have ab := anchor.isLt
  change rotateIndex anchor u < rotateIndex anchor v at earlier
  change 4 ≤ rotateIndex anchor v - rotateIndex anchor u ∧
    4 ≤ n - (rotateIndex anchor v - rotateIndex anchor u)
  rcases lt_trichotomy u.val v.val with f | eq | r
  · obtain ⟨one, two⟩ := spaced u v f hu hv
    by_cases a : u.val ≤ anchor.val <;> by_cases b : v.val ≤ anchor.val <;>
      simp only [rotateIndex, a, b, ite_true, ite_false] at earlier ⊢ <;> omega
  · have eq' := Fin.ext eq
    subst v
    omega
  · obtain ⟨one, two⟩ := spaced v u r hv hu
    by_cases a : u.val ≤ anchor.val <;> by_cases b : v.val ≤ anchor.val <;>
      simp only [rotateIndex, a, b, ite_true, ite_false] at earlier ⊢ <;> omega

private theorem aligned_cycle {n : ℕ} (long : 4 ≤ n) (G : SimpleGraph (Fin n))
    (steps : HasUnitSteps G) (marked : Fin n → Prop) (spaced : SpacedOnCycle marked)
    (lastMark : marked ⟨n - 1, by omega⟩) :
    ∃ color : Fin n → Fin 4, IsPacking G color ∧ ∀ i, marked i → color i = 0 := by
  classical
  let selected : List (Fin n) :=
    (List.finRange n).filter (fun i => decide (marked i ∧ i.val + 1 ≠ n))
  let middle : List ℕ := selected.map (fun i => i.val + 1)
  have memSelected (i : Fin n) : i ∈ selected ↔ marked i ∧ i.val + 1 ≠ n := by simp [selected]
  have room (x : ℕ) (hx : x ∈ middle) : 4 ≤ x ∧ x + 4 ≤ n := by
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mi, ne⟩ := (memSelected i).mp inside
    have le : i.val < n - 1 := by have := i.isLt; omega
    obtain ⟨a, b⟩ := spaced i ⟨n - 1, by omega⟩ le mi lastMark
    change 4 ≤ n - 1 - i.val at a
    change 4 ≤ n - (n - 1 - i.val) at b
    omega
  have pairwise : middle.Pairwise (fun a b => a + 4 ≤ b) := by
    apply (List.pairwise_map).mpr
    have sorted : selected.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    rw [List.pairwise_iff_getElem] at sorted ⊢
    intro i j hi hj earlier
    have a := (memSelected selected[i]).mp (List.getElem_mem hi)
    have b := (memSelected selected[j]).mp (List.getElem_mem hj)
    have f := sorted i j hi hj earlier
    have gap := (spaced selected[i] selected[j] f a.1 b.1).1
    change (selected[i]).val + 1 + 4 ≤ (selected[j]).val + 1
    omega
  have ordered : (0 :: (middle ++ [n])).IsChain (fun a b => a + 4 ≤ b) := by
    apply List.Pairwise.isChain
    apply List.pairwise_cons.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with here | last
      · exact (room x here).1
      · simp only [List.mem_singleton] at last
        subst x
        omega
    · apply List.pairwise_append.mpr
      refine ⟨pairwise, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      exact (room x hx).2
  obtain ⟨w, length, loop, colors⟩ := color_marked_interval ordered
  simp only [Nat.sub_zero] at length
  subst n
  obtain ⟨color, pack, values⟩ := loop_packing loop G steps
  refine ⟨color, pack, ?_⟩
  intro i mark
  have listed : i.val + 1 ∈ middle ++ [w.length] := by
    by_cases last : i.val + 1 = w.length
    · exact List.mem_append_right _ (by simp [last])
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, (memSelected i).mpr ⟨mark, last⟩, rfl⟩)
  have value := colors (i.val + 1) listed
  simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getElem?_eq_getElem i.isLt, Option.some.injEq] at value
  have := values i
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

/-- A cyclic graph admits the prescribed threshold-one marks when the gaps
are at least four in both directions. -/
theorem pack_spaced_cycle {n : ℕ} (G : SimpleGraph (Fin n)) (steps : HasUnitSteps G)
    (marked : Fin n → Prop) (spaced : SpacedOnCycle marked) :
    ∃ color : Fin n → Fin 4, IsPacking G color ∧ ∀ i, marked i → color i = 0 := by
  classical
  by_cases long : 4 ≤ n
  · by_cases any : ∃ a, marked a
    · obtain ⟨a, isMark⟩ := any
      let rotate : Fin n ≃ Fin n := Equiv.ofBijective (rotateFin a)
        ⟨rotate_injective a, Finite.surjective_of_injective (rotate_injective a)⟩
      let H := G.comap rotate.symm
      let marks (i : Fin n) : Prop := marked (rotate.symm i)
      have reindex (i : Fin n) : rotateFin a (rotate.symm i) = i := rotate.apply_symm_apply i
      have unit : HasUnitSteps H := by
        intro u v edge
        obtain ⟨d, one, motion⟩ := steps (rotate.symm u) (rotate.symm v) edge
        refine ⟨d, one, ?_⟩
        let shift : ℤ := (n - 1 - a.val : ℕ)
        have fu := rotate_mod a (rotate.symm u)
        have fv := rotate_mod a (rotate.symm v)
        rw [reindex u] at fu
        rw [reindex v] at fv
        have mo := motion.add_right shift
        have other := (fu.symm.add_right d).trans (by simpa only [add_right_comm] using mo.trans fv)
        exact other
      have spacedRot : SpacedOnCycle marks := by
        intro i j orderI markedI markedJ
        have sp := rotate_spacing spaced a (rotate.symm i) (rotate.symm j) markedI markedJ
        simpa only [reindex] using sp (by simpa only [reindex] using orderI)
      have endEq : rotate a = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        change rotateIndex a a = n - 1
        simp only [rotateIndex, le_refl, ite_true]
        have := a.isLt
        omega
      have lastMarked : marks ⟨n - 1, by omega⟩ := by
        change marked (rotate.symm ⟨n - 1, by omega⟩)
        simpa only [← endEq, rotate.symm_apply_apply] using isMark
      obtain ⟨shade, pack, zero⟩ := aligned_cycle long H unit marks spacedRot lastMarked
      let f : G →g H :=
        { toFun := rotate
          map_rel' := by
            intro u v edge
            change G.Adj (rotate.symm (rotate u)) (rotate.symm (rotate v))
            simpa only [rotate.symm_apply_apply] using edge }
      refine ⟨shade ∘ f, packing_pullback f pack (fun u v diff same => (diff (rotate.injective same)).elim), ?_⟩
      intro i evidence
      exact zero (rotate i) (by simpa only [marks, rotate.symm_apply_apply] using evidence)
    · obtain ⟨w, length, loop⟩ := arbitrary_gap n long
      subst n
      obtain ⟨color, packing, _⟩ := loop_packing loop G steps
      exact ⟨color, packing, fun i mi => (any ⟨i, mi⟩).elim⟩
  · have small : n ≤ 4 := by omega
    let base (i : Fin n) : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩
    have unique {a b : Fin n} (ha : marked a) (hb : marked b) : a = b := by
      apply Fin.ext
      have ai := a.isLt
      have bi := b.isLt
      rcases lt_trichotomy a.val b.val with earlier | eq | later
      · have := (spaced a b earlier ha hb).1
        omega
      · exact eq
      · have := (spaced b a later hb ha).1
        omega
    by_cases any : ∃ a, marked a
    · obtain ⟨a, ha⟩ := any
      let first : Fin n := ⟨0, by have := a.isLt; omega⟩
      let e := Equiv.swap a first
      let color := base ∘ e
      refine ⟨color, ?_, ?_⟩
      · intro u v different same
        have eq : e u = e v := Fin.ext (congrArg (fun x : Fin 4 => x.val) same)
        exact (different (e.injective eq)).elim
      · intro i hi
        rw [unique hi ha]
        apply Fin.ext
        change (Equiv.swap a first a).val = 0
        simp [first]
    · refine ⟨base, ?_, fun i hi => (any ⟨i, hi⟩).elim⟩
      intro u v different same
      exact (different (Fin.ext (congrArg (fun x : Fin 4 => x.val) same))).elim

end ZeroSaturatedPacking
