import PackingMotifMetric
import PackingPathWord
import PackingRestoration

namespace ZeroSaturatedPacking

open SimpleGraph

def LeftRegion (m L : Motif) (i : ℕ) : Prop :=
  i < L.spine ∨ (m.spine ≤ i ∧ i < m.spine + (m.left - 1))

def RightRegion (m R : Motif) (i : ℕ) : Prop :=
  (m.spine - R.spine ≤ i ∧ i < m.spine) ∨ m.spine + (m.left - 1) ≤ i

private theorem left_region_injective {m L : Motif} (leftShape : MotifShape L)
    (leftEq : m.left = L.left) (spineLE : L.spine ≤ m.spine)
    {u v : Fin m.word.length} (inU : LeftRegion m L u.val) (inV : LeftRegion m L v.val)
    (equal : leftProjection leftShape leftEq u = leftProjection leftShape leftEq v) : u = v := by
  have values := congrArg Fin.val equal
  apply Fin.ext
  rcases inU with lowU | ⟨fromU, lastU⟩ <;> rcases inV with lowV | ⟨fromV, lastV⟩
  · simpa only [leftProjection_spine leftShape leftEq spineLE u lowU,
      leftProjection_spine leftShape leftEq spineLE v lowV] using values
  · rw [leftProjection_spine leftShape leftEq spineLE u lowU,
      leftProjection_tail leftShape leftEq v fromV lastV] at values
    omega
  · rw [leftProjection_tail leftShape leftEq u fromU lastU,
      leftProjection_spine leftShape leftEq spineLE v lowV] at values
    omega
  · rw [leftProjection_tail leftShape leftEq u fromU lastU,
      leftProjection_tail leftShape leftEq v fromV lastV] at values
    omega

private theorem right_region_injective {m R : Motif} (shape : MotifShape m)
    (rightShape : MotifShape R) (rightEq : m.right = R.right) (spineLE : R.spine ≤ m.spine)
    {u v : Fin m.word.length} (inU : RightRegion m R u.val) (inV : RightRegion m R v.val)
    (equal : rightProjection shape rightShape rightEq spineLE u =
      rightProjection shape rightShape rightEq spineLE v) : u = v := by
  have values := congrArg Fin.val equal
  apply Fin.ext
  rcases inU with ⟨lowU, highU⟩ | tailU <;> rcases inV with ⟨lowV, highV⟩ | tailV
  · rw [rightProjection_spine shape rightShape rightEq spineLE u highU,
      rightProjection_spine shape rightShape rightEq spineLE v highV] at values
    omega
  · rw [rightProjection_spine shape rightShape rightEq spineLE u highU,
      rightProjection_tail shape rightShape rightEq spineLE v tailV] at values
    omega
  · rw [rightProjection_tail shape rightShape rightEq spineLE u tailU,
      rightProjection_spine shape rightShape rightEq spineLE v highV] at values
    omega
  · rw [rightProjection_tail shape rightShape rightEq spineLE u tailU,
      rightProjection_tail shape rightShape rightEq spineLE v tailV] at values
    omega

private theorem nearby_left_region {m L : Motif} (shape : MotifShape m)
    (enough : 4 ≤ L.spine) (spineLE : L.spine ≤ m.spine)
    {u v : Fin m.word.length} (lo : m.spine ≤ u.val) (hi : u.val < m.spine + (m.left - 1))
    (near : (motifGraph m).edist u v ≤ 4) :
    LeftRegion m L v.val := by
  have radius : (motifCoordinate m v.val - motifCoordinate m u.val).natAbs ≤ 4 :=
    ENat.natCast_le_natCast.mp ((motif_coordinate_edist shape u v).trans near)
  have x := motifCoordinate_left_negative lo hi
  by_cases vSpine : v.val < m.spine
  · left
    rw [motifCoordinate_spine vSpine] at radius
    omega
  · right
    refine ⟨by omega, ?_⟩
    by_contra! far
    have y := motifCoordinate_right_large far
    omega

private theorem nearby_right_region {m R : Motif} (shape : MotifShape m)
    (enough : 4 ≤ R.spine) (spineLE : R.spine ≤ m.spine)
    {u v : Fin m.word.length} (tail : m.spine + (m.left - 1) ≤ u.val)
    (near : (motifGraph m).edist u v ≤ 4) :
    RightRegion m R v.val := by
  have radius : (motifCoordinate m v.val - motifCoordinate m u.val).natAbs ≤ 4 :=
    ENat.natCast_le_natCast.mp ((motif_coordinate_edist shape u v).trans near)
  have x := motifCoordinate_right_large tail
  by_cases vSpine : v.val < m.spine
  · left
    rw [motifCoordinate_spine vSpine] at radius
    exact ⟨by omega, vSpine⟩
  · right
    by_contra! high
    have y := motifCoordinate_left_negative (show m.spine ≤ v.val by omega) high
    omega

private theorem spine_in_word {m : Motif} (shape : MotifShape m)
    (spineSafe : SafeWord (m.word.take m.spine))
    {u v : Fin m.word.length} (uSpine : u.val < m.spine) (vSpine : v.val < m.spine)
    (distinct : u ≠ v) (same : m.word[u.val] = m.word[v.val]) :
    (m.word[u.val] : ℕ∞) < (motifGraph m).edist u v := by
  have n := shape.length
  have length : (m.word.take m.spine).length = m.spine := List.length_take_of_le (by omega)
  let a : Fin (m.word.take m.spine).length := ⟨u.val, by omega⟩
  let b : Fin (m.word.take m.spine).length := ⟨v.val, by omega⟩
  have rad := motif_coordinate_edist shape u v
  rw [motifCoordinate_spine uSpine, motifCoordinate_spine vSpine] at rad
  by_contra! near
  have gap := ENat.natCast_le_natCast.mp (rad.trans near)
  have ne : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  by_cases ab : a < b
  · have le : b.val - a.val ≤ (m.word.take m.spine)[a.val] := by
      rw [List.getElem_take]
      change v.val - u.val ≤ m.word[u.val]
      omega
    exact spineSafe a b ab le (by simpa only [List.getElem_take] using same)
  · have ba : b < a := by
      change v.val < u.val
      change ¬ u.val < v.val at ab
      omega
    have le : a.val - b.val ≤ (m.word.take m.spine)[b.val] := by
      rw [List.getElem_take]
      change u.val - v.val ≤ m.word[v.val]
      omega
    exact spineSafe b a ba le (by simpa only [List.getElem_take] using same.symm)

/-- Given matching colors on checked terminal motifs and a safe spine word,
the decorated path satisfies the packing inequality for every repeated color. -/
theorem decorated_word_safe {m L R : Motif} (shape : MotifShape m)
    (leftShape : MotifShape L) (rightShape : MotifShape R)
    (leftEq : m.left = L.left) (rightEq : m.right = R.right) (plainLeft : R.left = 0)
    (leftLong : 4 ≤ L.spine) (rightLong : 4 ≤ R.spine)
    (leftFits : L.spine ≤ m.spine) (rightFits : R.spine ≤ m.spine)
    (safeL : SafeMotif L = true) (safeR : SafeMotif R = true)
    (spineSafe : SafeWord (m.word.take m.spine))
    (colorBound : ∀ i : Fin m.word.length, m.word[i.val] ≤ 4)
    (colorL : ∀ i : Fin m.word.length, LeftRegion m L i.val →
      m.word[i.val] = L.word[(leftProjection leftShape leftEq i).val])
    (colorR : ∀ i : Fin m.word.length, RightRegion m R i.val →
      m.word[i.val] = R.word[(rightProjection shape rightShape rightEq rightFits i).val]) :
    ∀ u v : Fin m.word.length, u ≠ v → m.word[u.val] = m.word[v.val] →
      (m.word[u.val] : ℕ∞) < (motifGraph m).edist u v := by
  have check (u v : Fin m.word.length) (distinct : u ≠ v) (same : m.word[u.val] = m.word[v.val])
      (off : m.spine ≤ u.val) : (m.word[u.val] : ℕ∞) < (motifGraph m).edist u v := by
    by_contra! nearColor
    have near : (motifGraph m).edist u v ≤ 4 :=
      nearColor.trans (ENat.natCast_le_natCast.mpr (colorBound u))
    by_cases onLeft : u.val < m.spine + (m.left - 1)
    · have leftU : LeftRegion m L u.val := Or.inr ⟨off, onLeft⟩
      have leftV := nearby_left_region shape leftLong leftFits off onLeft near
      have notEq := fun eq => distinct (left_region_injective leftShape leftEq leftFits leftU leftV eq)
      have result := safe_motif_edist L safeL _ _ notEq
        ((colorL u leftU).symm.trans (same.trans (colorL v leftV)))
      rw [← colorL u leftU] at result
      exact (not_lt_of_ge nearColor)
        (result.trans_le (left_projection_edist shape leftShape leftEq leftFits u v))
    · have tail : m.spine + (m.left - 1) ≤ u.val := by omega
      have rightU : RightRegion m R u.val := Or.inr tail
      have rightV := nearby_right_region shape rightLong rightFits tail near
      have notEq := fun eq => distinct (right_region_injective shape rightShape rightEq rightFits rightU rightV eq)
      have result := safe_motif_edist R safeR _ _ notEq
        ((colorR u rightU).symm.trans (same.trans (colorR v rightV)))
      rw [← colorR u rightU] at result
      exact (not_lt_of_ge nearColor)
        (result.trans_le (right_projection_edist shape rightShape rightEq plainLeft rightFits u v))
  intro u v distinct same
  by_cases uSpine : u.val < m.spine
  · by_cases vSpine : v.val < m.spine
    · exact spine_in_word shape spineSafe uSpine vSpine distinct same
    · have value := check v u distinct.symm same.symm (by omega)
      simpa only [← same, SimpleGraph.edist_comm] using value
  · exact check u v distinct same (by omega)

end ZeroSaturatedPacking
