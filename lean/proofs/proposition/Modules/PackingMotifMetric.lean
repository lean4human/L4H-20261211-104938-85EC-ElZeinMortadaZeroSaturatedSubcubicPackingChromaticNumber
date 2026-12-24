import PackingTemplates
import PackingMetric

namespace ZeroSaturatedPacking

open SimpleGraph

def LegalAttachment (n : ℕ) : Prop := n = 0 ∨ n = 3 ∨ n = 4

structure MotifShape (m : Motif) : Prop where
  positive : 0 < m.spine
  length : m.word.length = m.spine + (m.left - 1) + (m.right - 1)
  left : LegalAttachment m.left
  right : LegalAttachment m.right

private theorem cycleZero (root start : ℕ) : cycleEdges root start 0 = [] := rfl
private theorem cycleThree (root start : ℕ) :
    cycleEdges root start 3 = [(root, start), (start, start + 1), (start + 1, root)] := rfl
private theorem cycleFour (root start : ℕ) :
    cycleEdges root start 4 =
      [(root, start), (start, start + 1), (start + 1, start + 2), (start + 2, root)] := rfl

theorem motif_edge_list_iff (m : Motif) (u v : Fin m.word.length) :
    (motifGraph m).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ edges m ∨ (v.val, u.val) ∈ edges m) := by
  simp only [motifGraph, adjacent, Bool.or_eq_true, List.contains_iff_mem]

theorem motif_edge_pieces (m : Motif) (u v : ℕ) :
    (u, v) ∈ edges m ↔
      (u + 1 = v ∧ u + 1 < m.spine) ∨
      (u, v) ∈ cycleEdges 0 m.spine m.left ∨
      (u, v) ∈ cycleEdges (m.spine - 1) (m.spine + (m.left - 1)) m.right := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ((⟨i, hi, rfl, rfl⟩ | hL) | hR)
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr hR)
  · rintro (⟨rfl, hi⟩ | hL | hR)
    · exact Or.inl (Or.inl ⟨u, by omega, rfl, rfl⟩)
    · exact Or.inl (Or.inr hL)
    · exact Or.inr hR

private def clipLeft (m t : Motif) (i : ℕ) : ℕ :=
  if i < m.spine then min i (t.spine - 1)
  else if i < m.spine + (m.left - 1) then t.spine + (i - m.spine)
  else t.spine - 1

private theorem clipLeft_spine {m t : Motif} {i : ℕ} (inside : i < m.spine) :
    clipLeft m t i = min i (t.spine - 1) := by simp [clipLeft, inside]

private theorem clipLeft_tail {m t : Motif} {j : ℕ} (inside : j < m.left - 1) :
    clipLeft m t (m.spine + j) = t.spine + j := by
  have notSpine : ¬ m.spine + j < m.spine := by omega
  simp [clipLeft, notSpine, inside]

private theorem clipLeft_far {m t : Motif} {i : ℕ} (far : m.spine + (m.left - 1) ≤ i) :
    clipLeft m t i = t.spine - 1 := by
  have a : ¬ i < m.spine := by omega
  have b : ¬ i < m.spine + (m.left - 1) := by omega
  simp [clipLeft, a, b]

private theorem clipLeft_bound {m t : Motif} (mt : MotifShape t)
    (sameLeft : m.left = t.left) (i : ℕ) : clipLeft m t i < t.word.length := by
  have n := mt.length
  have positive := mt.positive
  unfold clipLeft
  split
  · have := Nat.min_le_right i (t.spine - 1)
    omega
  · split <;> omega

private theorem clipLeft_cycle {m t : Motif} (positive : 0 < m.spine)
    (sameLeft : m.left = t.left) (legal : LegalAttachment m.left) :
    (cycleEdges 0 m.spine m.left).map (fun q => (clipLeft m t q.1, clipLeft m t q.2)) =
      cycleEdges 0 t.spine t.left := by
  have atRoot : clipLeft m t 0 = 0 := by
    rw [clipLeft_spine positive]
    simp
  rw [← sameLeft]
  rcases legal with zero | three | four
  · simp [zero, cycleZero]
  · rw [three, cycleThree, cycleThree]
    have a : clipLeft m t m.spine = t.spine := by
      simpa only [Nat.add_zero] using clipLeft_tail (m := m) (t := t) (j := 0) (by omega)
    have b : clipLeft m t (m.spine + 1) = t.spine + 1 := clipLeft_tail (by omega)
    simp [atRoot, a, b]
  · rw [four, cycleFour, cycleFour]
    have a : clipLeft m t m.spine = t.spine := by
      simpa only [Nat.add_zero] using clipLeft_tail (m := m) (t := t) (j := 0) (by omega)
    have b : clipLeft m t (m.spine + 1) = t.spine + 1 := clipLeft_tail (by omega)
    have c : clipLeft m t (m.spine + 2) = t.spine + 2 := clipLeft_tail (by omega)
    simp [atRoot, a, b, c]

private theorem clipLeft_right_cycle {m t : Motif} (positive : 0 < m.spine)
    (n : t.spine ≤ m.spine) (legal : LegalAttachment m.right) {u v : ℕ}
    (edge : (u, v) ∈ cycleEdges (m.spine - 1) (m.spine + (m.left - 1)) m.right) :
    clipLeft m t u = clipLeft m t v := by
  have root : clipLeft m t (m.spine - 1) = t.spine - 1 := by
    rw [clipLeft_spine (by omega), Nat.min_eq_right (by omega)]
  have tail (j : ℕ) : clipLeft m t (m.spine + (m.left - 1) + j) = t.spine - 1 :=
    clipLeft_far (by omega)
  rcases legal with zero | three | four
  · simp [zero, cycleZero] at edge
  · rw [three, cycleThree] at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
    have left := tail 0
    simp only [Nat.add_zero] at left
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [root, left]
    · rw [left, tail 1]
    · rw [tail 1, root]
  · rw [four, cycleFour] at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
    have left := tail 0
    simp only [Nat.add_zero] at left
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [root, left]
    · rw [left, tail 1]
    · rw [tail 1, tail 2]
    · rw [tail 2, root]

/-- Keep a left terminal motif and collapse the rest of the spine and the
opposite terminal motif to its final spine vertex. -/
def leftProjection {m t : Motif} (target : MotifShape t)
    (sameLeft : m.left = t.left) (i : Fin m.word.length) : Fin t.word.length :=
  ⟨clipLeft m t i.val, clipLeft_bound target sameLeft i.val⟩

private theorem left_projection_edges {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameLeft : m.left = t.left) (spineLE : t.spine ≤ m.spine)
    (u v : Fin m.word.length) (edge : (u.val, v.val) ∈ edges m) :
    leftProjection target sameLeft u = leftProjection target sameLeft v ∨
      (motifGraph t).Adj (leftProjection target sameLeft u) (leftProjection target sameLeft v) := by
  let f : Fin m.word.length → Fin t.word.length := leftProjection target sameLeft
  have liftEdge (different : f u ≠ f v) (edge : ((f u).val, (f v).val) ∈ edges t) :
      (motifGraph t).Adj (f u) (f v) := (motif_edge_list_iff _ _ _).mpr ⟨different, Or.inl edge⟩
  change f u = f v ∨ (motifGraph t).Adj (f u) (f v)
  rcases (motif_edge_pieces _ _ _).mp edge with ⟨successive, inside⟩ | left | right
  · have uInside : u.val < m.spine := by omega
    have vInside : v.val < m.spine := by omega
    have fu : (f u).val = min u.val (t.spine - 1) := clipLeft_spine uInside
    have fv : (f v).val = min v.val (t.spine - 1) := clipLeft_spine vInside
    by_cases stays : v.val < t.spine
    · have hu : (f u).val = u.val := fu.trans (Nat.min_eq_left (by omega))
      have hv : (f v).val = v.val := fv.trans (Nat.min_eq_left (by omega))
      right
      apply liftEdge
      · intro same
        have := congrArg Fin.val same
        omega
      · exact (motif_edge_pieces _ _ _).mpr (Or.inl (by omega))
    · left
      apply Fin.ext
      rw [fu, fv, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  · by_cases collapsed : f u = f v
    · exact Or.inl collapsed
    · right
      apply liftEdge collapsed
      apply (motif_edge_pieces _ _ _).mpr
      right; left
      rw [← clipLeft_cycle source.positive sameLeft source.left]
      exact List.mem_map.mpr ⟨_, left, rfl⟩
  · exact Or.inl (Fin.ext (clipLeft_right_cycle source.positive spineLE source.right right))

theorem left_projection_edist {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameLeft : m.left = t.left) (spineLE : t.spine ≤ m.spine) (u v : Fin m.word.length) :
    (motifGraph t).edist (leftProjection target sameLeft u) (leftProjection target sameLeft v) ≤
      (motifGraph m).edist u v := by
  apply edist_of_edge_collapse
  intro a b edge
  rcases ((motif_edge_list_iff _ _ _).mp edge).2 with forward | backward
  · exact left_projection_edges source target sameLeft spineLE a b forward
  · exact (left_projection_edges source target sameLeft spineLE b a backward).elim
      (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

private def clipRight (m t : Motif) (i : ℕ) : ℕ :=
  if i < m.spine then i - (m.spine - t.spine)
  else if i < m.spine + (m.left - 1) then 0
  else t.spine + (i - (m.spine + (m.left - 1)))

private theorem clipRight_spine {m t : Motif} {i : ℕ} (inside : i < m.spine) :
    clipRight m t i = i - (m.spine - t.spine) := by simp [clipRight, inside]

private theorem clipRight_tail {m t : Motif} (j : ℕ) :
    clipRight m t (m.spine + (m.left - 1) + j) = t.spine + j := by
  simp only [clipRight]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

private theorem clipRight_near {m t : Motif} {j : ℕ} (inside : j < m.left - 1) :
    clipRight m t (m.spine + j) = 0 := by
  rw [clipRight, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem clipRight_bound {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (spineLE : t.spine ≤ m.spine) (i : Fin m.word.length) :
    clipRight m t i.val < t.word.length := by
  have sourceLen := source.length
  have targetLen := target.length
  have positive := target.positive
  have bound := i.isLt
  unfold clipRight
  split
  · omega
  · split <;> omega

private theorem clipRight_cycle {m t : Motif} (positive : 0 < t.spine)
    (spineLE : t.spine ≤ m.spine) (sameRight : m.right = t.right) (plainLeft : t.left = 0)
    (legal : LegalAttachment m.right) :
    (cycleEdges (m.spine - 1) (m.spine + (m.left - 1)) m.right).map
      (fun q => (clipRight m t q.1, clipRight m t q.2)) =
      cycleEdges (t.spine - 1) (t.spine + (t.left - 1)) t.right := by
  have root : clipRight m t (m.spine - 1) = t.spine - 1 := by
    rw [clipRight_spine (by omega)]
    omega
  have first : clipRight m t (m.spine + (m.left - 1)) = t.spine := by
    simpa only [Nat.add_zero] using clipRight_tail (m := m) (t := t) 0
  rw [← sameRight, plainLeft]
  simp only [Nat.zero_sub, Nat.add_zero]
  rcases legal with zero | three | four
  · simp [zero, cycleZero]
  · rw [three, cycleThree, cycleThree]
    simp [root, first, clipRight_tail]
  · rw [four, cycleFour, cycleFour]
    simp [root, first, clipRight_tail]

private theorem clipRight_left_cycle {m t : Motif} (positive : 0 < m.spine)
    (legal : LegalAttachment m.left) {u v : ℕ} (edge : (u, v) ∈ cycleEdges 0 m.spine m.left) :
    clipRight m t u = clipRight m t v := by
  have root : clipRight m t 0 = 0 := by rw [clipRight_spine positive]; omega
  rcases legal with zero | three | four
  · simp [zero, cycleZero] at edge
  · have a : clipRight m t m.spine = 0 := by
      simpa only [Nat.add_zero] using clipRight_near (m := m) (t := t) (j := 0) (by omega)
    have b : clipRight m t (m.spine + 1) = 0 := clipRight_near (by omega)
    rw [three, cycleThree] at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [root, a, b]
  · have a : clipRight m t m.spine = 0 := by
      simpa only [Nat.add_zero] using clipRight_near (m := m) (t := t) (j := 0) (by omega)
    have b : clipRight m t (m.spine + 1) = 0 := clipRight_near (by omega)
    have c : clipRight m t (m.spine + 2) = 0 := clipRight_near (by omega)
    rw [four, cycleFour] at edge
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [root, a, b, c]

/-- Keep a right terminal motif and collapse the preceding spine and the
opposite terminal motif to its first spine vertex. -/
def rightProjection {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (spineLE : t.spine ≤ m.spine)
    (i : Fin m.word.length) : Fin t.word.length :=
  ⟨clipRight m t i.val, clipRight_bound source target sameRight spineLE i⟩

private theorem right_projection_edges {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (plainLeft : t.left = 0) (spineLE : t.spine ≤ m.spine)
    (u v : Fin m.word.length) (edge : (u.val, v.val) ∈ edges m) :
    rightProjection source target sameRight spineLE u = rightProjection source target sameRight spineLE v ∨
      (motifGraph t).Adj (rightProjection source target sameRight spineLE u)
        (rightProjection source target sameRight spineLE v) := by
  let f : Fin m.word.length → Fin t.word.length := rightProjection source target sameRight spineLE
  have liftEdge (different : f u ≠ f v) (edge : ((f u).val, (f v).val) ∈ edges t) :
      (motifGraph t).Adj (f u) (f v) := (motif_edge_list_iff _ _ _).mpr ⟨different, Or.inl edge⟩
  change f u = f v ∨ (motifGraph t).Adj (f u) (f v)
  rcases (motif_edge_pieces _ _ _).mp edge with ⟨successive, inside⟩ | left | right
  · have uInside : u.val < m.spine := by omega
    have vInside : v.val < m.spine := by omega
    have fu : (f u).val = u.val - (m.spine - t.spine) := clipRight_spine uInside
    have fv : (f v).val = v.val - (m.spine - t.spine) := clipRight_spine vInside
    by_cases stays : m.spine - t.spine ≤ u.val
    · right
      apply liftEdge
      · intro same
        have := congrArg Fin.val same
        omega
      · exact (motif_edge_pieces _ _ _).mpr (Or.inl (by omega))
    · left
      exact Fin.ext (by omega)
  · exact Or.inl (Fin.ext (clipRight_left_cycle source.positive source.left left))
  · by_cases collapsed : f u = f v
    · exact Or.inl collapsed
    · right
      apply liftEdge collapsed
      apply (motif_edge_pieces _ _ _).mpr
      right; right
      rw [← clipRight_cycle target.positive spineLE sameRight plainLeft source.right]
      exact List.mem_map.mpr ⟨_, right, rfl⟩

theorem right_projection_edist {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (plainLeft : t.left = 0) (spineLE : t.spine ≤ m.spine)
    (u v : Fin m.word.length) :
    (motifGraph t).edist (rightProjection source target sameRight spineLE u)
      (rightProjection source target sameRight spineLE v) ≤ (motifGraph m).edist u v := by
  apply edist_of_edge_collapse
  intro a b edge
  rcases ((motif_edge_list_iff _ _ _).mp edge).2 with forward | backward
  · exact right_projection_edges source target sameRight plainLeft spineLE a b forward
  · exact (right_projection_edges source target sameRight plainLeft spineLE b a backward).elim
      (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem leftProjection_spine {m t : Motif} (target : MotifShape t) (sameLeft : m.left = t.left)
    (spineLE : t.spine ≤ m.spine) (i : Fin m.word.length) (inside : i.val < t.spine) :
    (leftProjection target sameLeft i).val = i.val := by
  change clipLeft m t i.val = i.val
  rw [clipLeft_spine (by omega), Nat.min_eq_left (by omega)]

theorem leftProjection_tail {m t : Motif} (target : MotifShape t) (sameLeft : m.left = t.left)
    (i : Fin m.word.length) (lo : m.spine ≤ i.val) (hi : i.val < m.spine + (m.left - 1)) :
    (leftProjection target sameLeft i).val = t.spine + (i.val - m.spine) := by
  change clipLeft m t i.val = _
  simp [clipLeft, hi, show ¬ i.val < m.spine by omega]

theorem rightProjection_spine {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (spineLE : t.spine ≤ m.spine)
    (i : Fin m.word.length) (inside : i.val < m.spine) :
    (rightProjection source target sameRight spineLE i).val = i.val - (m.spine - t.spine) :=
  clipRight_spine inside

theorem rightProjection_tail {m t : Motif} (source : MotifShape m) (target : MotifShape t)
    (sameRight : m.right = t.right) (spineLE : t.spine ≤ m.spine) (i : Fin m.word.length)
    (lo : m.spine + (m.left - 1) ≤ i.val) :
    (rightProjection source target sameRight spineLE i).val =
      t.spine + (i.val - (m.spine + (m.left - 1))) := by
  change clipRight m t i.val = _
  simp [clipRight, show ¬ i.val < m.spine by omega,
    show ¬ i.val < m.spine + (m.left - 1) by omega]

/-- The integer position of a motif vertex, placing off-spine vertices
one or two places beyond their respective roots. -/
def motifCoordinate (m : Motif) (i : ℕ) : ℤ :=
  if i < m.spine then i
  else if i < m.spine + (m.left - 1) then
    if m.left = 4 ∧ i = m.spine + 1 then -2 else -1
  else if m.right = 4 ∧ i = m.spine + (m.left - 1) + 1 then (m.spine : ℤ) + 1
  else m.spine

theorem motifCoordinate_spine {m : Motif} {i : ℕ} (inside : i < m.spine) :
    motifCoordinate m i = i := by simp [motifCoordinate, inside]

private theorem motifCoordinate_left {m : Motif} {i : ℕ} (inside : i < m.left - 1) :
    motifCoordinate m (m.spine + i) = if m.left = 4 ∧ i = 1 then -2 else -1 := by
  have nonspine : ¬ m.spine + i < m.spine := by omega
  simp [motifCoordinate, nonspine, inside]

private theorem motifCoordinate_right (m : Motif) (i : ℕ) :
    motifCoordinate m (m.spine + (m.left - 1) + i) =
      if m.right = 4 ∧ i = 1 then (m.spine : ℤ) + 1 else m.spine := by
  have nonspine : ¬ m.spine + (m.left - 1) + i < m.spine := by omega
  simp [motifCoordinate, nonspine]

theorem motifCoordinate_left_negative {m : Motif} {i : ℕ}
    (low : m.spine ≤ i) (high : i < m.spine + (m.left - 1)) :
    motifCoordinate m i ≤ -1 := by
  rw [show i = m.spine + (i - m.spine) by omega, motifCoordinate_left (by omega)]
  split <;> omega

theorem motifCoordinate_right_large {m : Motif} {i : ℕ}
    (low : m.spine + (m.left - 1) ≤ i) : (m.spine : ℤ) ≤ motifCoordinate m i := by
  rw [show i = m.spine + (m.left - 1) + (i - (m.spine + (m.left - 1))) by omega,
    motifCoordinate_right]
  split <;> omega

private theorem motifCoordinate_edge {m : Motif} (shape : MotifShape m) {u v : ℕ}
    (edge : (u, v) ∈ edges m) : (motifCoordinate m v - motifCoordinate m u).natAbs ≤ 1 := by
  rcases (motif_edge_pieces _ _ _).mp edge with ⟨successive, inside⟩ | left | right
  · rw [motifCoordinate_spine (by omega), motifCoordinate_spine (by omega)]
    omega
  · have root : motifCoordinate m 0 = 0 := motifCoordinate_spine shape.positive
    rcases shape.left with zero | three | four
    · simp [zero, cycleZero] at left
    · have a : motifCoordinate m m.spine = -1 := by
        simpa using motifCoordinate_left (m := m) (i := 0) (by omega)
      have b : motifCoordinate m (m.spine + 1) = -1 := by
        simpa [three] using motifCoordinate_left (m := m) (i := 1) (by omega)
      rw [three, cycleThree] at left
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at left
      rcases left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [root, a, b]
    · have a : motifCoordinate m m.spine = -1 := by
        simpa using motifCoordinate_left (m := m) (i := 0) (by omega)
      have b : motifCoordinate m (m.spine + 1) = -2 := by
        simpa [four] using motifCoordinate_left (m := m) (i := 1) (by omega)
      have c : motifCoordinate m (m.spine + 2) = -1 := by
        simpa using motifCoordinate_left (m := m) (i := 2) (by omega)
      rw [four, cycleFour] at left
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at left
      rcases left with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [root, a, b, c]
  · have root : motifCoordinate m (m.spine - 1) = (m.spine : ℤ) - 1 := by
      have := shape.positive
      rw [motifCoordinate_spine (by omega)]
      omega
    have a : motifCoordinate m (m.spine + (m.left - 1)) = m.spine := by
      simpa using motifCoordinate_right m 0
    rcases shape.right with zero | three | four
    · simp [zero, cycleZero] at right
    · have b : motifCoordinate m (m.spine + (m.left - 1) + 1) = m.spine := by
        simpa [three] using motifCoordinate_right m 1
      rw [three, cycleThree] at right
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at right
      rcases right with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [root, a, b]
    · have b : motifCoordinate m (m.spine + (m.left - 1) + 1) = (m.spine : ℤ) + 1 := by
        simpa [four] using motifCoordinate_right m 1
      have c : motifCoordinate m (m.spine + (m.left - 1) + 2) = m.spine := by
        simpa using motifCoordinate_right m 2
      rw [four, cycleFour] at right
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at right
      rcases right with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [root, a, b, c]

theorem motif_coordinate_edist {m : Motif} (shape : MotifShape m)
    (u v : Fin m.word.length) :
    ((motifCoordinate m v.val - motifCoordinate m u.val).natAbs : ℕ∞) ≤ (motifGraph m).edist u v := by
  apply coordinate_distance_le_edist (f := fun i : Fin m.word.length => motifCoordinate m i.val)
  intro a b edge
  rcases ((motif_edge_list_iff _ _ _).mp edge).2 with forward | backward
  · exact motifCoordinate_edge shape forward
  · rw [show motifCoordinate m b.val - motifCoordinate m a.val =
      -(motifCoordinate m a.val - motifCoordinate m b.val) by ring, Int.natAbs_neg]
    exact motifCoordinate_edge shape backward

private def paddedIndex (m t : Motif) (leftPad i : ℕ) : ℕ :=
  if i < m.spine then i + leftPad else t.spine + (i - m.spine)

private theorem padded_spine {m t : Motif} {leftPad i : ℕ} (inside : i < m.spine) :
    paddedIndex m t leftPad i = i + leftPad := by simp [paddedIndex, inside]

private theorem padded_tails (m t : Motif) (leftPad offset : ℕ) :
    paddedIndex m t leftPad (m.spine + offset) = t.spine + offset := by simp [paddedIndex]

/-- Insert plain vertices at either unattached endpoint of a motif. -/
theorem padded_motif_embedding {m t : Motif} (old : MotifShape m) (new : MotifShape t)
    (sameLeft : m.left = t.left) (sameRight : m.right = t.right)
    (leftPad rightPad : ℕ) (larger : t.spine = m.spine + leftPad + rightPad)
    (leftClear : m.left ≠ 0 → leftPad = 0) (rightClear : m.right ≠ 0 → rightPad = 0) :
    ∃ f : motifGraph m →g motifGraph t, Function.Injective f ∧
      ∀ i : Fin m.word.length, i.val < m.spine → (f i).val = i.val + leftPad := by
  have oldLen := old.length
  have newLen := new.length
  have pos := old.positive
  have bounds (i : Fin m.word.length) : paddedIndex m t leftPad i.val < t.word.length := by
    have := i.isLt
    unfold paddedIndex
    split <;> omega
  let f (i : Fin m.word.length) : Fin t.word.length := ⟨paddedIndex m t leftPad i.val, bounds i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : paddedIndex m t leftPad i.val = paddedIndex m t leftPad j.val := congrArg Fin.val eq
    apply Fin.ext
    unfold paddedIndex at same
    split at same <;> split at same <;> omega
  have leftCycle :
      (cycleEdges 0 m.spine m.left).map
        (fun q => (paddedIndex m t leftPad q.1, paddedIndex m t leftPad q.2)) =
          cycleEdges 0 t.spine t.left := by
    have atRoot : paddedIndex m t leftPad 0 = leftPad := by rw [padded_spine pos]; simp
    rw [← sameLeft]
    rcases old.left with zero | three | four
    · simp [zero, cycleZero]
    · have noPad := leftClear (by omega)
      rw [three, cycleThree, cycleThree]
      have first : paddedIndex m t leftPad m.spine = t.spine := by
        simpa only [Nat.add_zero] using padded_tails m t leftPad 0
      simpa [atRoot, first, padded_tails] using noPad
    · have noPad := leftClear (by omega)
      rw [four, cycleFour, cycleFour]
      have first : paddedIndex m t leftPad m.spine = t.spine := by
        simpa only [Nat.add_zero] using padded_tails m t leftPad 0
      simpa [atRoot, first, padded_tails] using noPad
  have rightCycle :
      (cycleEdges (m.spine - 1) (m.spine + (m.left - 1)) m.right).map
        (fun q => (paddedIndex m t leftPad q.1, paddedIndex m t leftPad q.2)) =
          cycleEdges (t.spine - 1) (t.spine + (t.left - 1)) t.right := by
    have root : paddedIndex m t leftPad (m.spine - 1) = m.spine - 1 + leftPad :=
      padded_spine (by omega)
    rw [← sameRight, ← sameLeft]
    rcases old.right with zero | three | four
    · simp [zero, cycleZero]
    · have noPad := rightClear (by omega)
      have root' : paddedIndex m t leftPad (m.spine - 1) = t.spine - 1 := by rw [root]; omega
      rw [three, cycleThree, cycleThree]
      simp [root', padded_tails, sameLeft, Nat.add_assoc]
    · have noPad := rightClear (by omega)
      have root' : paddedIndex m t leftPad (m.spine - 1) = t.spine - 1 := by rw [root]; omega
      rw [four, cycleFour, cycleFour]
      simp [root', padded_tails, sameLeft, Nat.add_assoc]
  have oriented (u v : Fin m.word.length) (edge : (u.val, v.val) ∈ edges m) :
      ((f u).val, (f v).val) ∈ edges t := by
    apply (motif_edge_pieces _ _ _).mpr
    rcases (motif_edge_pieces _ _ _).mp edge with ⟨step, inside⟩ | left | right
    · have ui : u.val < m.spine := by omega
      have vi : v.val < m.spine := by omega
      left
      change paddedIndex m t leftPad u.val + 1 = paddedIndex m t leftPad v.val ∧
        paddedIndex m t leftPad u.val + 1 < t.spine
      rw [padded_spine ui, padded_spine vi]
      omega
    · right; left
      rw [← leftCycle]
      exact List.mem_map.mpr ⟨_, left, rfl⟩
    · right; right
      rw [← rightCycle]
      exact List.mem_map.mpr ⟨_, right, rfl⟩
  let hom : motifGraph m →g motifGraph t :=
    { toFun := f
      map_rel' := by
        intro u v edge
        obtain ⟨different, cases⟩ := (motif_edge_list_iff _ _ _).mp edge
        exact (motif_edge_list_iff _ _ _).mpr ⟨fun eq => different (inj eq),
          cases.elim (fun h => Or.inl (oriented u v h)) (fun h => Or.inr (oriented v u h))⟩ }
  exact ⟨hom, inj, fun i hi => padded_spine hi⟩

end ZeroSaturatedPacking
