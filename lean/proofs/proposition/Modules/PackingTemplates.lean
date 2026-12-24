import Mathlib

namespace ZeroSaturatedPacking

def SafeWord (word : List ℕ) : Prop :=
  ∀ i j : Fin word.length, i < j → j.val - i.val ≤ word[i.val] → word[i.val] ≠ word[j.val]

instance (word : List ℕ) : Decidable (SafeWord word) := by
  unfold SafeWord
  infer_instance

def state : List ℕ := [2, 1, 3, 1]

private theorem safe_extend {A B : List ℕ} (before : SafeWord A)
    (validColors : ∀ i : Fin A.length, A[i.val] ≤ 4)
    (window : SafeWord (A.drop (A.length - 4) ++ B)) : SafeWord (A ++ B) := by
  intro i j ordered gap same
  have ij : i.val < j.val := ordered
  by_cases within : j.val < A.length
  · have earlier : i.val < A.length := ij.trans within
    simp only [List.getElem_append_left earlier, List.getElem_append_left within] at gap same
    exact before ⟨i.val, earlier⟩ ⟨j.val, within⟩ ordered gap same
  let cut := A.length - 4
  have noEarlier : cut ≤ i.val := by
    by_contra! earlier
    have iA : i.val < A.length := by dsimp [cut] at earlier; omega
    have safeColor : A[i.val] ≤ 4 := validColors ⟨i.val, iA⟩
    rw [List.getElem_append_left iA] at gap
    dsimp only [cut] at earlier
    omega
  have jBound : j.val < (A ++ B).length := j.isLt
  have iBound : i.val < (A ++ B).length := i.isLt
  have localLength : (A.drop cut ++ B).length = (A ++ B).length - cut := by
    simp only [List.length_append, List.length_drop]
    dsimp [cut]
    omega
  let i' : Fin (A.drop cut ++ B).length := ⟨i.val - cut, by rw [localLength]; omega⟩
  let j' : Fin (A.drop cut ++ B).length := ⟨j.val - cut, by rw [localLength]; omega⟩
  have getLocal (m : ℕ) (hm : m < (A ++ B).length) (hcut : cut ≤ m)
      (hlocal : m - cut < (A.drop cut ++ B).length) :
      (A.drop cut ++ B)[m - cut] = (A ++ B)[m] := by
    have cutLe : cut ≤ A.length := by dsimp [cut]; omega
    have equivalent : (A.drop cut ++ B)[m - cut]? = (A ++ B)[m]? := by
      rw [← List.drop_append_of_le_length cutLe, List.getElem?_drop]
      congr 1
      omega
    simpa only [List.getElem?_eq_getElem hlocal, List.getElem?_eq_getElem hm, Option.some.injEq] using equivalent
  have alignI := getLocal i.val iBound noEarlier i'.isLt
  have alignJ := getLocal j.val jBound (by omega) j'.isLt
  have sameLocal : (A.drop cut ++ B)[i'.val] = (A.drop cut ++ B)[j'.val] := by
    change (A.drop cut ++ B)[i.val - cut] = (A.drop cut ++ B)[j.val - cut]
    rw [alignI, alignJ]
    exact same
  have close : j'.val - i'.val ≤ (A.drop cut ++ B)[i'.val] := by
    change j.val - cut - (i.val - cut) ≤ (A.drop cut ++ B)[i.val - cut]
    rw [alignI]
    omega
  have localOrder : i' < j' := by change i.val - cut < j.val - cut; omega
  exact window i' j' localOrder close sameLocal

private theorem append_drop_last_four {A B : List ℕ} (h : 4 ≤ B.length) :
    (A ++ B).drop ((A ++ B).length - 4) = B.drop (B.length - 4) := by
  rw [List.length_append, show A.length + B.length - 4 = A.length + (B.length - 4) by omega,
    ← List.drop_drop]
  simp

structure StateLoop (word : List ℕ) : Prop where
  enough : 4 ≤ word.length
  colors : ∀ c ∈ word, 1 ≤ c ∧ c ≤ 4
  safe : SafeWord (state ++ word)
  terminal : word.drop (word.length - 4) = state

private theorem joined_loop {A B : List ℕ} (first : StateLoop A) (second : StateLoop B) :
    StateLoop (A ++ B) := by
  have length : 4 ≤ (A ++ B).length := by simp only [List.length_append]; have := first.enough; omega
  refine ⟨length, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with here | there
    · exact first.colors c here
    · exact second.colors c there
  · rw [← List.append_assoc]
    apply safe_extend first.safe
    · intro i
      have belongs := List.getElem_mem (l := state ++ A) i.isLt
      rcases List.mem_append.mp belongs with inState | inA
      · have bounded : ∀ c ∈ state, c ≤ 4 := by simp [state]
        exact bounded _ inState
      · exact (first.colors _ inA).2
    · rw [append_drop_last_four first.enough, first.terminal]
      exact second.safe
  · rw [append_drop_last_four second.enough, second.terminal]

private theorem loop4_safe : SafeWord (state ++ [2, 1, 3, 1]) := by decide +kernel
private theorem loop5_safe : SafeWord (state ++ [4, 2, 1, 3, 1]) := by decide +kernel
private theorem loop6_safe : SafeWord (state ++ [4, 1, 2, 1, 3, 1]) := by decide +kernel
private theorem loop7_safe : SafeWord (state ++ [2, 1, 4, 2, 1, 3, 1]) := by decide +kernel

private theorem loop4 : StateLoop [2, 1, 3, 1] := ⟨by decide, by simp, loop4_safe, by decide⟩
private theorem loop5 : StateLoop [4, 2, 1, 3, 1] := ⟨by decide, by simp, loop5_safe, by decide⟩
private theorem loop6 : StateLoop [4, 1, 2, 1, 3, 1] := ⟨by decide, by simp, loop6_safe, by decide⟩
private theorem loop7 : StateLoop [2, 1, 4, 2, 1, 3, 1] := ⟨by decide, by simp, loop7_safe, by decide⟩

/-- Every gap of length at least four admits a coloring that returns to the same state. -/
theorem arbitrary_gap (d : ℕ) (long : 4 ≤ d) :
    ∃ w : List ℕ, w.length = d ∧ StateLoop w := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases short : d < 8
    · rcases show d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega with rfl | rfl | rfl | rfl
      · exact ⟨_, rfl, loop4⟩
      · exact ⟨_, rfl, loop5⟩
      · exact ⟨_, rfl, loop6⟩
      · exact ⟨_, rfl, loop7⟩
    · obtain ⟨w, length, loop⟩ := ih (d - 4) (by omega) (by omega)
      refine ⟨w ++ [2, 1, 3, 1], by simp [length]; omega, joined_loop loop loop4⟩


private theorem safe_suffix {A B : List ℕ} (all : SafeWord (A ++ B)) :
    SafeWord B := by
  intro i j ordered gap same
  have iBound : A.length + i.val < (A ++ B).length := by
    simp only [List.length_append]
    exact Nat.add_lt_add_left i.isLt _
  have jBound : A.length + j.val < (A ++ B).length := by
    simp only [List.length_append]
    exact Nat.add_lt_add_left j.isLt _
  let u : Fin (A ++ B).length := ⟨A.length + i.val, iBound⟩
  let v : Fin (A ++ B).length := ⟨A.length + j.val, jBound⟩
  have compare : u < v := Nat.add_lt_add_left ordered _
  have iGet : (A ++ B)[u.val] = B[i.val] := by
    change (A ++ B)[A.length + i.val] = B[i.val]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have jGet : (A ++ B)[v.val] = B[j.val] := by
    change (A ++ B)[A.length + j.val] = B[j.val]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have near : v.val - u.val ≤ (A ++ B)[u.val] := by
    rw [iGet]
    change A.length + j.val - (A.length + i.val) ≤ B[i.val]
    omega
  exact all u v compare near (by rw [iGet, jGet, same])

theorem StateLoop.append {A B : List ℕ} (first : StateLoop A) (second : StateLoop B) :
    StateLoop (A ++ B) := joined_loop first second

/-- A loop word also satisfies the forward packing inequality across its cyclic seam. -/
theorem StateLoop.cyclic_radius {w : List ℕ} (loop : StateLoop w)
    (i : Fin w.length) (d : ℕ) (positive : 0 < d) (close : d ≤ w[i.val]) :
    w[i.val] ≠ w[(i.val + d) % w.length]'(Nat.mod_lt _ (by have := loop.enough; omega)) := by
  have iColor := loop.colors _ (List.getElem_mem i.isLt)
  have len := loop.enough
  have safe : SafeWord (w ++ w) := by
    apply safe_extend (safe_suffix loop.safe)
    · intro p
      exact (loop.colors _ (List.getElem_mem p.isLt)).2
    · rw [loop.terminal]
      exact loop.safe
  have iBound : i.val < (w ++ w).length := by simp only [List.length_append]; omega
  have jBound : i.val + d < (w ++ w).length := by simp only [List.length_append]; omega
  let u : Fin (w ++ w).length := ⟨i.val, iBound⟩
  let v : Fin (w ++ w).length := ⟨i.val + d, jBound⟩
  have iGet : (w ++ w)[u.val] = w[i.val] := List.getElem_append_left i.isLt
  have radius : v.val - u.val ≤ (w ++ w)[u.val] := by
    rw [iGet]
    simpa [u, v] using close
  have ordered : u < v := Nat.lt_add_of_pos_right positive
  have sameIndex (a b : ℕ) (ha : a < w.length) (hb : b < w.length) (eq : a = b) :
      w[a] = w[b] := by subst b; rfl
  have vGet : (w ++ w)[v.val] = w[(i.val + d) % w.length]'(Nat.mod_lt _ (by omega)) := by
    change (w ++ w)[i.val + d] = _
    by_cases short : i.val + d < w.length
    · rw [List.getElem_append_left short]
      exact sameIndex _ _ _ _ (Nat.mod_eq_of_lt short).symm
    · have le : w.length ≤ i.val + d := by omega
      rw [List.getElem_append_right le]
      have remainder : (i.val + d) % w.length = i.val + d - w.length := by
        rw [Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt (by omega)]
      exact sameIndex _ _ _ _ remainder.symm
  rw [← iGet, ← vGet]
  exact safe u v ordered radius


/-- Distances of successive marked positions from the starting mark. -/
def markOffsets : List ℕ → List ℕ
  | [] => []
  | d :: ds => d :: (markOffsets ds).map (d + ·)

private theorem StateLoop.last_color {w : List ℕ} (loop : StateLoop w) :
    w[w.length - 1]? = some 1 := by
  have length := loop.enough
  have last := congrArg (fun l : List ℕ => l[3]?) loop.terminal
  simp only [List.getElem?_drop] at last
  rw [show w.length - 4 + 3 = w.length - 1 by omega] at last
  simpa [state] using last

/-- Concatenating gaps puts threshold one at every marked position. -/
theorem color_marked_gaps (gaps : List ℕ) (nonempty : gaps ≠ [])
    (long : ∀ d ∈ gaps, 4 ≤ d) :
    ∃ w : List ℕ, w.length = gaps.sum ∧ StateLoop w ∧
      ∀ d ∈ markOffsets gaps, w[d - 1]? = some 1 := by
  induction gaps with
  | nil => exact (nonempty rfl).elim
  | cons d ds ih =>
    obtain ⟨w, length, loop⟩ := arbitrary_gap d (long d (by simp))
    by_cases empty : ds = []
    · subst ds
      refine ⟨w, by simpa using length, loop, ?_⟩
      intro i hi
      simp [markOffsets] at hi
      subst i
      simpa [length] using loop.last_color
    · obtain ⟨v, tailLength, tailLoop, tailMarks⟩ := ih empty (by
        intro t ht
        exact long t (List.mem_cons_of_mem _ ht))
      refine ⟨w ++ v, by simp [length, tailLength], loop.append tailLoop, ?_⟩
      intro i hi
      simp only [markOffsets, List.mem_cons, List.mem_map] at hi
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · rw [List.getElem?_append_left (by have := loop.enough; omega)]
        simpa [length] using loop.last_color
      · have first : 0 < j := by
          have checked := tailMarks j hj
          clear checked
          induction ds with
          | nil => simp [markOffsets] at hj
          | cons e es =>
            have eLong := long e (by simp)
            simp only [markOffsets, List.mem_cons, List.mem_map] at hj
            rcases hj with rfl | ⟨k, _, rfl⟩ <;> omega
        rw [List.getElem?_append_right (by omega)]
        have index : d + j - 1 - w.length = j - 1 := by omega
        rw [index]
        exact tailMarks j hj

structure Motif where
  spine : ℕ
  left : ℕ
  right : ℕ
  word : List ℕ
  deriving DecidableEq

def cycleEdges (root start count : ℕ) : List (ℕ × ℕ) :=
  if count = 0 then [] else
    let vertices := root :: (List.range (count - 1)).map (start + ·)
    vertices.zip (vertices.drop 1 ++ [root])

def edges (m : Motif) : List (ℕ × ℕ) :=
  ((List.range (m.spine - 1)).map (fun i => (i, i + 1))) ++
  cycleEdges 0 m.spine m.left ++
  cycleEdges (m.spine - 1) (m.spine + (m.left - 1)) m.right

def adjacent (m : Motif) (u v : ℕ) : Bool :=
  (edges m).contains (u,v) || (edges m).contains (v,u)

def closeVertices (m : Motif) (u : ℕ) : ℕ → List ℕ
  | 0 => [u]
  | r + 1 =>
    let reached := closeVertices m u r
    (List.range m.word.length).filter (fun v => reached.any (fun x => x == v || adjacent m x v))

def SafeMotif (m : Motif) : Bool :=
  (((List.range m.word.length).all fun i =>
    let c := m.word[i]?.getD 0
    1 ≤ c && c ≤ 4 &&
    ((closeVertices m i c).all fun v => i == v || m.word[v]?.getD 0 != c))) &&
  m.word.length == m.spine + (m.left - 1) + (m.right - 1)

def leftMotifs : List Motif := [
  ⟨4, 0, 0, [2, 1, 3, 1]⟩,
  ⟨5, 0, 0, [1, 2, 1, 3, 1]⟩,
  ⟨6, 0, 0, [3, 1, 2, 1, 3, 1]⟩,
  ⟨7, 0, 0, [1, 3, 1, 2, 1, 3, 1]⟩,
  ⟨4, 3, 0, [2, 1, 3, 1, 1, 4]⟩,
  ⟨5, 3, 0, [1, 2, 1, 3, 1, 3, 4]⟩,
  ⟨6, 3, 0, [3, 1, 2, 1, 3, 1, 1, 2]⟩,
  ⟨7, 3, 0, [1, 3, 1, 2, 1, 3, 1, 2, 4]⟩,
  ⟨4, 4, 0, [2, 1, 3, 1, 1, 3, 1]⟩,
  ⟨5, 4, 0, [1, 2, 1, 3, 1, 3, 1, 4]⟩,
  ⟨6, 4, 0, [3, 1, 2, 1, 3, 1, 1, 2, 1]⟩,
  ⟨7, 4, 0, [1, 3, 1, 2, 1, 3, 1, 2, 1, 4]⟩]

def rightMotifs : List Motif := [
  ⟨7, 0, 0, [2, 1, 3, 1, 2, 1, 3]⟩,
  ⟨8, 0, 0, [2, 1, 3, 1, 2, 1, 3, 1]⟩,
  ⟨9, 0, 0, [2, 1, 3, 1, 2, 1, 3, 1, 2]⟩,
  ⟨10, 0, 0, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1]⟩,
  ⟨7, 0, 3, [2, 1, 3, 1, 2, 1, 3, 1, 2]⟩,
  ⟨8, 0, 3, [2, 1, 3, 1, 2, 1, 3, 1, 2, 4]⟩,
  ⟨9, 0, 3, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 4]⟩,
  ⟨10, 0, 3, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 4]⟩,
  ⟨7, 0, 4, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1]⟩,
  ⟨8, 0, 4, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 4]⟩,
  ⟨9, 0, 4, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1]⟩,
  ⟨10, 0, 4, [2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1, 4]⟩]

def shortMotifs : List Motif := [
  ⟨2, 0, 0, [1, 2]⟩,
  ⟨2, 0, 3, [1, 2, 1, 3]⟩,
  ⟨2, 0, 4, [1, 2, 1, 3, 1]⟩,
  ⟨2, 3, 0, [1, 2, 3, 4]⟩,
  ⟨2, 4, 0, [1, 2, 3, 1, 4]⟩,
  ⟨3, 0, 0, [1, 2, 1]⟩,
  ⟨3, 0, 3, [1, 2, 1, 3, 4]⟩,
  ⟨3, 0, 4, [1, 2, 1, 3, 1, 4]⟩,
  ⟨3, 3, 0, [1, 2, 1, 3, 4]⟩,
  ⟨3, 3, 3, [1, 4, 1, 2, 3, 2, 3]⟩,
  ⟨3, 3, 4, [1, 3, 2, 2, 4, 1, 4, 1]⟩,
  ⟨3, 4, 0, [1, 2, 1, 3, 1, 4]⟩,
  ⟨3, 4, 3, [1, 4, 1, 2, 1, 3, 2, 3]⟩,
  ⟨3, 4, 4, [1, 3, 2, 2, 1, 4, 1, 4, 1]⟩,
  ⟨4, 0, 0, [1, 2, 1, 3]⟩,
  ⟨4, 0, 3, [1, 2, 1, 3, 1, 2]⟩,
  ⟨4, 0, 4, [1, 2, 1, 3, 1, 2, 1]⟩,
  ⟨4, 3, 0, [1, 2, 1, 3, 3, 4]⟩,
  ⟨4, 3, 3, [1, 2, 1, 3, 3, 4, 1, 2]⟩,
  ⟨4, 3, 4, [1, 2, 1, 3, 3, 4, 1, 2, 1]⟩,
  ⟨4, 4, 0, [1, 2, 1, 3, 3, 1, 4]⟩,
  ⟨4, 4, 3, [1, 2, 1, 3, 3, 1, 4, 1, 2]⟩,
  ⟨4, 4, 4, [1, 2, 1, 3, 3, 1, 4, 1, 2, 1]⟩,
  ⟨5, 0, 0, [1, 2, 1, 3, 1]⟩,
  ⟨5, 0, 3, [1, 2, 1, 3, 1, 2, 4]⟩,
  ⟨5, 0, 4, [1, 2, 1, 3, 1, 2, 1, 4]⟩,
  ⟨5, 3, 0, [1, 2, 1, 3, 1, 3, 4]⟩,
  ⟨5, 3, 3, [1, 2, 1, 3, 1, 3, 4, 2, 4]⟩,
  ⟨5, 3, 4, [1, 2, 1, 3, 1, 3, 4, 2, 1, 4]⟩,
  ⟨5, 4, 0, [1, 2, 1, 3, 1, 3, 1, 4]⟩,
  ⟨5, 4, 3, [1, 2, 1, 3, 1, 3, 1, 4, 2, 4]⟩,
  ⟨5, 4, 4, [1, 2, 1, 3, 1, 3, 1, 4, 2, 1, 4]⟩,
  ⟨6, 0, 0, [1, 2, 1, 3, 1, 2]⟩,
  ⟨6, 0, 3, [1, 2, 1, 3, 1, 2, 1, 4]⟩,
  ⟨6, 0, 4, [1, 2, 1, 3, 1, 2, 1, 3, 1]⟩,
  ⟨6, 3, 0, [1, 2, 1, 3, 1, 2, 3, 4]⟩,
  ⟨6, 3, 3, [1, 2, 1, 3, 1, 2, 3, 4, 1, 4]⟩,
  ⟨6, 3, 4, [1, 2, 1, 3, 1, 2, 3, 4, 1, 3, 1]⟩,
  ⟨6, 4, 0, [1, 2, 1, 3, 1, 2, 3, 1, 4]⟩,
  ⟨6, 4, 3, [1, 2, 1, 3, 1, 2, 3, 1, 4, 1, 4]⟩,
  ⟨6, 4, 4, [1, 2, 1, 3, 1, 2, 3, 1, 4, 1, 3, 1]⟩]

/-- The directly checked rows have the advertised colors and no repeated colors
within their respective distances in the entire attached motif. -/
theorem left_motifs_checked : leftMotifs.all (fun m =>
    SafeMotif m && (m.word.take m.spine).drop (m.spine - 4) == state) = true := by
  decide +kernel

theorem right_motifs_checked : rightMotifs.all (fun m =>
    SafeMotif m && m.word.take 4 == state) = true := by
  decide +kernel

theorem short_motifs_checked : shortMotifs.all SafeMotif = true := by decide +kernel


def attachmentSize (size : Fin 3) : ℕ :=
  if size = 0 then 0 else size.val + 2

theorem left_motifs_cover :
    ∀ (size : Fin 3) (r : Fin 4),
      ∃ m ∈ leftMotifs, m.spine = r.val + 4 ∧ m.left = attachmentSize size ∧ m.right = 0 := by
  decide +kernel

theorem right_motifs_cover :
    ∀ (size : Fin 3) (r : Fin 4),
      ∃ m ∈ rightMotifs, m.spine = r.val + 7 ∧ m.left = 0 ∧ m.right = attachmentSize size := by
  decide +kernel

theorem short_motifs_cover :
    ∀ (left right : Fin 3) (r : Fin 5),
      (r.val = 0 → left = 0 ∨ right = 0) →
      ∃ m ∈ shortMotifs, m.spine = r.val + 2 ∧
        m.left = attachmentSize left ∧ m.right = attachmentSize right := by
  decide +kernel

theorem safe_motif_colors (m : Motif) (safe : SafeMotif m = true)
    (i : Fin m.word.length) : 1 ≤ m.word[i.val] ∧ m.word[i.val] ≤ 4 := by
  have validRows := (Bool.and_eq_true_iff.mp safe).1
  have valid := List.all_eq_true.mp validRows i.val (List.mem_range.mpr i.isLt)
  have bounds := (Bool.and_eq_true_iff.mp valid).1
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.getElem?_eq_getElem i.isLt,
    Option.getD_some] using bounds

def motifGraph (m : Motif) : SimpleGraph (Fin m.word.length) where
  Adj u v := u ≠ v ∧ adjacent m u.val v.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [adjacent, Bool.or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem close_step {m : Motif} {u x y k : ℕ} (bound : y < m.word.length)
    (reached : x ∈ closeVertices m u k) (step : x = y ∨ adjacent m x y = true) :
    y ∈ closeVertices m u (k + 1) := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr bound, ?_⟩
  exact List.any_eq_true.mpr ⟨x, reached, by simpa using step⟩

private theorem walk_in_closeVertices {m : Motif} {u v : Fin m.word.length}
    (w : (motifGraph m).Walk u v) : v.val ∈ closeVertices m u.val w.length := by
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => simp [closeVertices]
  | Hconcat w edge ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact close_step (Fin.isLt _) ih (Or.inr edge.2)

private theorem stay_in_closeVertices {m : Motif} {u v i j : ℕ} (vBound : v < m.word.length)
    (less : i ≤ j) (reached : v ∈ closeVertices m u i) : v ∈ closeVertices m u j := by
  induction j, less using Nat.le_induction with
  | base => exact reached
  | succ j _ ih => exact close_step vBound ih (Or.inl rfl)

/-- A checked motif satisfies the packing condition using the actual graph distance. -/
theorem safe_motif_edist (m : Motif) (safe : SafeMotif m = true)
    (u v : Fin m.word.length) (distinct : u ≠ v) (same : m.word[u.val] = m.word[v.val]) :
    (m.word[u.val] : ℕ∞) < (motifGraph m).edist u v := by
  by_contra! close
  have finite : (motifGraph m).edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) close
  obtain ⟨walk, length⟩ := SimpleGraph.exists_walk_of_edist_ne_top finite
  have le : walk.length ≤ m.word[u.val] := ENat.natCast_le_natCast.mp (length.trans_le close)
  have reached := stay_in_closeVertices v.isLt le (walk_in_closeVertices walk)
  have validRows := (Bool.and_eq_true_iff.mp safe).1
  have validSource := List.all_eq_true.mp validRows u.val (List.mem_range.mpr u.isLt)
  have validDests := (Bool.and_eq_true_iff.mp validSource).2
  have dest := List.all_eq_true.mp validDests v.val (by simpa using reached)
  simp only [List.getElem?_eq_getElem u.isLt, List.getElem?_eq_getElem v.isLt,
    Option.getD_some, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at dest
  exact dest.elim (fun eq => distinct (Fin.ext eq)) (fun neq => neq same.symm)

private theorem motif_step (m : Motif) (i : ℕ) (hi : i + 1 < m.spine)
    (bound : m.spine ≤ m.word.length) :
    (motifGraph m).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  constructor
  · intro eq
    have := congrArg Fin.val eq
    simp at this
  · unfold adjacent
    rw [Bool.or_eq_true]
    left
    apply List.contains_iff_mem.mpr
    have belongs : (i, i + 1) ∈ (List.range (m.spine - 1)).map (fun j => (j, j + 1)) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    simp only [edges, List.mem_append]
    tauto

private theorem motif_spine_walk (m : Motif) (bound : m.spine ≤ m.word.length)
    (i j : ℕ) (ij : i ≤ j) (inside : j < m.spine) :
    ∃ p : (motifGraph m).Walk ⟨i, by omega⟩ ⟨j, by omega⟩, p.length = j - i := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ j ij ih =>
    obtain ⟨p, length⟩ := ih (by omega)
    refine ⟨p.concat (motif_step m j inside bound), ?_⟩
    rw [SimpleGraph.Walk.length_concat, length]
    omega

/-- The spine of any checked decorated motif is a safe linear word. -/
theorem safe_motif_spine (m : Motif) (checked : SafeMotif m = true)
    (bound : m.spine ≤ m.word.length) : SafeWord (m.word.take m.spine) := by
  have span : (m.word.take m.spine).length = m.spine := List.length_take_of_le bound
  intro i j ordered gap same
  have hi : i.val < m.spine := by simpa only [span] using i.isLt
  have hj : j.val < m.spine := by simpa only [span] using j.isLt
  have ij : i.val < j.val := ordered
  let u : Fin m.word.length := ⟨i.val, by omega⟩
  let v : Fin m.word.length := ⟨j.val, by omega⟩
  obtain ⟨p, len⟩ := motif_spine_walk m bound i.val j.val (by omega) hj
  have limit : (motifGraph m).edist u v ≤ ((j.val - i.val : ℕ) : ℕ∞) := by
    rw [← len]
    exact p.edist_le
  have equal : m.word[u.val] = m.word[v.val] := by
    simpa only [List.getElem_take] using same
  have min := safe_motif_edist m checked u v (fun eq => by
    have := congrArg Fin.val eq
    exact (Nat.ne_of_lt ij) this) equal
  have small : j.val - i.val ≤ m.word[u.val] := by
    simpa only [List.getElem_take] using gap
  exact (not_lt_of_ge (limit.trans (ENat.natCast_le_natCast.mpr small))) min

/-- Extend a valid spine by any word compatible with the common four-symbol state. -/
theorem append_at_state {A B : List ℕ} (safe : SafeWord A)
    (bounded : ∀ i : Fin A.length, A[i.val] ≤ 4)
    (last : A.drop (A.length - 4) = state) (newSafe : SafeWord (state ++ B)) :
    SafeWord (A ++ B) := by
  apply safe_extend safe bounded
  rwa [last]

end ZeroSaturatedPacking
