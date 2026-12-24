import PackingMotifMetric
import PackingTerminals

namespace ZeroSaturatedPacking

open SimpleGraph

def TerminalCycle.size {V : Type*} {G : SimpleGraph V} {u : V}
    (cycle : TerminalCycle G u) : ℕ := cycle.interior.length + 1

def terminalList {V : Type*} {G : SimpleGraph V} {u : V} :
    Option (TerminalCycle G u) → List V
  | none => []
  | some cycle => cycle.interior

def terminalSize {V : Type*} {G : SimpleGraph V} {u : V} :
    Option (TerminalCycle G u) → ℕ
  | none => 0
  | some cycle => cycle.size

theorem terminalList_length {V : Type*} {G : SimpleGraph V} {u : V}
    (t : Option (TerminalCycle G u)) : (terminalList t).length = terminalSize t - 1 := by
  cases t <;> simp [terminalList, terminalSize, TerminalCycle.size]

theorem terminalSize_legal {V : Type*} {G : SimpleGraph V} {u : V}
    (t : Option (TerminalCycle G u)) : LegalAttachment (terminalSize t) := by
  cases t with
  | none => exact Or.inl rfl
  | some cycle =>
    cases cycle
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem mem_terminalList {V : Type*} {G : SimpleGraph V} {u x : V}
    {o : Option (TerminalCycle G u)} :
    x ∈ terminalList o ↔ ∃ t, o = some t ∧ x ∈ t.interior := by
  cases o <;> simp [terminalList]

theorem terminalList_nodup {V : Type*} {G : SimpleGraph V} {u : V}
    (t : Option (TerminalCycle G u)) : (terminalList t).Nodup := by
  cases t with
  | none => simp [terminalList]
  | some cycle =>
    cases cycle with
    | triangle a b ab pa pb => simp [terminalList, TerminalCycle.interior, ab]
    | square a w b uw ab pa pw pb =>
      have aw := ((pa w).mpr (Or.inr rfl)).ne
      have wb := ((pb w).mpr (Or.inr rfl)).ne.symm
      simp [terminalList, TerminalCycle.interior, aw, ab, wb]

/-- The exact edges incident with a private vertex agree with the
triangle or square in the ordered motif. -/
theorem TerminalCycle.indexed_edge {V : Type*} {G : SimpleGraph V}
    {root x y : V} (t : TerminalCycle G root) (inside : x ∈ t.interior)
    (edge : G.Adj x y) (index : V → ℕ) (rootPos start : ℕ)
    (rootIndex : index root = rootPos)
    (slots : ∀ i : Fin t.interior.length, index t.interior[i.val] = start + i.val) :
    (index x, index y) ∈ cycleEdges rootPos start t.size ∨
      (index y, index x) ∈ cycleEdges rootPos start t.size := by
  cases t with
  | triangle a b different first last =>
    have atA : index a = start := by simpa [interior] using slots ⟨0, by simp [interior]⟩
    have atB : index b = start + 1 := by simpa [interior] using slots ⟨1, by simp [interior]⟩
    change (index x, index y) ∈ [(rootPos, start), (start, start + 1), (start + 1, rootPos)] ∨
      (index y, index x) ∈ [(rootPos, start), (start, start + 1), (start + 1, rootPos)]
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · rcases (first y).mp edge with rfl | rfl <;> simp [atA, atB, rootIndex]
    · rcases (last y).mp edge with rfl | rfl <;> simp [atA, atB, rootIndex]
  | square a w b opposite different first middle last =>
    have atA : index a = start := by simpa [interior] using slots ⟨0, by simp [interior]⟩
    have atW : index w = start + 1 := by simpa [interior] using slots ⟨1, by simp [interior]⟩
    have atB : index b = start + 2 := by simpa [interior] using slots ⟨2, by simp [interior]⟩
    change (index x, index y) ∈
        [(rootPos, start), (start, start + 1), (start + 1, start + 2), (start + 2, rootPos)] ∨
      (index y, index x) ∈
        [(rootPos, start), (start, start + 1), (start + 1, start + 2), (start + 2, rootPos)]
    simp only [interior, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · rcases (first y).mp edge with rfl | rfl <;> simp [atA, atW, rootIndex]
    · rcases (middle y).mp edge with rfl | rfl <;> simp [atA, atW, atB]
    · rcases (last y).mp edge with rfl | rfl <;> simp [atW, atB, rootIndex]

end ZeroSaturatedPacking
