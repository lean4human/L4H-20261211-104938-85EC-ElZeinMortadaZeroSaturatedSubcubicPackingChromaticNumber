import PackingTemplates
import PackingRestoration
import PackingSpine

namespace ZeroSaturatedPacking

open SimpleGraph

def HasUnitSteps {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.Adj u v →
    ∃ d : ℤ, d.natAbs = 1 ∧ (u.val : ℤ) + d ≡ (v.val : ℤ) [ZMOD (n : ℤ)]

private theorem signed_walk {n : ℕ} {G : SimpleGraph (Fin n)} (step : HasUnitSteps G)
    {u v : Fin n} (p : G.Walk u v) :
    ∃ d : ℤ, d.natAbs ≤ p.length ∧ (u.val : ℤ) + d ≡ (v.val : ℤ) [ZMOD (n : ℤ)] := by
  induction p with
  | nil =>
    exact ⟨0, by simp, by simp⟩
  | @cons a b c edge p ih =>
    obtain ⟨d, hd, target⟩ := ih
    obtain ⟨one, hone, first⟩ := step a b edge
    have displacement := Int.natAbs_add_le one d
    refine ⟨one + d, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_cons]
      omega
    · simpa only [add_assoc] using (first.add_right d).trans target

private theorem mod_index {n : ℕ} (u v : Fin n) {d : ℕ}
    (move : (u.val : ℤ) + (d : ℤ) ≡ (v.val : ℤ) [ZMOD (n : ℤ)]) :
    (u.val + d) % n = v.val := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod, Nat.cast_add]
  change ((u.val : ℤ) + d) % (n : ℤ) = (v.val : ℤ) % (n : ℤ) at move
  exact move.trans (Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt))

private theorem no_short_cyclic_repeat {w : List ℕ} (loop : StateLoop w)
    {G : SimpleGraph (Fin w.length)} (step : HasUnitSteps G)
    {u v : Fin w.length} (distinct : u ≠ v) (same : w[u.val] = w[v.val])
    (p : G.Walk u v) (short : p.length ≤ w[u.val]) : False := by
  obtain ⟨d, radius, ends⟩ := signed_walk step p
  have h : d.natAbs ≤ w[u.val] := radius.trans short
  have eqColor (i j : ℕ) (hi : i < w.length) (hj : j < w.length) (eq : i = j) :
      w[i] = w[j] := by subst j; rfl
  by_cases nonnegative : 0 ≤ d
  · have cast := Int.natAbs_of_nonneg nonnegative
    have moved : (u.val : ℤ) + (d.natAbs : ℤ) ≡ (v.val : ℤ) [ZMOD (w.length : ℤ)] := by
      simpa only [cast] using ends
    have final := mod_index u v moved
    have positive : 0 < d.natAbs := by
      by_contra! zero
      have z : d.natAbs = 0 := by omega
      simp [z, Nat.mod_eq_of_lt u.isLt] at final
      exact distinct (Fin.ext final)
    exact loop.cyclic_radius u d.natAbs positive h (same.trans (eqColor _ _ _ _ final.symm))
  · have cast := Int.natAbs_of_nonneg (a := -d) (by omega)
    have moved : (v.val : ℤ) + (d.natAbs : ℤ) ≡ (u.val : ℤ) [ZMOD (w.length : ℤ)] := by
      rw [← Int.natAbs_neg d, cast]
      simpa only [add_assoc, add_neg_cancel, add_zero] using (ends.add_right (-d)).symm
    have final := mod_index v u moved
    have positive : 0 < d.natAbs := by omega
    rw [same] at h
    exact loop.cyclic_radius v d.natAbs positive h (same.symm.trans (eqColor _ _ _ _ final.symm))

private theorem threshold_value (c : Fin 4) : threshold c = (c.val + 1 : ℕ) := by
  revert c
  decide +kernel

/-- Any checked loop word colors a graph whose steps follow that cyclic order. -/
theorem loop_packing {w : List ℕ} (loop : StateLoop w)
    (G : SimpleGraph (Fin w.length)) (step : HasUnitSteps G) :
    ∃ color : Fin w.length → Fin 4, IsPacking G color ∧
      ∀ i, (color i).val + 1 = w[i.val] := by
  have colorBounds (i : Fin w.length) := loop.colors _ (List.getElem_mem i.isLt)
  let color (i : Fin w.length) : Fin 4 := ⟨w[i.val] - 1, by have := colorBounds i; omega⟩
  have value (i : Fin w.length) : (color i).val + 1 = w[i.val] := by
    change w[i.val] - 1 + 1 = w[i.val]
    have := colorBounds i
    omega
  refine ⟨color, ?_, value⟩
  intro u v distinct same
  have eq : w[u.val] = w[v.val] := by rw [← value u, ← value v, same]
  rw [threshold_value, value]
  by_contra! close
  have finite : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) close
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top finite
  have short := ENat.natCast_le_natCast.mp (hp.trans_le close)
  exact no_short_cyclic_repeat loop step distinct eq p short

private theorem step_reverses {n : ℕ} {u v : Fin n}
    (h : ∃ d : ℤ, d.natAbs = 1 ∧ (u.val : ℤ) + d ≡ (v.val : ℤ) [ZMOD (n : ℤ)]) :
    ∃ d : ℤ, d.natAbs = 1 ∧ (v.val : ℤ) + d ≡ (u.val : ℤ) [ZMOD (n : ℤ)] := by
  obtain ⟨d, hd, move⟩ := h
  refine ⟨-d, by simpa using hd, ?_⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using (move.add_right (-d)).symm

/-- A linear ordering with at most one closing edge has only cyclic unit steps. -/
theorem unit_steps_of_order {n : ℕ} {G : SimpleGraph (Fin n)}
    (nearest : ∀ u v : Fin n, u.val < v.val → G.Adj u v →
      v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n)) : HasUnitSteps G := by
  have forward (u v : Fin n) (order : u.val < v.val) (edge : G.Adj u v) :
      ∃ d : ℤ, d.natAbs = 1 ∧ (u.val : ℤ) + d ≡ (v.val : ℤ) [ZMOD (n : ℤ)] := by
    rcases nearest u v order edge with successor | wrap
    · refine ⟨1, rfl, ?_⟩
      have eq : (u.val : ℤ) + 1 = (v.val : ℤ) := by omega
      rw [eq]
    · refine ⟨-1, rfl, Int.modEq_iff_dvd.mpr ?_⟩
      refine ⟨1, ?_⟩
      omega
  intro u v edge
  rcases lt_trichotomy u.val v.val with uv | eq | vu
  · exact forward u v uv edge
  · have same : u = v := Fin.ext eq
    subst v
    exact (G.loopless.irrefl _ edge).elim
  · exact step_reverses (forward v u vu edge.symm)

/-- A path or cyclic ordering on any finite number of vertices admits a packing coloring. -/
theorem packing_of_order {n : ℕ} (G : SimpleGraph (Fin n))
    (nearest : ∀ u v : Fin n, u.val < v.val → G.Adj u v →
      v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n)) :
    ∃ color : Fin n → Fin 4, IsPacking G color := by
  by_cases long : 4 ≤ n
  · obtain ⟨w, length, loop⟩ := arbitrary_gap n long
    subst n
    obtain ⟨color, good, _⟩ := loop_packing loop G (unit_steps_of_order nearest)
    exact ⟨color, good⟩
  · let color (i : Fin n) : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩
    refine ⟨color, ?_⟩
    intro u v distinct same
    have equal := congrArg (fun i : Fin 4 => i.val) same
    exact (distinct (Fin.ext equal)).elim

/-- The unmarked connected degree-two case of the packing problem. -/
theorem packing_connected_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (connected : G.Connected)
    (degreeBound : ∀ v, G.degree v ≤ 2) :
    ∃ color : V → Fin 4, IsPacking G color := by
  classical
  obtain ⟨l, _, nodup, spanning, _, order⟩ := degree_two_spine G connected degreeBound
  let e : Fin l.length ≃ V := Equiv.ofBijective l.get
    ⟨List.nodup_iff_injective_get.mp nodup, fun v => by
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem (spanning v)
      exact ⟨⟨i, hi⟩, h⟩⟩
  let H := G.comap e
  obtain ⟨color, packing⟩ := packing_of_order H order
  let f : G →g H :=
    { toFun := e.symm
      map_rel' := by
        intro u v edge
        change G.Adj (e (e.symm u)) (e (e.symm v))
        simpa using edge }
  refine ⟨color ∘ f, packing_pullback f packing ?_⟩
  intro u v distinct same
  exact (distinct (e.symm.injective same)).elim

/-- In a cyclic order with marked gaps at least four, all marked vertices
can receive the color of threshold one. -/
theorem packing_marked_cycle (gaps : List ℕ) (nonempty : gaps ≠ [])
    (long : ∀ d ∈ gaps, 4 ≤ d) :
    ∃ w : List ℕ, w.length = gaps.sum ∧
      ∀ (G : SimpleGraph (Fin w.length)), HasUnitSteps G →
        ∃ color : Fin w.length → Fin 4, IsPacking G color ∧
          ∀ i, i.val + 1 ∈ markOffsets gaps → color i = 0 := by
  obtain ⟨w, length, loop, marks⟩ := color_marked_gaps gaps nonempty long
  refine ⟨w, length, ?_⟩
  intro G steps
  obtain ⟨color, packing, values⟩ := loop_packing loop G steps
  refine ⟨color, packing, ?_⟩
  intro i mark
  have entry := marks (i.val + 1) mark
  simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem i.isLt, Option.some.injEq] at entry
  have eq := values i
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

end ZeroSaturatedPacking
