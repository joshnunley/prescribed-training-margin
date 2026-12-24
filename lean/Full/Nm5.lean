import Full.Nm4
/-! **The optimal curve** for a constant score, in terms of the normal integral. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open TrainingMargin.Cost
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {r x xs y m a0 κ t : ℝ}

/-- Value `t` with `l(t) = l_x`. -/
theorem lx_t (hr : 0 < r) (hx : vK x < r) : ∃ t, 0 < t ∧ ell t = lx r x := by
  have a := lx_pos hr hx
  have b := lx_lt hr x
  have e := ell_inv (c := lx r x) (by linarith) b
  refine ⟨_, ?_, e⟩
  have : ell 0 < ell (lx r x / √(1 - lx r x ^ 2)) := by rw [e]; simpa [ell] using a
  exact ell_mono.lt_iff_lt.mp this

section
variable (h : Sc (gnu m a0)) (ha : 0 < a0) (hm : 0 < m) (hr : 0 < r) (hx : vK xs < r) (hp : m * pK xs = r * lx r xs)
include h ha hm hr hx hp

omit hm hx hp in
/-- Points of the curve are feasible. -/
theorem crv_mem (hy : vK y < r) (h0 : 0 ≤ kx m r y) (e : ell t = lx r y) : Dk (gnu m a0) (kx m r y) t ≤ ENNReal.ofReal r :=
  (gnu_feas h h0 ha hr (x := y) (by rw [kx, e]; ring) (by rw [e]; exact lx_nn r y)).mpr ⟨hy, e.le⟩

/-- Margins below the peak are below `κ_*`. -/
theorem crv_lt (h0 : 0 ≤ κ) (hκ : κ < kx m r xs) : κ < kst (gnu m a0) r := by
  obtain ⟨κ', a1, a2⟩ := exists_between hκ
  obtain ⟨y, ⟨y1, y2⟩, -⟩ := kx_inv hm hr hx hp a2
  have dy := (vK_mono y1).trans hx
  obtain ⟨t, -, t1⟩ := lx_t hr dy
  have D := crv_mem h ha hr (y := y) dy (by rw [y2]; linarith) t1
  rw [y2] at D
  obtain ⟨κ'', b1, b2⟩ := exists_between a1
  have := (h.strict hr b2 D).1
  exact b1.trans_le (le_csSup h.bdd ⟨h0.trans b1.le, (iInf_le _ t).trans_lt this⟩)

/-- Margins below `κ_*` are below the peak. -/
theorem crv_gt (h0 : 0 ≤ κ) (hκ : κ < kst (gnu m a0) r) : κ < kx m r xs := by
  obtain ⟨κ', a1, t, a2⟩ := h.lt_kst h0 hκ
  have h0' : 0 ≤ κ' := h0.trans a1.le
  have t0 := h.t_nn h0' (a2.trans_le le_top)
  have l0 : 0 ≤ ell t := by have := ell_mono.monotone t0; rwa [show ell 0 = 0 by simp [ell]] at this
  obtain ⟨b1, b2⟩ := h.strict hr a1 a2.le
  have z : κ - m * ell t < 0 := by
    rw [gnu_int (φ := fun q => q.2) measurable_snd, gnu_int (φ := fun q => q.2 * q.1) (by fun_prop)] at b2
    have e : ∫ x : ℝ, a0 * (x + m) ∂g1 = a0 * m := by
      rw [integral_const_mul, integral_add (g1_ml2.integrable one_le_two) (integrable_const _), g1_lin]; simp
    simp only [integral_const, probReal_univ, one_smul] at b2
    rw [e] at b2
    have sp := s_pos t
    have b3 : κ * √(1 + t ^ 2) < t * m := by
      refine lt_of_mul_lt_mul_right ?_ ha.le
      linarith
    have e2 : ell t * √(1 + t ^ 2) = t := by unfold ell; field_simp
    refine sub_neg.mpr (lt_of_mul_lt_mul_right ?_ sp.le)
    rw [mul_assoc, e2]; linarith
  obtain ⟨y, hy⟩ := nK_ex z
  obtain ⟨c1, c2⟩ := (gnu_feas h h0 ha hr hy l0).mp b1.le
  -- strictness from the larger margin
  have z' : κ' - m * ell t ≤ 0 := by
    have n := h.need (a2.trans_le le_top)
    rw [gnu_int (φ := fun q => q.2) measurable_snd, gnu_int (φ := fun q => q.2 * q.1) (by fun_prop)] at n
    have e : ∫ x : ℝ, a0 * (x + m) ∂g1 = a0 * m := by
      rw [integral_const_mul, integral_add (g1_ml2.integrable one_le_two) (integrable_const _), g1_lin]; simp
    simp only [integral_const, probReal_univ, one_smul] at n
    rw [e] at n
    have sp := s_pos t
    have b3 : κ' * √(1 + t ^ 2) ≤ t * m := by
      refine le_of_mul_le_mul_right ?_ ha
      linarith
    have e2 : ell t * √(1 + t ^ 2) = t := by unfold ell; field_simp
    refine sub_nonpos.mpr (le_of_mul_le_mul_right ?_ sp)
    rw [mul_assoc, e2]; linarith
  have k1 : κ ≤ kx m r y := by
    have := mul_le_mul_of_nonneg_left c2 hm.le
    unfold kx; linarith
  have k2 : κ < kx m r y ∨ y ≠ xs := by
    by_contra hh
    push Not at hh
    obtain ⟨g1', g2⟩ := hh
    obtain ⟨κ1, d1, d2⟩ := exists_between a1
    have z1 : κ1 - m * ell t < 0 := by linarith
    obtain ⟨y1, hy1⟩ := nK_ex z1
    obtain ⟨e1, e2⟩ := (gnu_feas h (h0.trans d1.le) ha hr hy1 l0).mp (h.strict hr d2 a2.le).1.le
    have : κ1 ≤ kx m r y1 := by
      have := mul_le_mul_of_nonneg_left e2 hm.le
      unfold kx; linarith
    have ne : kx m r y1 ≤ kx m r xs := by
      by_cases e : y1 = xs
      · rw [e]
      · exact (kx_max hm hr hx hp e1 e).le
    rw [← g2] at ne; linarith
  by_cases e : y = xs
  · rw [e] at k2; exact k2.resolve_right (by simp)
  · exact k1.trans_lt (kx_max hm hr hx hp c1 e)

/-- **The largest margin is the peak of the curve**, if the peak is positive. -/
theorem crv_kst : kst (gnu m a0) r = max 0 (kx m r xs) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun c hc => ?_
    rcases lt_or_ge c 0 with g | g
    · exact g.trans_le (le_max_left _ _)
    · exact (crv_gt h ha hm hr hx hp g hc).trans_le (le_max_right _ _)
  · refine max_le (Real.sSup_nonneg fun _ hc => hc.1) ?_
    rcases le_or_gt (kx m r xs) 0 with g | g
    · exact g.trans (Real.sSup_nonneg fun _ hc => hc.1)
    · refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c 0 with g' | g'
      · exact g'.trans_le (Real.sSup_nonneg fun _ hc => hc.1)
      · exact crv_lt h ha hm hr hx hp g' hc

/-- **The optimal alignment** at a margin below the peak: `l(t_κ) = l_x` where `κ_x = κ` on the increasing branch. -/
theorem crv_tst (h0 : 0 ≤ κ) (hy : y < xs) (e : kx m r y = κ) : ellE (tst (gnu m a0) r κ) = lx r y := by
  have dy := (vK_mono hy).trans hx
  obtain ⟨t, t0, t1⟩ := lx_t hr dy
  have D := crv_mem h ha hr dy (by rw [e]; exact h0) t1
  rw [e] at D
  have T : tst (gnu m a0) r κ = t := by
    refine le_antisymm (iSup₂_le fun t' ht' => ?_) (h.tst_ge D)
    refine EReal.coe_le_coe_iff.mpr (not_lt.mp fun lt => ?_)
    have l1 := ell_mono lt
    rw [t1] at l1
    have z : κ - m * ell t' < -pK (-y) := by
      have := mul_lt_mul_of_pos_left l1 hm
      rw [← e]; unfold kx; linarith
    obtain ⟨y', hy'⟩ := nK_ex (z.trans (neg_neg_of_pos (pK_pos _)))
    have y1 : y' < y := nK_mono.lt_iff_lt.mp (show -pK (-y') < -pK (-y) by rw [hy']; exact z)
    obtain ⟨c1, c2⟩ := (gnu_feas h h0 ha hr hy' ((lx_nn r y).trans l1.le)).mp ht'
    have k1 : κ ≤ kx m r y' := by
      have := mul_le_mul_of_nonneg_left c2 hm.le
      unfold kx; linarith
    have := (kx_mono hm hr hx hp).1 (mem_Iic.mpr (y1.trans hy).le) (mem_Iic.mpr hy.le) y1
    linarith
  rw [T, ellE_coe, t1]
end
end Full
