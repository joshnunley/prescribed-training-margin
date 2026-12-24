import Full.Str3
import Full.NormalIntegral
/-! **Strong signals** in two Gaussian classes: sizes of the parameters. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {u b s : ℝ} {y0 : ℝ → ℝ}

theorem m0_top (u : ℝ) : Tendsto (fun μ => m0 μ u) atTop atTop :=
  tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 0] with μ hμ using Real.le_sqrt_of_sq_le (show id μ ^ 2 ≤ μ ^ 2 + u ^ 2 by simp only [id]; linarith [sq_nonneg u])) tendsto_id

theorem m0_rat (u : ℝ) : Tendsto (fun μ => μ / m0 μ u) atTop (𝓝 1) := by
  have a := ((inv_lim tendsto_id 2 two_ne_zero (u ^ 2)).const_add 1).sqrt.inv₀ (by simp)
  rw [add_zero, Real.sqrt_one, inv_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  have e : m0 μ u = μ * √(1 + u ^ 2 / μ ^ 2) := by
    rw [m0, show μ ^ 2 + u ^ 2 = μ ^ 2 * (1 + u ^ 2 / μ ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ.le]
  have : 0 < √(1 + u ^ 2 / μ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [id]
  rw [e]; field_simp

/-- `A = μ²/m₀` is the argument of the error without a margin. -/
theorem A_top (u : ℝ) : Tendsto (fun μ => μ ^ 2 / m0 μ u) atTop atTop :=
  ((m0_rat u).pos_mul_atTop one_pos tendsto_id).congr fun μ => by simp only [id]; ring

theorem A_rat (u : ℝ) : Tendsto (fun μ => (μ ^ 2 / m0 μ u) ^ 2 / m0 μ u ^ 2) atTop (𝓝 1) := by
  have := (m0_rat u).pow 4
  rw [one_pow] at this
  exact this.congr fun μ => by ring

theorem log_rat (u : ℝ) : Tendsto (fun μ => Real.log μ / Real.log (m0 μ u)) atTop (𝓝 1) := by
  have a := ((m0_rat u).log one_ne_zero).mul (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (m0_top u)))
  have := a.const_add 1
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (m0_top u).eventually_gt_atTop 1] with μ hμ h1
  have := Real.log_pos h1
  simp only [Function.comp]
  rw [Real.log_div hμ.ne' (by linarith)]; field_simp; ring

/-- The error without a margin. -/
theorem free_eq {μ : ℝ} (hμ : 0 < μ) (u : ℝ) : risk (locf μ) √(pg μ u) = pP (-(μ ^ 2 / m0 μ u)) := by
  have := locf_err hμ u zero_le_one le_rfl
  rwa [mul_one, mul_one] at this

/-- Powers of logarithms are small. -/
theorem log_pw (c : ℝ) {a : ℝ} (ha : 0 < a) : Tendsto (fun x : ℝ => Real.log x ^ c / x ^ a) atTop (𝓝 0) := (isLittleO_log_rpow_rpow_atTop c ha).tendsto_div_nhds_zero

/-- `m₀² φ(y₀)/(u² y₀³)` on the scale `y₀ = b √(log m₀)`. -/
theorem scale_b (hb : 0 < b) (u : ℝ) {m : ℝ} (hm : 1 < m) : m ^ 2 * (gph (b * √(Real.log m)) / (u ^ 2 * (b * √(Real.log m)) ^ 3)) = m ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log m ^ (3 / 2 : ℝ)) := by
  have L := Real.log_pos hm
  have m0 : 0 < m := by linarith
  have e1 : √(Real.log m) ^ 3 = Real.log m ^ (3 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul L.le]; norm_num
  have e2 : m ^ 2 * Real.exp (-((b * √(Real.log m)) ^ 2 / 2)) = m ^ (2 - b ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos m0, mul_pow, Real.sq_sqrt L.le]
    nth_rewrite 1 [← Real.exp_log m0]
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [gph_exp, ← e2, mul_pow b _ 3, e1]
  have : 0 < Real.log m ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos L _
  field_simp

/-- `m₀ φ(y₀)` is bounded for `b ≥ √2`. -/
theorem scale_c (hb : √2 ≤ b) {m : ℝ} (hm : 1 < m) : m * gph (b * √(Real.log m)) ≤ 1 := by
  have L := Real.log_pos hm
  have m0 : 0 < m := by linarith
  have b2 : 2 ≤ b ^ 2 := by have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hb 2; rwa [Real.sq_sqrt two_pos.le] at this
  have e2 : m * Real.exp (-((b * √(Real.log m)) ^ 2 / 2)) ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt L.le]
    nth_rewrite 1 [← Real.exp_log m0]
    rw [← Real.exp_add]
    refine Real.exp_le_one_iff.mpr ?_
    nlinarith
  have pi1 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  rw [gph_exp, mul_div_assoc', div_le_one (by positivity)]
  exact e2.trans pi1

/-- The finer scale `y₀² = 4 log m₀ - 3 log log m₀ + s`. -/
def fsc (s m : ℝ) : ℝ := √(4 * Real.log m - 3 * Real.log (Real.log m) + s)

theorem fsc_rat (s : ℝ) : Tendsto (fun m => fsc s m ^ 2 / Real.log m) atTop (𝓝 4) ∧ ∀ᶠ m in atTop, fsc s m ^ 2 = 4 * Real.log m - 3 * Real.log (Real.log m) + s ∧ 0 < fsc s m := by
  have a : Tendsto (fun L : ℝ => 4 - 3 * (Real.log L ^ (1:ℝ) / L ^ (1:ℝ)) + s / L ^ 1) atTop (𝓝 4) := by
    simpa using (((log_pw 1 one_pos).const_mul 3).const_sub 4).add (inv_lim tendsto_id 1 one_ne_zero s)
  have b := a.comp Real.tendsto_log_atTop
  have ev : ∀ᶠ m in atTop, fsc s m ^ 2 = 4 * Real.log m - 3 * Real.log (Real.log m) + s ∧ 0 < fsc s m := by
    filter_upwards [b.eventually (lt_mem_nhds (show (0:ℝ) < 4 by norm_num)), Real.tendsto_log_atTop.eventually_gt_atTop 0] with m h L
    simp only [Function.comp, Real.rpow_one, pow_one] at h
    have : 0 < 4 * Real.log m - 3 * Real.log (Real.log m) + s := by
      have := mul_pos h L
      have e : (4 - 3 * (Real.log (Real.log m) / Real.log m) + s / Real.log m) * Real.log m = 4 * Real.log m - 3 * Real.log (Real.log m) + s := by field_simp
      rwa [e] at this
    exact ⟨Real.sq_sqrt this.le, Real.sqrt_pos.mpr this⟩
  refine ⟨b.congr' ?_, ev⟩
  filter_upwards [ev, Real.tendsto_log_atTop.eventually_gt_atTop 0] with m h L
  simp only [Function.comp, Real.rpow_one, pow_one]
  rw [h.1]; field_simp

/-- `m₀² φ(y₀)` on the finer scale. -/
theorem fsc_phi (s : ℝ) : ∀ᶠ m in atTop, m ^ 2 * gph (fsc s m) = Real.log m ^ (3 / 2 : ℝ) * (Real.exp (-(s / 2)) / √(2 * Real.pi)) := by
  filter_upwards [(fsc_rat s).2, Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with m h L m0
  have e : m ^ 2 * Real.exp (-(fsc s m ^ 2 / 2)) = Real.log m ^ (3 / 2 : ℝ) * Real.exp (-(s / 2)) := by
    rw [h.1, Real.rpow_def_of_pos L]
    nth_rewrite 1 [← Real.exp_log m0]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [gph_exp, mul_div_assoc', e, mul_div_assoc]

theorem fsc_top (s : ℝ) : Tendsto (fsc s) atTop atTop := by
  have := ((fsc_rat s).1.sqrt).pos_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) (tendsto_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num) |>.comp Real.tendsto_log_atTop)
  refine this.congr' ?_
  filter_upwards [(fsc_rat s).2, Real.tendsto_log_atTop.eventually_gt_atTop 0] with m h L
  simp only [Function.comp]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ L.ne', Real.sqrt_sq h.2.le]

theorem fsc_lim (hu : 0 < u) (s : ℝ) : Tendsto (fun m => m ^ 2 * (gph (fsc s m) / (u ^ 2 * fsc s m ^ 3))) atTop (𝓝 (Real.exp (-(s / 2)) / (8 * √(2 * Real.pi) * u ^ 2))) := by
  have a := (((fsc_rat s).1.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))).inv₀ (by positivity)).mul_const (Real.exp (-(s / 2)) / (√(2 * Real.pi) * u ^ 2))
  have e8 : (4:ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
  rw [e8] at a
  have e9 : (8:ℝ)⁻¹ * (Real.exp (-(s / 2)) / (√(2 * Real.pi) * u ^ 2)) = Real.exp (-(s / 2)) / (8 * √(2 * Real.pi) * u ^ 2) := by field_simp
  rw [e9] at a
  refine a.congr' ?_
  filter_upwards [(fsc_rat s).2, fsc_phi s, Real.tendsto_log_atTop.eventually_gt_atTop 0] with m h ph L
  have p := h.2
  have e3 : (fsc s m ^ 2 / Real.log m) ^ (3 / 2 : ℝ) = fsc s m ^ 3 / Real.log m ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (sq_nonneg _) L.le]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.le, ← Real.rpow_natCast]; norm_num
  have : 0 < Real.log m ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos L _
  rw [e3, ← mul_div_assoc (m ^ 2), ph]; field_simp

/-- `m₀ φ(y₀) → 0` on the finer scale. -/
theorem fsc_c (s : ℝ) : ∀ᶠ m in atTop, m * gph (fsc s m) ≤ 1 := by
  have a := (log_pw (3 / 2) one_pos).mul_const (Real.exp (-(s / 2)) / √(2 * Real.pi))
  rw [zero_mul] at a
  filter_upwards [a.eventually (gt_mem_nhds one_pos), fsc_phi s, eventually_gt_atTop 0] with m h ph m0
  rw [Real.rpow_one, div_mul_eq_mul_div, ← ph] at h
  have e : m ^ 2 * gph (fsc s m) / m = m * gph (fsc s m) := by field_simp
  rw [e] at h; exact h.le

theorem fsc_lin (s : ℝ) : Tendsto (fun m => fsc s m / m) atTop (𝓝 0) := by
  have a := (((fsc_rat s).1.mul (log_pw 1 two_pos))).sqrt
  rw [mul_zero, Real.sqrt_zero] at a
  refine a.congr' ?_
  filter_upwards [(fsc_rat s).2, Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with m h L m0
  have e : fsc s m ^ 2 / Real.log m * (Real.log m ^ (1:ℝ) / m ^ (2:ℝ)) = (fsc s m / m) ^ 2 := by
    rw [Real.rpow_one, Real.rpow_two]; field_simp
  rw [e, Real.sqrt_sq (div_nonneg h.2.le m0.le)]
end Full
