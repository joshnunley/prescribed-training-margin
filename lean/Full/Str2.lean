import Full.Str1
/-! **Strong signals**: the peak of the curve. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ι : Type} {F : Filter ι} {y l A m x : ι → ℝ} {r : ℝ}

/-- The peak moves to `-∞` as the signal grows. -/
theorem pk_top (hr : 0 < r) (hm : Tendsto m F atTop) (hp : ∀ᶠ i in F, m i * pK (-y i) = r * lx r (-y i)) : Tendsto y F atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  have k := pK_pos (-B)
  filter_upwards [hp, hm.eventually_gt_atTop (r / pK (-B)), hm.eventually_gt_atTop 0] with i a b c
  by_contra h
  have h1 := pK_mono (show -B < -y i by linarith)
  rw [div_lt_iff₀ k] at b
  have h2 := mul_lt_mul_of_pos_left h1 c
  have h3 := mul_le_of_le_one_right hr.le (lx_lt hr (-y i)).le
  linarith

section
variable (hr : 0 < r) (hm : Tendsto m F atTop) (hp : ∀ᶠ i in F, m i * pK (-y i) = r * lx r (-y i))
include hr hm hp

/-- `m₀ φ(y)/y² → u²` at the peak. -/
theorem pk_phi : Tendsto (fun i => m i * (gph (y i) / y i ^ 2)) F (𝓝 r) := by
  have hy := pk_top hr hm hp
  have := ((lx_lim r hy).const_mul r).div (K_asy hy) one_ne_zero
  rw [mul_one, div_one] at this
  refine this.congr' ?_
  filter_upwards [hp, hy.eventually_gt_atTop 0] with i a b
  have g := gph_pos (y i)
  have k := pK_pos (-y i)
  simp only [Pi.div_apply]
  rw [← a]; field_simp

/-- `y² ~ 2 log m₀` at the peak. -/
theorem pk_log : Tendsto (fun i => √(2 * Real.log (m i)) / y i) F (𝓝 1) := by
  have hy := pk_top hr hm hp
  have a := (pk_phi hr hm hp).log hr.ne'
  have b := (a.add_const (Real.log √(2 * Real.pi))).mul (inv_lim hy 2 two_ne_zero 2)
  have c := (log_sq_lim.comp hy).const_mul 4
  rw [mul_zero] at b c
  have d := ((b.add c).const_add 1).sqrt
  simp only [add_zero, Real.sqrt_one] at d
  refine d.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with i y0 m0
  have g := gph_pos (y i)
  have e : Real.log (m i * (gph (y i) / y i ^ 2)) = Real.log (m i) - y i ^ 2 / 2 - Real.log √(2 * Real.pi) - 2 * Real.log (y i) := by
    rw [Real.log_mul m0.ne' (by positivity), Real.log_div g.ne' (by positivity), gph_log, Real.log_pow]; push_cast; ring
  have e2 : 1 + ((Real.log (m i * (gph (y i) / y i ^ 2)) + Real.log √(2 * Real.pi)) * (2 / y i ^ 2) + 4 * (Real.log (y i) / y i ^ 2)) = 2 * Real.log (m i) / y i ^ 2 := by
    rw [e]; field_simp; ring
  simp only [Function.comp]
  rw [e2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq y0.le]

/-- `m₀ y (1 - l²) → 2` at the peak. -/
theorem pk_gap : Tendsto (fun i => m i * y i * (1 - lx r (-y i) ^ 2)) F (𝓝 2) := by
  have hy := pk_top hr hm hp
  have := ((pk_phi hr hm hp).mul (V_asy hy)).div_const r
  rw [mul_div_cancel_left₀ _ hr.ne'] at this
  refine this.congr' ?_
  have hv : ∀ᶠ i in F, vK (-y i) < r := (vK_lim.comp hy).eventually (gt_mem_nhds hr)
  filter_upwards [hy.eventually_gt_atTop 0, hv] with i y0 v
  have g := gph_pos (y i)
  rw [lx_sq hr v]; field_simp; ring

/-- `m₀ (1 - l) → 0` at the peak. -/
theorem pk_one : Tendsto (fun i => m i * (1 - lx r (-y i))) F (𝓝 0) := by
  have hy := pk_top hr hm hp
  have := ((pk_gap hr hm hp).mul (inv_lim hy 1 one_ne_zero 1)).div ((lx_lim r hy).const_add 1) (by norm_num)
  rw [mul_zero, zero_div] at this
  refine this.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0] with i y0
  have := lx_nn r (-y i)
  have : 1 + lx r (-y i) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp; ring

/-- `m₀ - κ_* = y + o(1)`. -/
theorem pk_kap : Tendsto (fun i => m i - kx (m i) r (-y i) - y i) F (𝓝 0) := by
  have hy := pk_top hr hm hp
  have := (pk_one hr hm hp).add (K_lim.comp hy)
  rw [add_zero] at this
  refine this.congr fun i => ?_
  have := pK_sub (y i)
  simp only [Function.comp, kx, neg_neg]
  linarith

/-- `κ_* = m₀ - (1 + o(1)) √(2 log m₀)`. -/
theorem pk_kst : Tendsto (fun i => (m i - kx (m i) r (-y i)) / √(2 * Real.log (m i))) F (𝓝 1) := by
  have hy := pk_top hr hm hp
  have a := ((pk_kap hr hm hp).mul (inv_lim hy 1 one_ne_zero 1)).add_const 1
  have := a.div (pk_log hr hm hp) one_ne_zero
  rw [mul_zero, zero_add, div_one] at this
  refine this.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 0, hm.eventually_gt_atTop 1] with i y0 m1
  have : 0 < √(2 * Real.log (m i)) := Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos m1))
  simp only [Pi.div_apply]
  field_simp; ring
end

theorem log_lin (hm : Tendsto m F atTop) (c : ℝ) : Tendsto (fun i => √(c * Real.log (m i)) / m i) F (𝓝 0) := by
  have a := ((log_sq_lim.comp hm).const_mul c).sqrt
  rw [mul_zero, Real.sqrt_zero] at a
  refine a.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i m0
  simp only [Function.comp]
  rw [← mul_div_assoc, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq m0.le]

/-- `κ_*/m₀ → 1`. -/
theorem pk_rel (hr : 0 < r) (hm : Tendsto m F atTop) (hp : ∀ᶠ i in F, m i * pK (-y i) = r * lx r (-y i)) : Tendsto (fun i => kx (m i) r (-y i) / m i) F (𝓝 1) := by
  have := ((pk_kst hr hm hp).mul (log_lin hm 2)).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1] with i m1
  have : 0 < √(2 * Real.log (m i)) := Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos m1))
  have : 0 < m i := by linarith
  field_simp; ring
end Full
