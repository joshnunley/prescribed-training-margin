import Full.Nm5
/-! **Strong signals**: asymptotics of the normal integral and of ratios of tails. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ι : Type} {F : Filter ι} {y l A m x : ι → ℝ} {r : ℝ}

theorem inv_lim (hy : Tendsto y F atTop) (k : ℕ) (hk : k ≠ 0) (c : ℝ) : Tendsto (fun i => c / y i ^ k) F (𝓝 0) := by
  have := ((ipw_lim k hk).comp hy).const_mul c
  rw [mul_zero] at this
  exact this.congr fun i => by simp only [Function.comp]; ring

/-- `V(-y) ~ 2φ(y)/y³`. -/
theorem V_asy (hy : Tendsto y F atTop) : Tendsto (fun i => vK (-y i) / (gph (y i) / y i ^ 3)) F (𝓝 2) := by
  have a1 : Tendsto (fun i => 2 + 3 / y i ^ 2) F (𝓝 2) := by simpa using (inv_lim hy 2 two_ne_zero 3).const_add 2
  have a2 : Tendsto (fun i => 2 - 12 / y i ^ 2 - 15 / y i ^ 4 - gph (y i) * (1 / y i ^ 1)) F (𝓝 2) := by
    simpa using (((inv_lim hy 2 two_ne_zero 12).const_sub 2).sub (inv_lim hy 4 (by norm_num) 15)).sub ((gph_lim.comp hy).mul (inv_lim hy 1 one_ne_zero 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a2 a1 ?_ ?_
  · filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have g := gph_pos (y i)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (V_tail hi).1
    field_simp
  · filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have g := gph_pos (y i)
    rw [div_le_iff₀ (by positivity)]
    refine (V_tail hi).2.trans (le_of_eq ?_)
    field_simp

/-- `K(-y) ~ φ(y)/y²`. -/
theorem K_asy (hy : Tendsto y F atTop) : Tendsto (fun i => pK (-y i) / (gph (y i) / y i ^ 2)) F (𝓝 1) := by
  have a2 : Tendsto (fun i => 1 - 3 / y i ^ 2) F (𝓝 1) := by simpa using (inv_lim hy 2 two_ne_zero 3).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a2 tendsto_const_nhds ?_ ?_
  · filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have g := gph_pos (y i)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (K_tail hi).1
    field_simp
  · filter_upwards [hy.eventually_gt_atTop 0] with i hi
    have g := gph_pos (y i)
    rw [div_le_iff₀ (by positivity)]
    refine (K_tail hi).2.trans (le_of_eq ?_)
    field_simp

/-- **Integrated tail ratio**: `log (Φ(-A l)/Φ(-A)) ~ A² (1 - l²)/2` as `A → ∞` and `l → 1` from below. -/
theorem ratio_asy (hA : Tendsto A F atTop) (hl : Tendsto l F (𝓝 1)) (h1 : ∀ᶠ i in F, l i < 1) :
    Tendsto (fun i => Real.log (pP (-(A i * l i)) / pP (-A i)) / (A i ^ 2 * (1 - l i ^ 2) / 2)) F (𝓝 1) := by
  have a1 : Tendsto (fun i => 1 + 2 / A i ^ 2 * (1 / (l i * (1 + l i)))) F (𝓝 1) := by
    have := ((inv_lim hA 2 two_ne_zero 2).mul ((tendsto_const_nhds (x := (1:ℝ))).div (hl.mul (hl.const_add 1)) (by norm_num))).const_add 1
    simpa using this
  have l0 := hl.eventually (lt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a1 ?_ ?_
  · filter_upwards [hA.eventually_gt_atTop 0, l0, h1] with i a b c
    have d : 0 < 1 - l i ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity), one_mul]
    refine le_trans (le_of_eq ?_) (tail_ratio (mul_pos a b) (mul_le_of_le_one_right a.le c.le)).1
    ring
  · filter_upwards [hA.eventually_gt_atTop 0, l0, h1] with i a b c
    have d : 0 < 1 - l i ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    refine (tail_ratio (mul_pos a b) (mul_le_of_le_one_right a.le c.le)).2.trans ?_
    have e1 : A i / (A i * l i) = 1 / l i := by field_simp
    have e2 := Real.log_le_sub_one_of_pos (show 0 < 1 / l i by positivity)
    have e3 : (1 + 2 / A i ^ 2 * (1 / (l i * (1 + l i)))) * (A i ^ 2 * (1 - l i ^ 2) / 2) = (A i ^ 2 - (A i * l i) ^ 2) / 2 + (1 / l i - 1) := by
      have : 1 + l i ≠ 0 := by positivity
      field_simp; ring
    rw [e1, e3]; linarith

theorem gph_log (y : ℝ) : Real.log (gph y) = -(y ^ 2 / 2) - Real.log √(2 * Real.pi) := by
  have : gph y = (√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by simp [gph, gaussianPDFReal_def]; left; ring_nf
  rw [this, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

theorem gph_exp (y : ℝ) : gph y = Real.exp (-(y ^ 2 / 2)) / √(2 * Real.pi) := by
  rw [div_eq_inv_mul]; simp [gph, gaussianPDFReal_def]; left; ring_nf

theorem gph_quot (a b : ℝ) : gph a / gph b = Real.exp ((b ^ 2 - a ^ 2) / 2) := by
  rw [gph_exp, gph_exp, div_div_div_cancel_right₀ (by positivity), ← Real.exp_sub]; congr 1; ring

theorem gph_anti {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : gph b ≤ gph a := by
  rw [gph_exp, gph_exp]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

theorem log_sq_lim : Tendsto (fun y : ℝ => Real.log y / y ^ 2) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have a := this.mul tendsto_inv_atTop_zero
  rw [zero_mul] at a
  exact a.congr fun y => by simp; ring

/-- `l_x → 1` as `x → -∞`. -/
theorem lx_lim (r : ℝ) (hy : Tendsto y F atTop) : Tendsto (fun i => lx r (-y i)) F (𝓝 1) := by
  have := ((vK_lim.comp hy).div_const r).const_sub 1 |>.sqrt
  simpa [lx] using this
end Full
