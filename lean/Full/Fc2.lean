import Full.Fc1
/-! **The mixture and its two derivatives as integrals of its transform.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M : Measure ℝ} [IsProbabilityMeasure M] {q x : ℝ}

/-- `exp (i t x)`. -/
def eit (x t : ℝ) : ℂ := Complex.exp ((t * x : ℝ) * Complex.I)
/-- The transform of the mixture. -/
def mft (M : Measure ℝ) (q t : ℝ) : ℂ := Real.exp (-(q * t ^ 2) / 2) • ∫ a, eit a t ∂M
/-- The Gaussian weight. -/
def gwt (q t : ℝ) : ℝ := Real.exp (-(q * t ^ 2) / 2)
/-- `(i t)^j exp (i t x)` for `j = 0, 1, 2`. -/
def ejt (j : Fin 3) (x t : ℝ) : ℂ := (Complex.I * t) ^ (j : ℕ) * eit x t
/-- Their real parts. -/
def rjj (j : Fin 3) (t u : ℝ) : ℝ := ![Real.cos (t * u), -(t * Real.sin (t * u)), -(t ^ 2 * Real.cos (t * u))] j
def zmj (j : Fin 3) (M : Measure ℝ) (q x : ℝ) : ℝ := ![zm0 M q x, zm1 M q x, zm2 M q x] j

theorem eit_norm (x t : ℝ) : ‖eit x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem eit_cont : Continuous fun p : ℝ × ℝ => eit p.1 p.2 := by unfold eit; fun_prop
theorem eit_int (t : ℝ) : Integrable (fun a => eit a t) M :=
  Integrable.of_bound (by have := eit_cont; exact (this.comp (by fun_prop : Continuous fun a : ℝ => (a, t))).aestronglyMeasurable) 1 (Eventually.of_forall fun a => (eit_norm a t).le)
theorem gwt_pos (q t : ℝ) : 0 < gwt q t := Real.exp_pos _
theorem gwt_cont (q : ℝ) : Continuous (gwt q) := by unfold gwt; fun_prop
theorem mft_eq (M : Measure ℝ) (q t : ℝ) : mft M q t = gwt q t • ∫ a, eit a t ∂M := rfl

theorem mft_norm (M : Measure ℝ) [IsProbabilityMeasure M] (q t : ℝ) : ‖mft M q t‖ ≤ gwt q t := by
  rw [mft_eq, norm_smul, Real.norm_of_nonneg (gwt_pos q t).le]
  refine mul_le_of_le_one_right (gwt_pos q t).le ((norm_integral_le_integral_norm _).trans ?_)
  simp only [eit_norm]; simp

theorem mft_meas (M : Measure ℝ) [IsProbabilityMeasure M] (q : ℝ) : Measurable (mft M q) := by
  have h : StronglyMeasurable fun t => ∫ a, eit a t ∂M := by
    have : StronglyMeasurable (Function.uncurry fun t a : ℝ => eit a t) := (eit_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1))).stronglyMeasurable
    exact this.integral_prod_right
  exact (gwt_cont q).measurable.smul h.measurable

/-- The real inner product with a shifted exponential. -/
theorem inner_ejt (j : Fin 3) (a x t : ℝ) : ⟪eit a t, ejt j x t⟫ = rjj j t (x - a) := by
  have e : ⟪eit a t, ejt j x t⟫ = ((Complex.I * t) ^ (j : ℕ) * eit (x - a) t).re := by
    rw [Complex.inner, ejt]
    congr 1
    have : (starRingEnd ℂ) (eit a t) = Complex.exp (-((t * a : ℝ) * Complex.I)) := by
      rw [eit, ← Complex.exp_conj]; congr 1; simp
    rw [this, mul_assoc, eit, eit, ← Complex.exp_add]
    congr 2; push_cast; ring
  have re := Complex.exp_ofReal_mul_I_re (t * (x - a))
  have im := Complex.exp_ofReal_mul_I_im (t * (x - a))
  rw [e, eit]
  set z := Complex.exp ((t * (x - a) : ℝ) * Complex.I)
  fin_cases j
  · change ((Complex.I * t) ^ 0 * z).re = Real.cos _
    rw [pow_zero, one_mul, re]
  · change ((Complex.I * t) ^ 1 * z).re = -(t * Real.sin _)
    rw [pow_one, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, im]
  · change ((Complex.I * t) ^ 2 * z).re = -(t ^ 2 * Real.cos _)
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_mul, Complex.neg_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, re]

theorem rjj_abs (j : Fin 3) (t u : ℝ) : |rjj j t u| ≤ 1 + t ^ 2 := by
  have c := Real.abs_cos_le_one (t * u)
  have s := Real.abs_sin_le_one (t * u)
  have t1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  fin_cases j
  · change |Real.cos _| ≤ _; nlinarith [sq_nonneg t]
  · change |-(t * _)| ≤ _; rw [abs_neg, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) s).trans t1
  · change |-(t ^ 2 * _)| ≤ _; rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]; nlinarith [mul_le_of_le_one_right (sq_nonneg t) c]

theorem rjj_meas (j : Fin 3) (x : ℝ) : Measurable fun p : ℝ × ℝ => rjj j p.1 (x - p.2) := by
  fin_cases j
  · change Measurable fun p : ℝ × ℝ => Real.cos (p.1 * (x - p.2)); fun_prop
  · change Measurable fun p : ℝ × ℝ => -(p.1 * Real.sin (p.1 * (x - p.2))); fun_prop
  · change Measurable fun p : ℝ × ℝ => -(p.1 ^ 2 * Real.cos (p.1 * (x - p.2))); fun_prop

theorem hkj (hq : 0 < q) (j : Fin 3) (u : ℝ) : ∫ t, gwt q t * rjj j t u = √(2 * Real.pi / q) * ![gex q u, -(u / q) * gex q u, ((u / q) ^ 2 - 1 / q) * gex q u] j := by
  fin_cases j
  · exact hk0 hq u
  · exact hk1 hq u
  · exact hk2 hq u

/-- The weight `(1 + t²) exp (- q t² / 2)` is integrable. -/
theorem gwt_int (hq : 0 < q) : Integrable fun t => (1 + t ^ 2) * gwt q t := by
  have h1 := integrable_exp_neg_mul_sq (half_pos hq)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (half_pos hq) (s := 2) (by norm_num)
  refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
  have e : -(q / 2) * t ^ 2 = -(q * t ^ 2) / 2 := by ring
  simp only [Pi.add_apply, Real.rpow_two, e, gwt]; ring

/-- **The inversion formula.** -/
theorem zmj_eq (hq : 0 < q) (j : Fin 3) (x : ℝ) : √(2 * Real.pi / q) * zmj j M q x = ∫ t, ⟪mft M q t, ejt j x t⟫ := by
  have e1 (t : ℝ) : ⟪mft M q t, ejt j x t⟫ = ∫ a, gwt q t * rjj j t (x - a) ∂M := by
    rw [mft_eq, real_inner_smul_left, real_inner_comm, ← integral_inner (eit_int t), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    beta_reduce
    rw [real_inner_comm, inner_ejt]
  have mF : Measurable fun p : ℝ × ℝ => gwt q p.1 * rjj j p.1 (x - p.2) := ((gwt_cont q).measurable.comp measurable_fst).mul (rjj_meas j x)
  have iF : Integrable (fun p : ℝ × ℝ => gwt q p.1 * rjj j p.1 (x - p.2)) (volume.prod M) := by
    refine ((gwt_int hq).comp_fst M).mono' mF.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gwt_pos _ _), mul_comm (1 + p.1 ^ 2)]
    exact mul_le_mul_of_nonneg_left (rjj_abs j _ _) (gwt_pos _ _).le
  simp only [e1]
  rw [integral_integral_swap iF]
  simp only [hkj hq]
  rw [integral_const_mul]
  congr 1
  fin_cases j <;> rfl

theorem ejt_norm (j : Fin 3) (x t : ℝ) : ‖ejt j x t‖ ≤ 1 + t ^ 2 := by
  have t1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  rw [ejt, norm_mul, eit_norm, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  fin_cases j
  · simp [sq_nonneg]
  · simpa using t1
  · simp
theorem ejt_meas (j : Fin 3) (x : ℝ) : Measurable (ejt j x) := by
  have := eit_cont.comp (by fun_prop : Continuous fun t : ℝ => (x, t))
  have h : Continuous (eit x) := this
  unfold ejt; fun_prop
end Full
