import Full.Fb8
/-! **Fourier formulas** for a Gaussian mixture and its two derivatives. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M : Measure ℝ} [IsProbabilityMeasure M] {q x : ℝ}

theorem cg0 (u : ℝ) : ∫ z, Real.cos (z * u) ∂g1 = Real.exp (-(u ^ 2) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) u
  rw [charFun_apply_real] at h
  have i : Integrable (fun z : ℝ => Complex.exp (u * z * Complex.I)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_eq_complex_re, ← integral_re i] at h2
  have e1 (z : ℝ) : RCLike.re (Complex.exp (u * z * Complex.I)) = Real.cos (z * u) := by
    rw [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]
  simp only [e1] at h2
  rw [show g1 = gaussianReal 0 1 from rfl, h2, RCLike.re_eq_complex_re]
  have e2 : (u * ((0:ℝ):ℂ) * Complex.I - ((1:ℝ≥0) : ℝ) * u ^ 2 / 2 : ℂ) = ((-(u ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, Complex.exp_ofReal_re]

theorem cos_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (mF : Measurable F) : Integrable (fun z => Real.cos (F z)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => Real.abs_cos_le_one _)
theorem sin_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (mF : Measurable F) : Integrable (fun z => Real.sin (F z)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => Real.abs_sin_le_one _)

theorem cg1 (u : ℝ) : ∫ z, z * Real.sin (z * u) ∂g1 = u * Real.exp (-(u ^ 2) / 2) := by
  have d (z : ℝ) : HasDerivAt (fun z => Real.sin (z * u)) (u * Real.cos (z * u)) z := by
    have h : HasDerivAt (fun z : ℝ => z * u) (1 * u) z := (hasDerivAt_id z).mul_const u
    exact h.sin.congr_deriv (by ring)
  have i := g1_id_int.mul_bdd (c := 1) (g := fun z => Real.sin (z * u)) (by fun_prop) (Eventually.of_forall fun z => Real.abs_sin_le_one _)
  rw [stein d (sin_int (by fun_prop)) ((cos_int (by fun_prop)).const_mul u) i, integral_const_mul, cg0]

theorem cg2 (u : ℝ) : ∫ z, z ^ 2 * Real.cos (z * u) ∂g1 = (1 - u ^ 2) * Real.exp (-(u ^ 2) / 2) := by
  have d (z : ℝ) : HasDerivAt (fun z => z * Real.cos (z * u)) (Real.cos (z * u) - u * (z * Real.sin (z * u))) z := by
    have h : HasDerivAt (fun z : ℝ => z * u) (1 * u) z := (hasDerivAt_id z).mul_const u
    have h1 : HasDerivAt (fun z : ℝ => z) 1 z := hasDerivAt_id z
    exact (h1.mul h.cos).congr_deriv (by ring)
  have i1 : Integrable (fun z => z * Real.cos (z * u)) g1 := g1_id_int.mul_bdd (c := 1) (g := fun z => Real.cos (z * u)) (by fun_prop) (Eventually.of_forall fun z => Real.abs_cos_le_one _)
  have i2 : Integrable (fun z => z * Real.sin (z * u)) g1 := g1_id_int.mul_bdd (c := 1) (g := fun z => Real.sin (z * u)) (by fun_prop) (Eventually.of_forall fun z => Real.abs_sin_le_one _)
  have i3 : Integrable (fun z => z ^ 2 * Real.cos (z * u)) g1 := g1_sq_int.mul_bdd (c := 1) (g := fun z => Real.cos (z * u)) (by fun_prop) (Eventually.of_forall fun z => Real.abs_cos_le_one _)
  have h := stein d i1 ((cos_int (by fun_prop)).sub (i2.const_mul u)) (i3.congr (Eventually.of_forall fun z => by ring))
  rw [integral_sub (cos_int (by fun_prop)) (i2.const_mul u), integral_const_mul, cg0, cg1] at h
  have e : ∫ z, z ^ 2 * Real.cos (z * u) ∂g1 = ∫ z, z * (z * Real.cos (z * u)) ∂g1 := integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e, h]; ring

/-- Gaussian weights with parameter `q` and the normal law. -/
theorem gvol (hq : 0 < q) (F : ℝ → ℝ) : ∫ t, Real.exp (-(q * t ^ 2) / 2) * F t = √(2 * Real.pi / q) * ∫ z, F (z / √q) ∂g1 := by
  have sq := Real.sqrt_pos.mpr hq
  rw [g1_vol]
  have h := Measure.integral_comp_mul_left (fun z => ph z * F (z / √q)) √q
  have e (t : ℝ) : ph (√q * t) * F (√q * t / √q) = (√(2 * Real.pi))⁻¹ * (Real.exp (-(q * t ^ 2) / 2) * F t) := by
    rw [mul_div_cancel_left₀ _ sq.ne', ph, gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero, mul_pow, Real.sq_sqrt hq.le]; ring
  simp only [e] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.mpr sq), smul_eq_mul] at h
  have p := Real.sqrt_pos.mpr (show 0 < 2 * Real.pi by positivity)
  rw [Real.sqrt_div (by positivity)]
  have h2 := congrArg (√(2 * Real.pi) * ·) h
  simp only [mul_inv_cancel_left₀ p.ne'] at h2
  rw [h2]; ring

theorem hk0 (hq : 0 < q) (u : ℝ) : ∫ t, Real.exp (-(q * t ^ 2) / 2) * Real.cos (t * u) = √(2 * Real.pi / q) * gex q u := by
  rw [gvol hq]; congr 1
  have e (z : ℝ) : z / √q * u = z * (u / √q) := by ring
  simp only [e]
  rw [cg0, gex, div_pow, Real.sq_sqrt hq.le]; congr 1; field_simp

theorem hk1 (hq : 0 < q) (u : ℝ) : ∫ t, Real.exp (-(q * t ^ 2) / 2) * -(t * Real.sin (t * u)) = √(2 * Real.pi / q) * (-(u / q) * gex q u) := by
  rw [gvol hq]; congr 1
  have e (z : ℝ) : -(z / √q * Real.sin (z / √q * u)) = -(√q)⁻¹ * (z * Real.sin (z * (u / √q))) := by
    rw [show z / √q * u = z * (u / √q) by ring]; ring
  simp only [e]
  rw [integral_const_mul, cg1, gex, div_pow, Real.sq_sqrt hq.le]
  have e2 : -(u ^ 2 / q) / 2 = -(u ^ 2) / (2 * q) := by field_simp
  have e3 : (√q)⁻¹ * (u / √q) = u / q := by rw [inv_mul_eq_div, div_div, Real.mul_self_sqrt hq.le]
  rw [e2, ← mul_assoc, neg_mul, e3]

theorem hk2 (hq : 0 < q) (u : ℝ) : ∫ t, Real.exp (-(q * t ^ 2) / 2) * -(t ^ 2 * Real.cos (t * u)) = √(2 * Real.pi / q) * (((u / q) ^ 2 - 1 / q) * gex q u) := by
  rw [gvol hq]; congr 1
  have e (z : ℝ) : -((z / √q) ^ 2 * Real.cos (z / √q * u)) = -q⁻¹ * (z ^ 2 * Real.cos (z * (u / √q))) := by
    rw [show z / √q * u = z * (u / √q) by ring, div_pow, Real.sq_sqrt hq.le]; ring
  simp only [e]
  rw [integral_const_mul, cg2, gex, div_pow, Real.sq_sqrt hq.le]
  have e2 : -(u ^ 2 / q) / 2 = -(u ^ 2) / (2 * q) := by field_simp
  rw [e2, ← mul_assoc]; congr 1; field_simp; ring
end Full
