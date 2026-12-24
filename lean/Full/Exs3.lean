import Full.Exs2
/-! **Two spherical Gaussian classes** with means `±μ v`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {μ : ℝ} {d : ℕ}

/-- Density of `N(μ, 1)` with respect to `N(0, 1)`. -/
def locf (μ x : ℝ) : ℝ := Real.exp (μ * x - μ ^ 2 / 2)

/-- Law of `(U, Y)` for a fair sign `Y` and `U = Y μ v + Z`. -/
def gcl (μ : ℝ) (v : Ed d) : Measure (Ed d × Bool) := ((stdGaussian (Ed d)).prod coin).map fun q => ((sgy q.2 * μ) • v + q.1, q.2)

theorem locf_int (μ : ℝ) {F : ℝ → ℝ} (mF : Measurable F) : ∫ x, F x * locf μ x ∂g1 = ∫ x, F (x + μ) ∂g1 := by
  rw [g1_shift mF μ]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

theorem locf_cls (hμ : 0 < μ) : Cls (locf μ) where
  mono x y h := Real.exp_le_exp.mpr (by nlinarith)
  nc := ⟨0, 1, fun h => by have := Real.exp_injective h; linarith⟩
  nn x := (Real.exp_pos _).le
  one := by
    have := locf_int μ (F := fun _ => 1) measurable_const
    simpa using this
  ent := by
    have i (a : ℝ) : Integrable (fun x => Real.exp (a * x)) g1 := g1_exp_int a
    have i1 : Integrable (fun x => locf μ x) g1 := by
      refine ((i μ).mul_const (Real.exp (-(μ ^ 2 / 2)))).congr (Eventually.of_forall fun x => ?_)
      simp only [locf]
      rw [← Real.exp_add]; congr 1
    have i2 : Integrable (fun x => x * locf μ x) g1 := by
      refine (((i (μ + 1)).add (i (μ - 1))).mul_const (Real.exp (-(μ ^ 2 / 2)))).mono' (by unfold locf; fun_prop) (Eventually.of_forall fun x => ?_)
      have e1 : Real.exp ((μ + 1) * x) = Real.exp (μ * x) * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp ((μ - 1) * x) = Real.exp (μ * x) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
      have e3 : locf μ x = Real.exp (μ * x) * Real.exp (-(μ ^ 2 / 2)) := by unfold locf; rw [← Real.exp_add]; congr 1
      have b : |x| ≤ Real.exp x + Real.exp (-x) := by
        refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x), Real.exp_pos x, Real.exp_pos (-x)]
      simp only [Pi.add_apply]
      rw [e1, e2, e3, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (μ * x) * Real.exp (-(μ ^ 2 / 2)))]
      have := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ Real.exp (μ * x) * Real.exp (-(μ ^ 2 / 2)))
      linarith
    refine (((i2.const_mul μ).sub (i1.const_mul (μ ^ 2 / 2))).add ((integrable_const 1).sub i1)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, klFun]
    rw [show Real.log (locf μ x) = μ * x - μ ^ 2 / 2 from Real.log_exp _]; ring
  sq := by
    rw [locf_int μ (F := fun x => x ^ 2) (by fun_prop)]
    have i2 : Integrable (fun x : ℝ => x ^ 2) g1 := g1_ml2.integrable_sq
    have i1 : Integrable (fun x : ℝ => x) g1 := g1_id_int
    have v := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at v
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at v
    have e : ∫ x, (x + μ) ^ 2 ∂g1 = ∫ x, (x ^ 2 + (2 * μ * x + μ ^ 2)) ∂g1 := integral_congr_ae (Eventually.of_forall fun x => by ring)
    have m : ∫ x, x ∂g1 = 0 := integral_id_gaussianReal
    have i3 : Integrable (fun x : ℝ => 2 * μ * x) g1 := i1.const_mul _
    have i4 : Integrable (fun x : ℝ => 2 * μ * x + μ ^ 2) g1 := i3.add (integrable_const _)
    rw [e, integral_add i2 i4, integral_add i3 (integrable_const _), integral_const_mul, m, integral_const]
    have v : ∫ x, x ^ 2 ∂g1 = 1 := v
    rw [v]
    simp
    positivity
  inf c _ h := by
    have m : Measurable fun x => ENNReal.ofReal (locf μ x) := by unfold locf; fun_prop
    rw [ae_withDensity_iff m, ae_iff] at h
    refine (g1_Iio c).ne' (measure_mono_null (fun x hx => ?_) h)
    change ¬ (ENNReal.ofReal (locf μ x) ≠ 0 → c ≤ x)
    exact fun hh => absurd (hh (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (not_le.mpr hx)

/-- `G ~ N(μ, 1)`. -/
theorem locf_mlw (μ : ℝ) : mlw (locf μ) = gaussianReal μ 1 := by
  have m : Measurable fun x => ENNReal.ofReal (locf μ x) := by unfold locf; fun_prop
  have e : g1.map (fun x => x + μ) = gaussianReal μ 1 := by rw [g1, gaussianReal_map_add_const, zero_add]
  rw [← e]
  refine Measure.ext fun s hs => ?_
  have := shift_lintegral (E := ℝ) μ (f := s.indicator fun _ => 1) (measurable_const.indicator hs)
  rw [std_real] at this
  have ms : MeasurableSet ((fun x : ℝ => x + μ) ⁻¹' s) := (by fun_prop : Measurable fun x : ℝ => x + μ) hs
  rw [Measure.map_apply (by fun_prop) hs, mlw, withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one ms]
  refine Eq.trans ?_ this.symm
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx, locf, mul_comm]
  · simp [hx]

/-- **Two Gaussian classes**: the labelled model with density `locf μ` is the model with means `±μ v` and identity covariance. -/
theorem locf_law (hμ : 0 < μ) {v : Ed d} (hv : ‖v‖ = 1) : obv (locf μ) v = gcl μ v := by
  have ms := sgy_meas
  have R : (rowLaw dU (U1 (locf μ)) v).map Prod.snd = (stdGaussian (Ed d)).map fun x => x + μ • v := by
    rw [(locf_cls hμ).row_dens hv]
    refine Measure.ext fun s hs => ?_
    have := shift_lintegral (μ • v) (f := s.indicator fun _ => 1) (measurable_const.indicator hs)
    have ms : MeasurableSet ((fun x : Ed d => x + μ • v) ⁻¹' s) := (by fun_prop : Measurable fun x : Ed d => x + μ • v) hs
    rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator_one ms]
    refine Eq.trans ?_ this.symm
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s
    · simp [hx, locf, norm_smul, hv, inner_smul_right]
    · simp [hx]
  have m : Measurable fun q : Ed d × Bool => ((sgy q.2 * μ) • v + q.1, q.2) := by fun_prop
  rw [(locf_cls hμ).obv_two, R, gcl, coin, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul, Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_map m (by fun_prop), Measure.map_map m (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  · congr 1; funext x; simp [sgy, add_comm]
  · conv_rhs => rw [← std_neg (E := Ed d), Measure.map_map (by fun_prop) (by fun_prop)]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp [sgy, add_comm]
end Full

#print axioms Full.locf_cls
#print axioms Full.locf_law
