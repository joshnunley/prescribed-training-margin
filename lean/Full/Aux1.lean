import Full.Ind
/-! The auxiliary vector given the data: kernel, moments and entropy. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- `F` is integrable with mean at most `B`. -/
def Mb {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (F : Z → ℝ) (B : ℝ) : Prop := Integrable F μ ∧ ∫ z, F z ∂μ ≤ B

namespace Mb
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {F G : Z → ℝ} {B B' : ℝ}

theorem le (h : Mb μ F B) (hB : B ≤ B') : Mb μ F B' := ⟨h.1, h.2.trans hB⟩
theorem add (h : Mb μ F B) (h' : Mb μ G B') : Mb μ (fun z => F z + G z) (B + B') :=
  ⟨h.1.fun_add h'.1, by rw [integral_add h.1 h'.1]; exact add_le_add h.2 h'.2⟩
theorem cmul {a : ℝ} (ha : 0 ≤ a) (h : Mb μ F B) : Mb μ (fun z => a * F z) (a * B) :=
  ⟨h.1.const_mul a, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 ha⟩
theorem const [IsProbabilityMeasure μ] (a : ℝ) : Mb μ (fun _ => a) a := ⟨integrable_const a, by simp⟩
theorem mono (h : Mb μ G B) (mF : AEStronglyMeasurable F μ) (h0 : ∀ᵐ z ∂μ, 0 ≤ F z) (h1 : ∀ᵐ z ∂μ, F z ≤ G z) : Mb μ F B := by
  have i : Integrable F μ := h.1.mono' mF (by filter_upwards [h0, h1] with z a b; rwa [Real.norm_of_nonneg a])
  exact ⟨i, (integral_mono_ae i h.1 h1).trans h.2⟩
theorem sum {ι : Type*} {s : Finset ι} {F : ι → Z → ℝ} {B : ι → ℝ} (h : ∀ i ∈ s, Mb μ (F i) (B i)) : Mb μ (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, B i) :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1, by rw [integral_finsetSum _ fun i hi => (h i hi).1]; exact Finset.sum_le_sum fun i hi => (h i hi).2⟩
theorem map {f : W → Z} {ν : Measure W} (mf : Measurable f) (h : ν.map f = μ) (hF : Mb μ F B) : Mb ν (fun w => F (f w)) B := by
  subst h
  exact ⟨hF.1.comp_measurable mf, by rw [← integral_map mf.aemeasurable hF.1.aestronglyMeasurable]; exact hF.2⟩
theorem of_map {f : W → Z} {ν : Measure W} (mf : Measurable f) (h : ν.map f = μ) (mF : Measurable F) (hF : Mb ν (fun w => F (f w)) B) : Mb μ F B := by
  subst h
  exact ⟨(integrable_map_measure mF.aestronglyMeasurable mf.aemeasurable).mpr hF.1, by rw [integral_map mf.aemeasurable mF.aestronglyMeasurable]; exact hF.2⟩

/-- Means under a kernel. -/
theorem comp [SFinite μ] {κ : Kernel Z W} [IsSFiniteKernel κ] {F : Z × W → ℝ} (mF : Measurable F) (h0 : ∀ q, 0 ≤ F q) {b : Z → ℝ} (hb : Mb μ b B)
    (h : ∀ᵐ z ∂μ, Mb (κ z) (fun w => F (z, w)) (b z)) : Mb (μ ⊗ₘ κ) F B := by
  have i : Integrable F (μ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff mF.aestronglyMeasurable]
    refine ⟨h.mono fun z hz => hz.1, hb.1.mono' (mF.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable (h.mono fun z hz => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (h0 _)]
    exact hz.2
  refine ⟨i, ?_⟩
  have i2 := ((Measure.integrable_compProd_iff mF.aestronglyMeasurable).mp i).2
  simp_rw [Real.norm_of_nonneg (h0 _)] at i2
  rw [Measure.integral_compProd i]
  exact (integral_mono_ae i2 hb.1 (h.mono fun z hz => hz.2)).trans hb.2

/-- Bound by the lower integral. -/
theorem of_lint (mF : Measurable F) (h0 : ∀ z, 0 ≤ F z) (hB : 0 ≤ B) (h : ∫⁻ z, ENNReal.ofReal (F z) ∂μ ≤ ENNReal.ofReal B) : Mb μ F B := by
  have i : Integrable F μ := ⟨mF.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]; exact h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

theorem lint (h0 : ∀ z, 0 ≤ F z) (h : Mb μ F B) : ∫⁻ z, ENNReal.ofReal (F z) ∂μ ≤ ENNReal.ofReal B := by
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal h.2
end Mb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem yl_meas (b R L : ℝ) : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × (E × E) => yl b R (Om L q.1.1 q.1.2) q.2.1 q.2.2 := by
  have m1 : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × (E × E) => Ph b (Om L q.1.1 q.1.2) := (Ph_meas b L).comp measurable_fst
  have m2 : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × (E × E) => qf b (Om L q.1.1 q.1.2) (q.2.2 - q.2.1) := by
    refine Continuous.measurable ?_
    simp only [qf, Om_apply]; fun_prop
  unfold yl
  fun_prop

/-- The law of the auxiliary vector as an image. -/
theorem yl_map {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (μ : E) : ∃ B : E → E, Continuous B ∧
    (∀ ξ, ‖B ξ‖ ≤ b⁻¹ * ‖ξ‖) ∧ (∀ ξ, ‖A (B ξ)‖ ≤ ‖ξ‖) ∧ (∀ ξ, qf b A (B ξ) = ‖ξ‖ ^ 2) ∧ (∀ u, ∃ u', ‖u'‖ ≤ b⁻¹ * ‖u‖ ∧ ∀ ξ, ⟪u, B ξ⟫ = ⟪u', ξ⟫) ∧
    (stdGaussian E).map (fun ξ => μ + R • B ξ) = (stdGaussian E).withDensity fun y => ENNReal.ofReal (Real.exp (yl b R A μ y)) := by
  obtain ⟨B, h1, h2, h3, h4, h5, h6⟩ := yl_law hb hR hA μ
  refine ⟨B, h1, h2, h3, h4, h5, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have m1 : Measurable fun y => ENNReal.ofReal (Real.exp (yl b R A μ y)) := by unfold yl qf; fun_prop
  rw [lintegral_map mF (by fun_prop), ← h6 F mF, lintegral_withDensity_eq_lintegral_mul _ m1 mF]; rfl

/-- **Moments of the auxiliary vector.** -/
theorem yl_mom {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (μ : E) {κ : Measure E}
    (hκ : κ = (stdGaussian E).withDensity fun y => ENNReal.ofReal (Real.exp (yl b R A μ y))) : IsProbabilityMeasure κ ∧
    Mb κ (fun y => ‖y - μ‖ ^ 2) (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) ∧ Mb κ (fun y => ‖A (y - μ)‖ ^ 2) (R ^ 2 * Module.finrank ℝ E) ∧
    (Integrable (fun y => qf b A (y - μ)) κ ∧ ∫ y, qf b A (y - μ) ∂κ = R ^ 2 * Module.finrank ℝ E) ∧
    (∀ u, Mb κ (fun y => ⟪u, y - μ⟫ ^ 2) (R ^ 2 * (b⁻¹ * ‖u‖) ^ 2)) ∧ (∀ u, Mb κ (fun y => ⟪u, y - μ⟫ ^ 4) (R ^ 4 * (b⁻¹ * ‖u‖) ^ 4 * m4)) ∧
    Integrable (fun y => ‖y‖ ^ 2) κ ∧ ∫ y, ‖y‖ ^ 2 ∂κ ≤ 2 * ‖μ‖ ^ 2 + 2 * (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) ∧
    ∫ y, ‖y‖ ^ 2 ∂κ ≤ ‖μ‖ ^ 2 + (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) := by
  obtain ⟨B, h1, h2, h3, h4, h5, h6⟩ := yl_map hb hR hA μ
  rw [← hκ] at h6
  have mT : Measurable fun ξ : E => μ + R • B ξ := by fun_prop
  have pκ : IsProbabilityMeasure κ := by rw [← h6]; exact Measure.isProbabilityMeasure_map mT.aemeasurable
  have hn : Mb (stdGaussian E) (fun ξ => ‖ξ‖ ^ 2) (Module.finrank ℝ E) := ⟨norm_sq_int, norm_sq_mean.le⟩
  have d1 : Mb κ (fun y => ‖y - μ‖ ^ 2) (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) := by
    refine Mb.of_map mT h6 (by fun_prop) ((hn.cmul (a := R ^ 2 * (b⁻¹) ^ 2) (by positivity)).mono (by fun_prop) (Eventually.of_forall fun ξ => sq_nonneg _) (Eventually.of_forall fun ξ => ?_))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, show R ^ 2 * b⁻¹ ^ 2 * ‖ξ‖ ^ 2 = R ^ 2 * (b⁻¹ * ‖ξ‖) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h2 ξ) 2) (by positivity)
  have eq1 (ξ : E) : qf b A (μ + R • B ξ - μ) = R ^ 2 * ‖ξ‖ ^ 2 := by
    rw [add_sub_cancel_left, ← h4 ξ, qf, qf, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]; ring
  have mq : Measurable fun y => qf b A (y - μ) := by unfold qf; fun_prop
  have lin (u : E) : ∃ u', ‖u'‖ ≤ b⁻¹ * ‖u‖ ∧ ∀ ξ, ⟪u, μ + R • B ξ - μ⟫ = R * ⟪u', ξ⟫ := by
    obtain ⟨u', a1, a2⟩ := h5 u
    exact ⟨u', a1, fun ξ => by rw [add_sub_cancel_left, real_inner_smul_right, a2]⟩
  have i1 : Integrable (fun y => ‖y‖ ^ 2) κ := by
    refine ((d1.1.const_mul 2).add (integrable_const (2 * ‖μ‖ ^ 2))).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have := norm_add_le (y - μ) μ
    rw [sub_add_cancel] at this
    nlinarith [norm_nonneg y, norm_nonneg (y - μ), norm_nonneg μ, sq_nonneg (‖y - μ‖ - ‖μ‖)]
  have odd : ∫ y, ⟪y - μ, μ⟫ ∂κ = 0 := by
    obtain ⟨u', -, a2⟩ := lin μ
    rw [← h6, integral_map mT.aemeasurable (by fun_prop)]
    simp_rw [real_inner_comm μ, a2]
    rw [integral_const_mul]
    have : ∫ ξ : E, ⟪u', ξ⟫ ∂(stdGaussian E) = 0 := by
      have := integral_inner (𝕜 := ℝ) (μ := stdGaussian E) (f := fun x : E => x) IsGaussian.integrable_id u'
      rw [this, integral_id_stdGaussian, inner_zero_right]
    rw [this, mul_zero]
  have i2 : Integrable (fun y => ⟪y - μ, μ⟫) κ := by
    refine ((d1.1.add (integrable_const 1)).mul_const ‖μ‖).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖y - μ‖ - 1), norm_nonneg (y - μ)]
  have e2 : ∫ y, ‖y‖ ^ 2 ∂κ ≤ ‖μ‖ ^ 2 + (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) := by
    have : ∀ y : E, ‖y‖ ^ 2 = (‖y - μ‖ ^ 2 + 2 * ⟪y - μ, μ⟫) + ‖μ‖ ^ 2 := fun y => by
      have := norm_add_sq_real (y - μ) μ
      rwa [sub_add_cancel] at this
    rw [integral_congr_ae (Eventually.of_forall this)]
    rw [integral_add (d1.1.fun_add (i2.const_mul 2)) (integrable_const _), integral_add d1.1 (i2.const_mul 2), integral_const_mul, odd, integral_const, probReal_univ, one_smul]
    linarith [d1.2]
  refine ⟨pκ, d1, ?_, ⟨?_, ?_⟩, fun u => ?_, fun u => ?_, i1, e2.trans (by nlinarith [sq_nonneg ‖μ‖, (integral_nonneg fun y => sq_nonneg _ : 0 ≤ ∫ y, ‖y - μ‖ ^ 2 ∂κ).trans d1.2]), e2⟩
  · refine Mb.of_map mT h6 (by fun_prop) ((hn.cmul (a := R ^ 2) (by positivity)).mono (by fun_prop) (Eventually.of_forall fun ξ => sq_nonneg _) (Eventually.of_forall fun ξ => ?_))
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h3 ξ) 2) (by positivity)
  · rw [← h6, integrable_map_measure mq.aestronglyMeasurable mT.aemeasurable]
    exact (norm_sq_int.const_mul (R ^ 2)).congr (Eventually.of_forall fun ξ => (eq1 ξ).symm)
  · rw [← h6, integral_map mT.aemeasurable mq.aestronglyMeasurable]
    simp_rw [eq1]
    rw [integral_const_mul, norm_sq_mean]
  · obtain ⟨u', a1, a2⟩ := lin u
    refine Mb.of_map mT h6 (by fun_prop) ?_
    simp_rw [a2, mul_pow]
    refine Mb.cmul (sq_nonneg R) ?_
    have : ∀ ξ : E, ⟪u', ξ⟫ ^ 2 = ⟪ξ, u'⟫ * ⟪ξ, u'⟫ := fun ξ => by rw [real_inner_comm]; ring
    simp_rw [this]
    refine ⟨inner_sq_int _ _, ?_⟩
    rw [inner_cov, real_inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a1 2
  · obtain ⟨u', a1, a2⟩ := lin u
    refine Mb.of_map mT h6 (by fun_prop) ?_
    have e3 (ξ : E) : ⟪u, μ + R • B ξ - μ⟫ ^ 4 = R ^ 4 * ⟪u', ξ⟫ ^ 4 := by rw [a2, mul_pow]
    simp_rw [e3]
    rw [mul_assoc]
    refine Mb.cmul (by positivity) ⟨(lin_four u').1, ?_⟩
    rw [(lin_four u').2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) a1 4) m4_nn

/-- **Entropy of the auxiliary vector.** -/
theorem yl_ent {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (μ : E) {κ : Measure E}
    (hκ : κ = (stdGaussian E).withDensity fun y => ENNReal.ofReal (Real.exp (yl b R A μ y))) : Integrable (yl b R A μ) κ ∧
    ∫ y, yl b R A μ y ∂κ ≤ Ph b A - Module.finrank ℝ E * Real.log R + (‖μ‖ ^ 2 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) / 2 - Module.finrank ℝ E / 2 := by
  obtain ⟨pκ, -, -, ⟨i1, e1⟩, -, -, i2, -, e2⟩ := yl_mom hb hR hA μ hκ
  have i3 : Integrable (fun y => qf b A (y - μ) / (2 * R ^ 2)) κ := i1.div_const _
  have i4 : Integrable (fun y : E => ‖y‖ ^ 2 / 2) κ := i2.div_const _
  have i5 : Integrable (fun y : E => Ph b A - Module.finrank ℝ E * Real.log R + ‖y‖ ^ 2 / 2) κ := (integrable_const _).add i4
  refine ⟨i5.sub i3, ?_⟩
  unfold yl
  rw [integral_sub i5 i3, integral_add (integrable_const _) i4, integral_const, probReal_univ, one_smul, integral_div, integral_div, e1]
  have : R ^ 2 * (Module.finrank ℝ E : ℝ) / (2 * R ^ 2) = Module.finrank ℝ E / 2 := by field_simp
  rw [this]; linarith

end Full
