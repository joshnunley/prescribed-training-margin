import Full.Fc5
/-! **Sampling**: the transform of an empirical law is close to the transform of the law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ] {n : ℕ}

theorem avr_var {X : T → ℝ} (mX : Measurable X) (b : ∀ s, |X s| ≤ 1) (hn : 0 < n) : ∫ ω, (avr X ω - ∫ s, X s ∂μ) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤ 1 / n := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have L2 : MemLp X 2 μ := MemLp.of_bound mX.aestronglyMeasurable 1 (Eventually.of_forall b)
  have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => X) fun _ => L2
  have mY : Measurable (∑ i, fun ω : Fin n → T => X (ω i)) := by
    rw [Finset.sum_fn]; exact Finset.measurable_fun_sum _ fun i _ => mX.comp (measurable_pi_apply i)
  have ev (i : Fin n) : ∫ ω : Fin n → T, X (ω i) ∂(Measure.pi fun _ : Fin n => μ) = ∫ s, X s ∂μ :=
    (mpint (measurePreserving_eval (fun _ : Fin n => μ) i) mX).2
  have iX (i : Fin n) : Integrable (fun ω : Fin n → T => X (ω i)) (Measure.pi fun _ : Fin n => μ) := Integrable.of_bound (mX.comp (measurable_pi_apply i)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => b _)
  have eY : ∫ ω, (∑ i, fun ω : Fin n → T => X (ω i)) ω ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ s, X s ∂μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => iX i]
    simp only [ev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have v1 : Var[X; μ] ≤ 1 := by
    refine (variance_le_expectation_sq mX.aestronglyMeasurable).trans ?_
    refine (integral_mono_of_nonneg (g := fun _ => (1:ℝ)) (Eventually.of_forall fun s => sq_nonneg _) (integrable_const _) (Eventually.of_forall fun s => ?_)).trans (by simp)
    exact (sq_abs (X s)).symm.trans_le (pow_le_one₀ (abs_nonneg _) (b s))
  rw [variance_eq_integral mY.aemeasurable, eY] at h
  have e (ω : Fin n → T) : (avr X ω - ∫ s, X s ∂μ) ^ 2 = ((n:ℝ) ^ 2)⁻¹ * ((∑ i, fun ω : Fin n → T => X (ω i)) ω - n * ∫ s, X s ∂μ) ^ 2 := by
    rw [avr, Finset.sum_apply]; field_simp
  simp only [e]
  rw [integral_const_mul, h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ ((n:ℝ) ^ 2)⁻¹ * (n * 1) := by gcongr
    _ = 1 / n := by field_simp

theorem cx_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem gwt_zero (t : ℝ) : gwt 0 t = 1 := by unfold gwt; simp

/-- **Mean squared distance** between the empirical law and the law. -/
theorem emt_smp {B : T → ℝ} (mB : Measurable B) (hn : 0 < n) : ∫ ω, ‖Lf (emt fun i => B (ω i)) - Lf (mft (μ.map B) 0)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤ 2 / n := by
  have pB := Measure.isProbabilityMeasure_map (μ := μ) mB.aemeasurable
  have e1 (ω : Fin n → T) : ‖Lf (emt fun i => B (ω i)) - Lf (mft (μ.map B) 0)‖ ^ 2 = ∫ t, ((avr (fun s => Real.cos (t * B s)) ω - ∫ s, Real.cos (t * B s) ∂μ) ^ 2 + (avr (fun s => Real.sin (t * B s)) ω - ∫ s, Real.sin (t * B s) ∂μ) ^ 2) ∂muh := by
    rw [Lf_dist (emt_L2 _) (mft_L2 _ le_rfl)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have a1 : mft (μ.map B) 0 t = ∫ s, eit (B s) t ∂μ := by
      rw [mft_eq, gwt_zero, one_smul]
      exact integral_map mB.aemeasurable (eit_cont.comp (by fun_prop : Continuous fun a : ℝ => (a, t))).aestronglyMeasurable
    have ie : Integrable (fun s => eit (B s) t) μ := Integrable.of_bound (eit_cont.measurable.comp (mB.prodMk measurable_const)).aestronglyMeasurable 1 (Eventually.of_forall fun a => (eit_norm _ _).le)
    have re1 : (∫ s, eit (B s) t ∂μ).re = ∫ s, Real.cos (t * B s) ∂μ := by
      have := integral_re ie
      simp only [RCLike.re_eq_complex_re] at this
      rw [← this]; exact integral_congr_ae (Eventually.of_forall fun s => Complex.exp_ofReal_mul_I_re _)
    have im1 : (∫ s, eit (B s) t ∂μ).im = ∫ s, Real.sin (t * B s) ∂μ := by
      have := integral_im ie
      simp only [RCLike.im_eq_complex_im] at this
      rw [← this]; exact integral_congr_ae (Eventually.of_forall fun s => Complex.exp_ofReal_mul_I_im _)
    have re2 : (emt (fun i => B (ω i)) t).re = avr (fun s => Real.cos (t * B s)) ω := by
      rw [emt, Complex.re_sum, avr, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ptf, gwt_zero, one_smul, Complex.real_smul, Complex.re_ofReal_mul, inv_mul_eq_div]
      exact congrArg (· / (n:ℝ)) (Complex.exp_ofReal_mul_I_re _)
    have im2 : (emt (fun i => B (ω i)) t).im = avr (fun s => Real.sin (t * B s)) ω := by
      rw [emt, Complex.im_sum, avr, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ptf, gwt_zero, one_smul, Complex.real_smul, Complex.im_ofReal_mul, inv_mul_eq_div]
      exact congrArg (· / (n:ℝ)) (Complex.exp_ofReal_mul_I_im _)
    beta_reduce
    rw [cx_sq, Complex.sub_re, Complex.sub_im, a1, re1, im1, re2, im2]
  simp only [e1]
  have ma {g : ℝ → ℝ} (mg : Measurable g) : Measurable fun p : (Fin n → T) × ℝ => (avr (fun s => g (p.2 * B s)) p.1 - ∫ s, g (p.2 * B s) ∂μ) ^ 2 := by
    have h1 : Measurable fun p : (Fin n → T) × ℝ => avr (fun s => g (p.2 * B s)) p.1 := by
      unfold avr
      refine (Finset.measurable_fun_sum _ fun i _ => mg.comp (measurable_snd.mul (mB.comp ((measurable_pi_apply i).comp measurable_fst)))).div_const _
    have h2 : StronglyMeasurable fun t : ℝ => ∫ s, g (t * B s) ∂μ := (mg.comp (measurable_fst.mul (mB.comp measurable_snd))).stronglyMeasurable.integral_prod_right'
    exact (h1.sub (h2.measurable.comp measurable_snd)).pow_const 2
  have bd {g : ℝ → ℝ} (bg : ∀ u, |g u| ≤ 1) (ω : Fin n → T) (t : ℝ) : ‖(avr (fun s => g (t * B s)) ω - ∫ s, g (t * B s) ∂μ) ^ 2‖ ≤ 4 := by
    have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have a1 : |avr (fun s => g (t * B s)) ω| ≤ 1 := by
      rw [avr, abs_div, abs_of_pos np, div_le_one np]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => bg _).trans (by simp))
    have a2 : |∫ s, g (t * B s) ∂μ| ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => g (t * B s)) (C := 1) (Eventually.of_forall fun s => bg _)
      simpa using h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    obtain ⟨_, _⟩ := abs_le.mp a1
    obtain ⟨_, _⟩ := abs_le.mp a2
    nlinarith
  have ic : Integrable (fun p : (Fin n → T) × ℝ => (avr (fun s => Real.cos (p.2 * B s)) p.1 - ∫ s, Real.cos (p.2 * B s) ∂μ) ^ 2) ((Measure.pi fun _ : Fin n => μ).prod muh) :=
    Integrable.of_bound (ma Real.measurable_cos).aestronglyMeasurable 4 (Eventually.of_forall fun p => bd Real.abs_cos_le_one _ _)
  have is : Integrable (fun p : (Fin n → T) × ℝ => (avr (fun s => Real.sin (p.2 * B s)) p.1 - ∫ s, Real.sin (p.2 * B s) ∂μ) ^ 2) ((Measure.pi fun _ : Fin n => μ).prod muh) :=
    Integrable.of_bound (ma Real.measurable_sin).aestronglyMeasurable 4 (Eventually.of_forall fun p => bd Real.abs_sin_le_one _ _)
  rw [integral_integral_swap (ic.add is)]
  have st (t : ℝ) {g : ℝ → ℝ} (mg : Measurable g) (bg : ∀ u, |g u| ≤ 1) : Integrable (fun ω : Fin n → T => (avr (fun s => g (t * B s)) ω - ∫ s, g (t * B s) ∂μ) ^ 2) (Measure.pi fun _ : Fin n => μ) :=
    Integrable.of_bound ((ma mg).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 4 (Eventually.of_forall fun ω => bd bg ω t)
  refine (integral_mono_of_nonneg (g := fun _ => 2 / (n:ℝ)) (Eventually.of_forall fun t => integral_nonneg fun ω => by positivity) (integrable_const _) (Eventually.of_forall fun t => ?_)).trans (by simp)
  beta_reduce
  rw [integral_add (st t Real.measurable_cos Real.abs_cos_le_one) (st t Real.measurable_sin Real.abs_sin_le_one)]
  refine (add_le_add (avr_var (by fun_prop) (fun s => Real.abs_cos_le_one _) hn) (avr_var (by fun_prop) (fun s => Real.abs_sin_le_one _) hn)).trans_eq (by ring)

theorem emt_smp_int {B : T → ℝ} (mB : Measurable B) (n : ℕ) : Integrable (fun ω : Fin n → T => ‖Lf (emt fun i => B (ω i)) - Lf (mft (μ.map B) 0)‖ ^ 2) (Measure.pi fun _ : Fin n => μ) := by
  have pB := Measure.isProbabilityMeasure_map (μ := μ) mB.aemeasurable
  have e1 (ω : Fin n → T) : ‖Lf (emt fun i => B (ω i)) - Lf (mft (μ.map B) 0)‖ ^ 2 = ∫ t, ‖emt (fun i => B (ω i)) t - mft (μ.map B) 0 t‖ ^ 2 ∂muh := Lf_dist (emt_L2 _) (mft_L2 _ le_rfl)
  simp only [e1]
  have m1 : Measurable fun p : (Fin n → T) × ℝ => ‖emt (fun i => B (p.1 i)) p.2 - mft (μ.map B) 0 p.2‖ ^ 2 := by
    have h1 : Measurable fun p : (Fin n → T) × ℝ => emt (fun i => B (p.1 i)) p.2 := by
      unfold emt
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      have h2 : Measurable fun p : (Fin n → T) × ℝ => (B (p.1 i), p.2) := (mB.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
      have h3 : Measurable fun p : (Fin n → T) × ℝ => ptf 0 (B (p.1 i)) p.2 := ((gwt_cont 0).measurable.comp measurable_snd).smul (eit_cont.measurable.comp h2)
      exact h3.const_smul (n:ℝ)⁻¹
    exact ((h1.sub ((mft_meas _ 0).comp measurable_snd)).norm).pow_const 2
  have b2 (y : Fin n → ℝ) (t : ℝ) : ‖emt y t - mft (μ.map B) 0 t‖ ^ 2 ≤ 4 := by
    have h1 : ‖emt y t‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (?_ : ∑ _i : Fin n, (n:ℝ)⁻¹ ≤ 1))
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) (ptf_norm le_rfl _ _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_le_one
    have h2 : ‖mft (μ.map B) 0 t‖ ≤ 1 := (mft_norm _ _ _).trans (gwt_le le_rfl t)
    have := (norm_sub_le (emt y t) (mft (μ.map B) 0 t)).trans (add_le_add h1 h2)
    nlinarith [norm_nonneg (emt y t - mft (μ.map B) 0 t)]
  refine Integrable.of_bound m1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 4 (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun t => sq_nonneg _)]
  refine (integral_mono_of_nonneg (g := fun _ => (4:ℝ)) (Eventually.of_forall fun t => sq_nonneg _) (integrable_const _) (Eventually.of_forall fun t => b2 _ t)).trans (by simp)
end Full
