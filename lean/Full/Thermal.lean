import Full.Slope
/-! The spread of a posterior law is controlled by the growth of the overlap. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Squared Hilbert--Schmidt norm of the covariance, written with two independent draws. -/
def sp (ρ : Measure E) : ℝ := ∫ v, ∫ v', ⟪v' - mn ρ, v - mn ρ⟫ ^ 2 ∂ρ ∂ρ
/-- The covariance as a linear map. -/
def cv (ρ : Measure E) (x : E) : E := ∫ v, ⟪v - mn ρ, x⟫ • (v - mn ρ) ∂ρ

theorem Ball.ctr (hρ : Ball ρ) : ∀ᵐ v ∂ρ, ‖v - mn ρ‖ ≤ 2 :=
  hρ.bd.mono fun v hv => (norm_sub_le _ _).trans (by linarith [mn_norm hρ])

theorem Ball.cv_int (hρ : Ball ρ) (x : E) : Integrable (fun v => ⟪v - mn ρ, x⟫ • (v - mn ρ)) ρ := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) (2 * ‖x‖ * 2) (hρ.ctr.mono fun v hv => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) hv
    (norm_nonneg _) (by positivity)

theorem Ball.cv_norm (hρ : Ball ρ) (x : E) : ‖cv ρ x‖ ≤ 4 * ‖x‖ := by
  have := hρ.prob
  refine (norm_integral_le_of_norm_le (integrable_const (2 * ‖x‖ * 2)) (hρ.ctr.mono fun v hv => ?_)).trans
    (by simp; linarith)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) hv
    (norm_nonneg _) (by positivity)

theorem Ball.cv_inner (hρ : Ball ρ) (x y : E) : ⟪y, cv ρ x⟫ = ∫ v, ⟪v - mn ρ, x⟫ * ⟪v - mn ρ, y⟫ ∂ρ := by
  rw [cv, ← integral_inner (𝕜 := ℝ) (hρ.cv_int x)]
  simp_rw [real_inner_smul_right, real_inner_comm y]

theorem Ball.cv_symm (hρ : Ball ρ) (x y : E) : ⟪cv ρ x, y⟫ = ⟪x, cv ρ y⟫ := by
  rw [real_inner_comm, hρ.cv_inner, hρ.cv_inner]
  simp_rw [mul_comm]

theorem Ball.cv_add (hρ : Ball ρ) (x y : E) : cv ρ (x + y) = cv ρ x + cv ρ y := by
  rw [cv, cv, cv, ← integral_add (hρ.cv_int x) (hρ.cv_int y)]
  simp_rw [inner_add_right, add_smul]

theorem cv_meas (ρ : Measure E) [SFinite ρ] : Measurable (cv ρ) := by
  have : StronglyMeasurable fun p : E × E => ⟪p.2 - mn ρ, p.1⟫ • (p.2 - mn ρ) := (by fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem Ball.sq_int (hρ : Ball ρ) (x : E) : Integrable (fun v => ⟪v - mn ρ, x⟫ ^ 2) ρ := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) ((2 * ‖x‖) ^ 2) (hρ.ctr.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) 2

theorem Ball.pr_int (hρ : Ball ρ) (x y : E) : Integrable (fun v => ⟪v - mn ρ, x⟫ * ⟪v - mn ρ, y⟫) ρ := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) ((2 * ‖x‖) * (2 * ‖y‖)) (hρ.ctr.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (abs_nonneg _) (by positivity)

theorem Ball.mn_sub (hρ : Ball ρ) (m x : E) : ∫ v, ⟪v - m, x⟫ ∂ρ = ⟪mn ρ - m, x⟫ := by
  have := hρ.prob
  simp_rw [inner_sub_left]
  rw [integral_sub (hρ.id_int.inner_const x) (integrable_const _)]
  simp_rw [real_inner_comm x]
  rw [mn_inner hρ]; simp

theorem Ball.sp_eq (hρ : Ball ρ) : sp ρ = ∫ v, ⟪v - mn ρ, cv ρ (v - mn ρ)⟫ ∂ρ := by
  simp_rw [hρ.cv_inner, ← sq]; rfl

theorem Ball.norm_int (hρ : Ball ρ) : Integrable (fun v => ‖v - mn ρ‖ ^ 2) ρ := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) (2 ^ 2) (hρ.ctr.mono fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

theorem Ball.tr_le (hρ : Ball ρ) : ∫ v, ‖v - mn ρ‖ ^ 2 ∂ρ ≤ 1 := by
  have := hρ.prob
  have i1 : Integrable (fun v : E => ‖v‖ ^ 2) ρ := by
    refine Integrable.of_bound (by fun_prop) 1 (hρ.bd.mono fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]; exact pow_le_one₀ (norm_nonneg _) hv
  have i2 : Integrable (fun v => 2 * ⟪mn ρ, v⟫) ρ := (hρ.id_int.const_inner _).const_mul 2
  have e : ∫ v, ‖v - mn ρ‖ ^ 2 ∂ρ = ∫ v, ‖v‖ ^ 2 ∂ρ - ‖mn ρ‖ ^ 2 := by
    simp_rw [@norm_sub_sq_real, real_inner_comm (mn ρ)]
    rw [integral_add (int_sub i1 i2) (integrable_const _), integral_sub i1 i2, integral_const_mul, mn_inner hρ,
      real_inner_self_eq_norm_sq]
    simp; ring
  rw [e]
  have h : ∫ v, ‖v‖ ^ 2 ∂ρ ≤ ∫ _, (1:ℝ) ∂ρ :=
    integral_mono_ae i1 (integrable_const _) (hρ.bd.mono fun v hv => pow_le_one₀ (norm_nonneg _) hv)
  simp at h
  linarith [sq_nonneg ‖mn ρ‖]

theorem Ball.cv_sq_le (hρ : Ball ρ) (x : E) : ‖cv ρ x‖ ^ 2 ≤ ∫ v, ⟪v - mn ρ, x⟫ ^ 2 ∂ρ := by
  have := hρ.prob
  have h1 : ‖cv ρ x‖ ^ 2 = ∫ v, ⟪v - mn ρ, x⟫ * ⟪v - mn ρ, cv ρ x⟫ ∂ρ := by
    rw [← hρ.cv_inner, real_inner_self_eq_norm_sq]
  have i3 : Integrable (fun v => ‖cv ρ x‖ ^ 2 / 2 * ‖v - mn ρ‖ ^ 2) ρ := hρ.norm_int.const_mul _
  have h2 : ∫ v, ⟪v - mn ρ, x⟫ * ⟪v - mn ρ, cv ρ x⟫ ∂ρ ≤
      ∫ v, (⟪v - mn ρ, x⟫ ^ 2 / 2 + ‖cv ρ x‖ ^ 2 / 2 * ‖v - mn ρ‖ ^ 2) ∂ρ := by
    refine integral_mono (hρ.pr_int _ _) (((hρ.sq_int x).div_const 2).fun_add i3) (fun v => ?_)
    · simp only
      have a := abs_real_inner_le_norm (v - mn ρ) (cv ρ x)
      have b : ⟪v - mn ρ, cv ρ x⟫ ^ 2 ≤ ‖v - mn ρ‖ ^ 2 * ‖cv ρ x‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
      nlinarith [sq_nonneg (⟪v - mn ρ, x⟫ - ⟪v - mn ρ, cv ρ x⟫)]
  rw [integral_add ((hρ.sq_int x).div_const 2) i3, integral_div, integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hρ.tr_le (by positivity : 0 ≤ ‖cv ρ x‖ ^ 2 / 2)
  linarith

/-- Mean square of the covariance applied to Gaussian noise. -/
theorem Ball.cv_gauss (hρ : Ball ρ) : ∫ g, ‖cv ρ g‖ ^ 2 ∂(stdGaussian E) = sp ρ := by
  have := hρ.prob
  have h1 (g : E) : ‖cv ρ g‖ ^ 2 = ∫ v, ⟪v - mn ρ, g⟫ * ⟪v - mn ρ, cv ρ g⟫ ∂ρ := by
    rw [← hρ.cv_inner, real_inner_self_eq_norm_sq]
  simp_rw [h1]
  rw [integral_integral_swap, hρ.sp_eq]
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← inner_cov]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [real_inner_comm, ← hρ.cv_symm, real_inner_comm g]
  · have cm := cv_meas ρ
    have hm : Measurable (Function.uncurry fun (g v : E) => ⟪v - mn ρ, g⟫ * ⟪v - mn ρ, cv ρ g⟫) := by
      unfold Function.uncurry; fun_prop
    refine (((norm_sq_int (E := E)).const_mul 16).comp_fst ρ).mono' hm.aestronglyMeasurable ?_
    have hb : ∀ᵐ p ∂((stdGaussian E).prod ρ), ‖p.2 - mn ρ‖ ≤ 2 := Measure.quasiMeasurePreserving_snd.ae hρ.ctr
    filter_upwards [hb] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul]
    have a1 := (abs_real_inner_le_norm (p.2 - mn ρ) p.1).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have a2 := (abs_real_inner_le_norm (p.2 - mn ρ) (cv ρ p.1)).trans
      (mul_le_mul hp (hρ.cv_norm p.1) (norm_nonneg _) (by norm_num))
    refine (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **Spread bound.** One unit of side observation moves the posterior mean by at least a quarter
of the squared covariance. -/
theorem Ball.sp_le (hρ : Ball ρ) : sp ρ ≤ 4 * (qs ρ 1 - ‖mn ρ‖ ^ 2) := by
  have := hρ.prob
  have cm := cv_meas ρ
  set m := mn ρ with hm
  have lin (w : E) : ‖w - m‖ ≤ 2 * Real.exp (1 * ‖w‖) := by
    have h1 := Real.add_one_le_exp ‖w‖
    have h2 := norm_sub_le w m
    have h3 := mn_norm hρ
    have h4 : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg _)
    rw [one_mul]; linarith
  -- the linear test function
  have e1 := hρ.post_id (t := 1) zero_le_one (F := fun v w => ⟪v - m, cv ρ (w - m)⟫) (C := 16) (c := 1)
    (by unfold Function.uncurry; fun_prop) (fun v w hv => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 : ‖v - m‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [mn_norm hρ])
      have h2 := (hρ.cv_norm (w - m)).trans (mul_le_mul_of_nonneg_left (lin w) (by norm_num))
      exact (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring)))
  have e2 := hρ.plant (t := 1) zero_le_one (f := fun w => ‖cv ρ (w - m)‖ ^ 2) (C := 64) (c := 2) (by fun_prop) (fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h2 := (hρ.cv_norm (w - m)).trans (mul_le_mul_of_nonneg_left (lin w) (by norm_num))
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf)
  have c0 (g v : E) : (1:ℝ) • g + (1:ℝ) • v - m = g + (v - m) := by rw [one_smul, one_smul]; abel
  have gi : Integrable (fun g : E => cv ρ g) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul 4).mono' cm.aestronglyMeasurable
      (Eventually.of_forall fun g => hρ.cv_norm g)
  have gz (x : E) : ∫ g : E, ⟪x, cv ρ g⟫ ∂(stdGaussian E) = 0 := by
    simp_rw [← hρ.cv_symm x, real_inner_comm]; exact inner_mean _
  have gs : Integrable (fun g : E => ‖cv ρ g‖ ^ 2) (stdGaussian E) :=
    ((norm_sq_int (E := E)).const_mul 16).mono' (by fun_prop) (Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hρ.cv_norm g) 2).trans (le_of_eq (by ring)))
  simp only [Real.sqrt_one, c0, hρ.cv_add, inner_add_right] at e1
  have e1' (v : E) : ∫ g : E, (⟪v - m, cv ρ g⟫ + ⟪v - m, cv ρ (v - m)⟫) ∂(stdGaussian E) = ⟪v - m, cv ρ (v - m)⟫ := by
    rw [integral_add (gi.const_inner _) (integrable_const _), gz]; simp
  simp_rw [e1'] at e1
  rw [← hρ.sp_eq] at e1
  simp only [Real.sqrt_one, c0, hρ.cv_add] at e2
  have e2' (v : E) : ∫ g : E, ‖cv ρ g + cv ρ (v - m)‖ ^ 2 ∂(stdGaussian E) = sp ρ + ‖cv ρ (v - m)‖ ^ 2 := by
    simp_rw [@norm_add_sq_real]
    have j : Integrable (fun g : E => 2 * ⟪cv ρ g, cv ρ (v - m)⟫) (stdGaussian E) := (gi.inner_const _).const_mul 2
    rw [integral_add (gs.fun_add j) (integrable_const _), integral_add gs j, integral_const_mul, hρ.cv_gauss]
    simp_rw [real_inner_comm (cv ρ (v - m))]
    rw [gz]; simp
  simp_rw [e2'] at e2
  have k1 : Integrable (fun v => ‖cv ρ (v - m)‖ ^ 2) ρ := by
    refine Integrable.of_bound (by fun_prop : Measurable fun v => ‖cv ρ (v - m)‖ ^ 2).aestronglyMeasurable ((4 * 2) ^ 2) (hρ.ctr.mono fun v hv => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hρ.cv_norm _).trans (mul_le_mul_of_nonneg_left hv (by norm_num))) 2
  have k2 : ∫ v, ‖cv ρ (v - m)‖ ^ 2 ∂ρ ≤ sp ρ := by
    refine integral_mono_ae k1 ?_ (Eventually.of_forall fun v => hρ.cv_sq_le (v - m))
    simp_rw [sq, ← hρ.cv_inner]
    refine Integrable.of_bound (by fun_prop : Measurable fun v => ⟪v - m, cv ρ (v - m)⟫).aestronglyMeasurable
      (2 * (4 * 2)) (hρ.ctr.mono fun v hv => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hv ((hρ.cv_norm _).trans (mul_le_mul_of_nonneg_left hv (by norm_num)))
      (norm_nonneg _) (by norm_num))
  rw [integral_add (integrable_const _) k1] at e2
  simp only [integral_const, probReal_univ, one_smul] at e2
  simp_rw [(hρ.tl 1 _).mn_sub] at e1
  have e3 := hρ.mn_var (t := 1) zero_le_one
  simp only [Real.sqrt_one, one_smul] at e1 e2 e3
  have zm := Zs_meas_right ρ 1
  have mm := hρ.mn_meas 1
  have z1 (g : E) := hρ.Zs_tame 1 g
  have m2 (g : E) : ‖mn (Full.tl ρ 1 g) - m‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [mn_norm hρ, mn_norm (hρ.tl 1 g)])
  have c2 (g : E) : ‖cv ρ (g - m)‖ ≤ 8 * Real.exp (1 * ‖g‖) :=
    ((hρ.cv_norm (g - m)).trans (mul_le_mul_of_nonneg_left (lin g) (by norm_num))).trans (le_of_eq (by ring))
  set K := Real.exp (|1| / 2) with hK
  have K0 : 0 < K := Real.exp_pos _
  have i1 : Integrable (fun g => Zs ρ 1 g * ‖mn (Full.tl ρ 1 g) - m‖ ^ 2) (stdGaussian E) := by
    refine tame_int (C := K * 4) (c := 1) (by fun_prop : Measurable _).aestronglyMeasurable fun g => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (z1 g) (pow_le_pow_left₀ (norm_nonneg _) (m2 g) 2) (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have i2 : Integrable (fun g => Zs ρ 1 g * ⟪mn (Full.tl ρ 1 g) - m, cv ρ (g - m)⟫) (stdGaussian E) := by
    refine tame_int (C := K * 16) (c := 2) (by fun_prop : Measurable _).aestronglyMeasurable fun g => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have a1 := (abs_real_inner_le_norm (mn (Full.tl ρ 1 g) - m) (cv ρ (g - m))).trans
      (mul_le_mul (m2 g) (c2 g) (norm_nonneg _) (by norm_num))
    refine (mul_le_mul (z1 g) a1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show 2 * ‖g‖ = 1 * ‖g‖ + 1 * ‖g‖ by ring, Real.exp_add]; ring
  have i3 : Integrable (fun g => Zs ρ 1 g * ‖cv ρ (g - m)‖ ^ 2) (stdGaussian E) := by
    refine tame_int (C := K * 64) (c := 3) (by fun_prop : Measurable _).aestronglyMeasurable fun g => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (z1 g) (pow_le_pow_left₀ (norm_nonneg _) (c2 g) 2) (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show 3 * ‖g‖ = 1 * ‖g‖ + (1 * ‖g‖ + 1 * ‖g‖) by ring, Real.exp_add, Real.exp_add]; ring
  have h0 : 0 ≤ ∫ g, Zs ρ 1 g * ‖(mn (Full.tl ρ 1 g) - m) - (1 / 4 : ℝ) • cv ρ (g - m)‖ ^ 2 ∂(stdGaussian E) :=
    integral_nonneg fun _ => mul_nonneg (hρ.Zs_pos _ _).le (sq_nonneg _)
  have ex (g : E) : Zs ρ 1 g * ‖(mn (Full.tl ρ 1 g) - m) - (1 / 4 : ℝ) • cv ρ (g - m)‖ ^ 2 =
      Zs ρ 1 g * ‖mn (Full.tl ρ 1 g) - m‖ ^ 2 - 1 / 2 * (Zs ρ 1 g * ⟪mn (Full.tl ρ 1 g) - m, cv ρ (g - m)⟫) +
        1 / 16 * (Zs ρ 1 g * ‖cv ρ (g - m)‖ ^ 2) := by
    rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow]; norm_num; ring
  simp_rw [ex] at h0
  rw [integral_add (int_sub i1 (i2.const_mul _)) (i3.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul,
    integral_const_mul, e1, e3, e2] at h0
  have h1 := hρ.mn_le_qs (t := 1) zero_le_one
  rw [← hm] at h1 h0
  linarith

end Full
