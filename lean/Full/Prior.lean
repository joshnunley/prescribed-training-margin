import Full.Step
/-! Relative entropy of the side observation for the uniform direction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Gaussian integral of the exponential of a quadratic function on the line. -/
theorem g1_quad (a : ℝ) {s : ℝ} (hs : -1 < s) : ∫ x, Real.exp (a * x - s * x ^ 2 / 2) ∂g1 = (√(1 + s))⁻¹ * Real.exp (a ^ 2 / (2 * (1 + s))) := by
  have h1 : 0 < 1 + s := by linarith
  rw [g1, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (a * x - s * x ^ 2 / 2) =
      ((√(2 * Real.pi))⁻¹ * Real.exp (a ^ 2 / (2 * (1 + s)))) * Real.exp (-((1 + s) / 2) * (x - a / (1 + s)) ^ 2) := by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, mul_assoc (√(2 * Real.pi))⁻¹, ← Real.exp_add, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => Real.exp (-((1 + s) / 2) * x ^ 2)), integral_gaussian]
  have e2 : √(Real.pi / ((1 + s) / 2)) = √(2 * Real.pi) * (√(1 + s))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have : √(2 * Real.pi) ≠ 0 := by positivity
  rw [e2]; field_simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The same integral for a Gaussian vector. -/
theorem std_quad (u : E) {s : ℝ} (hs : -1 < s) : ∫ x, Real.exp (⟪u, x⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) =
    Real.exp (-(Module.finrank ℝ E / 2 * Real.log (1 + s)) + ‖u‖ ^ 2 / (2 * (1 + s))) := by
  have h1 : 0 < 1 + s := by linarith
  let b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  have e (x : Fin (Module.finrank ℝ E) → ℝ) : Real.exp (⟪u, ∑ i, x i • b i⟫ - s * ‖∑ i, x i • b i‖ ^ 2 / 2) =
      ∏ i, Real.exp (⟪u, b i⟫ * x i - s * x i ^ 2 / 2) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, inner_sum]
    congr 2
    · exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring
    · have : ‖∑ i, x i • b i‖ ^ 2 = ∑ i, x i ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]; simp [sq]
      rw [this, Finset.mul_sum, Finset.sum_div]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun i (y : ℝ) => Real.exp (⟪u, b i⟫ * y - s * y ^ 2 / 2))]
  simp_rw [g1_quad _ hs]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Real.exp_add, ← Finset.sum_div]
  have e3 : ∑ i, ⟪u, b i⟫ ^ 2 = ‖u‖ ^ 2 := b.sum_sq_inner_left u
  rw [e3]
  congr 1
  have e4 : (√(1 + s))⁻¹ = Real.exp (-(Real.log (1 + s) / 2)) := by
    rw [Real.exp_neg, ← Real.log_sqrt h1.le, Real.exp_log (Real.sqrt_pos.mpr h1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, e4, ← Real.exp_nat_mul]
  congr 1; ring

theorem sq_tame (w : E) : |‖w‖ ^ 2| ≤ 2 * Real.exp (1 * ‖w‖) := by
  rw [abs_of_nonneg (by positivity), one_mul]
  have := Real.quadratic_le_exp_of_nonneg (norm_nonneg w)
  linarith [norm_nonneg w]

theorem wt_sq_int {ρ : Measure E} (hρ : Sph ρ) (t : ℝ) : Integrable (fun g => Zs ρ t (√t • g) * ‖√t • g‖ ^ 2) (stdGaussian E) := by
  have := hρ.prob
  refine obs_int (f := fun w => Zs ρ t w * ‖w‖ ^ 2) ((Zs_meas_right ρ t).mul (by fun_prop)) (C := Real.exp (|t| / 2) * 2) (c := 2) (fun w => ?_) t
  rw [abs_mul]
  refine (mul_le_mul (hρ.ball.Zs_tame t w) (sq_tame w) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show 2 * ‖w‖ = 1 * ‖w‖ + 1 * ‖w‖ by ring, Real.exp_add]; ring

theorem wt_sq {ρ : Measure E} (hρ : Sph ρ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ g, Zs ρ t (√t • g) * ‖√t • g‖ ^ 2 ∂(stdGaussian E) = t * (Module.finrank ℝ E + t) := by
  have := hρ.prob
  rw [hρ.ball.plant ht (f := fun w => ‖w‖ ^ 2) (by fun_prop) sq_tame]
  have e (v g : E) : ‖√t • g + t • v‖ ^ 2 = t * ‖g‖ ^ 2 + 2 * √t * t * ⟪g, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt ht,
      real_inner_smul_left, real_inner_smul_right]; ring
  have e1 : ∀ᵐ v ∂ρ, ∫ g, ‖√t • g + t • v‖ ^ 2 ∂(stdGaussian E) = t * (Module.finrank ℝ E + t) := hρ.nm.mono fun v hv => by
    simp_rw [e]
    have i1 : Integrable (fun g : E => t * ‖g‖ ^ 2) (stdGaussian E) := norm_sq_int.const_mul t
    have i2 : Integrable (fun g : E => 2 * √t * t * ⟪g, v⟫) (stdGaussian E) := (inner_int v).const_mul _
    rw [integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, norm_sq_mean, inner_mean, hv]
    simp; ring
  rw [integral_congr_ae e1]; simp

theorem log_eq {ρ : Measure E} (hρ : Sph ρ) {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    ∫ g, Zs ρ t (√t • g) * (a + b * ‖√t • g‖ ^ 2) ∂(stdGaussian E) = a + b * (t * (Module.finrank ℝ E + t)) := by
  have e (g : E) : Zs ρ t (√t • g) * (a + b * ‖√t • g‖ ^ 2) = a * Zs ρ t (√t • g) + b * (Zs ρ t (√t • g) * ‖√t • g‖ ^ 2) := by ring
  simp_rw [e]
  rw [integral_add ((hρ.ball.Zs_int t).const_mul a) ((wt_sq_int hρ t).const_mul b), integral_const_mul, integral_const_mul, wt_sq hρ ht,
    hρ.ball.Zs_one ht, mul_one]

theorem log_int' {ρ : Measure E} (hρ : Sph ρ) (t : ℝ) (a b : ℝ) :
    Integrable (fun g => Zs ρ t (√t • g) * (a + b * ‖√t • g‖ ^ 2)) (stdGaussian E) := by
  have e (g : E) : Zs ρ t (√t • g) * (a + b * ‖√t • g‖ ^ 2) = a * Zs ρ t (√t • g) + b * (Zs ρ t (√t • g) * ‖√t • g‖ ^ 2) := by ring
  simp_rw [e]
  exact ((hρ.ball.Zs_int t).const_mul a).fun_add ((wt_sq_int hρ t).const_mul b)

/-- Entropy of a Gaussian direction at strength `s` per coordinate. -/
def psg (s : ℝ) : ℝ := (s - Real.log (1 + s)) / 2

/-- Lower bound for the entropy of the side observation. -/
theorem prior_lo {ρ : Measure E} (hρ : Sph ρ) {t : ℝ} (ht : 0 ≤ t) (hd : 0 < Module.finrank ℝ E) :
    Module.finrank ℝ E * psg (t / Module.finrank ℝ E) ≤ As ρ t := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hdd
  have d0 : 0 < d := Nat.cast_pos.mpr hd
  set s := t / d with hs
  have s0 : 0 ≤ s := div_nonneg ht d0.le
  have h1 : 0 < 1 + s := by linarith
  have et : t = s * d := by rw [hs]; field_simp
  set a := -(d / 2 * Real.log (1 + s)) with ha
  set b := (2 * d * (1 + s))⁻¹ with hb
  have e1 : ∫ g : E, Real.exp (a + b * ‖√t • g‖ ^ 2) ∂(stdGaussian E) = 1 := by
    have h2 : -1 < -(s / (1 + s)) := by
      rw [neg_lt_neg_iff, div_lt_one h1]; linarith
    have h3 := std_quad (0 : E) h2
    have e2 (g : E) : Real.exp (a + b * ‖√t • g‖ ^ 2) = Real.exp a * Real.exp (⟪(0:E), g⟫ - -(s / (1 + s)) * ‖g‖ ^ 2 / 2) := by
      rw [← Real.exp_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht, inner_zero_left, hb, et]
      congr 1; field_simp; ring
    simp_rw [e2]
    rw [integral_const_mul, h3, ← Real.exp_add, ha, ← hdd, Real.exp_eq_one_iff]
    have e3 : 1 + -(s / (1 + s)) = (1 + s)⁻¹ := by field_simp; ring
    rw [e3, Real.log_inv, norm_zero]; ring
  have i1 : Integrable (fun g : E => Real.exp (a + b * ‖√t • g‖ ^ 2)) (stdGaussian E) := by
    by_contra h
    rw [integral_undef h] at e1; exact zero_ne_one e1
  have key := integral_mono (int_sub ((log_int' hρ t a b).fun_add (integrable_const 1)) i1) (hρ.ball.kl_int t) fun g => kl_ge (hρ.ball.Zs_pos t (√t • g)).le (a + b * ‖√t • g‖ ^ 2)
  rw [integral_sub ((log_int' hρ t a b).fun_add (integrable_const 1)) i1, integral_add (log_int' hρ t a b) (integrable_const 1), log_eq hρ ht, e1] at key
  refine le_trans (le_of_eq ?_) key
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, add_sub_cancel_right]
  rw [psg, ha, hb, et, ← hdd]; field_simp; ring

theorem Rot.exp_eq {ρ : Measure E} (hr : Ex.Rot ρ) {w w' : E} (h : ‖w‖ = ‖w'‖) :
    ∫ v, Real.exp ⟪w, v⟫ ∂ρ = ∫ v, Real.exp ⟪w', v⟫ ∂ρ := by
  obtain ⟨R, hR⟩ := Ex.rot_to h
  conv_rhs => rw [← hr R]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← hR, R.inner_map_map]

theorem quad_int (a : ℝ) {s : ℝ} (hs : 0 ≤ s) : Integrable (fun x : E => Real.exp (a * ‖x‖ - s * ‖x‖ ^ 2 / 2)) (stdGaussian E) := by
  refine (exp_norm_int |a|).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg x)
  have := mul_nonneg hs (sq_nonneg ‖x‖)
  linarith

/-- The likelihood ratio of the uniform direction is bounded by a Gaussian one. -/
theorem uni_le {ρ : Measure E} (hρ : Sph ρ) (hr : Ex.Rot ρ) (u : E) {s : ℝ} (hs : 0 ≤ s) :
    ∫ v, Real.exp ⟪(∫ x : E, ‖x‖ ∂(stdGaussian E)) • u, v⟫ ∂ρ ≤
      Real.exp (s * Module.finrank ℝ E / 2) * Real.exp (-(Module.finrank ℝ E / 2 * Real.log (1 + s)) + ‖u‖ ^ 2 / (2 * (1 + s))) := by
  have := hρ.prob
  set m := ∫ x : E, ‖x‖ ∂(stdGaussian E) with hm
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  set Q := Real.exp (-(d / 2 * Real.log (1 + s)) + ‖u‖ ^ 2 / (2 * (1 + s))) with hQ
  have hN : Integrable (fun x : E => ‖x‖) (stdGaussian E) := (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  -- both double integrals
  have j1 : Integrable (Function.uncurry fun (v x : E) => Real.exp (⟪‖u‖ • v, x⟫ - s * ‖x‖ ^ 2 / 2)) (ρ.prod (stdGaussian E)) := by
    refine ((quad_int (E := E) ‖u‖ hs).comp_snd ρ).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ.nm] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (sub_le_sub_right ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_))) _)
    rw [norm_smul, hp, norm_norm, mul_one]
  have j2 : Integrable (Function.uncurry fun (v x : E) => Real.exp (‖x‖ * ⟪u, v⟫ - s * ‖x‖ ^ 2 / 2)) (ρ.prod (stdGaussian E)) := by
    refine ((quad_int (E := E) ‖u‖ hs).comp_snd ρ).mono' (by fun_prop) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ.nm] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (sub_le_sub_right ?_ _)
    have := (le_abs_self _).trans (abs_real_inner_le_norm u p.1)
    rw [hp, mul_one] at this
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have a1 : ∫ v, ∫ x : E, Real.exp (⟪‖u‖ • v, x⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) ∂ρ = Q := by
    have : ∀ᵐ v ∂ρ, ∫ x : E, Real.exp (⟪‖u‖ • v, x⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) = Q := hρ.nm.mono fun v hv => by
      rw [std_quad _ (by linarith), norm_smul, hv, norm_norm, mul_one]
    rw [integral_congr_ae this]; simp
  have a2 : ∫ v, ∫ x : E, Real.exp (⟪‖u‖ • v, x⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) ∂ρ =
      ∫ v, ∫ x : E, Real.exp (‖x‖ * ⟪u, v⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) ∂ρ := by
    rw [integral_integral_swap j1, integral_integral_swap j2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.exp_sub, integral_div]
    congr 1
    have := Rot.exp_eq hr (w := ‖u‖ • x) (w' := ‖x‖ • u) (by rw [norm_smul, norm_smul, norm_norm, norm_norm, mul_comm])
    simp_rw [real_inner_smul_left] at this ⊢
    simp_rw [real_inner_comm x]; exact this
  have a3 (v : E) : Real.exp (m * ⟪u, v⟫ - s * d / 2) ≤ ∫ x : E, Real.exp (‖x‖ * ⟪u, v⟫ - s * ‖x‖ ^ 2 / 2) ∂(stdGaussian E) := by
    have i1 : Integrable (fun x : E => ‖x‖ * ⟪u, v⟫) (stdGaussian E) := hN.mul_const _
    have i2 : Integrable (fun x : E => s * ‖x‖ ^ 2 / 2) (stdGaussian E) := (norm_sq_int.const_mul s).div_const 2
    have i3 : Integrable (fun x : E => Real.exp (‖x‖ * ⟪u, v⟫ - s * ‖x‖ ^ 2 / 2)) (stdGaussian E) := by
      simp_rw [mul_comm _ ⟪u, v⟫]; exact quad_int _ hs
    have := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _) (int_sub i1 i2) i3
    rwa [integral_sub i1 i2, integral_mul_const, integral_div _ (fun x : E => s * ‖x‖ ^ 2), integral_const_mul, norm_sq_mean] at this
  have a4 := integral_mono_ae (μ := ρ) (f := fun v => Real.exp (m * ⟪u, v⟫ - s * d / 2)) ?_ j2.integral_prod_left (Eventually.of_forall a3)
  · simp only [Function.uncurry] at a4
    rw [← a2, a1] at a4
    simp only [Real.exp_sub, integral_div] at a4
    rw [div_le_iff₀ (Real.exp_pos _)] at a4
    simp_rw [real_inner_smul_left]
    linarith
  · refine Integrable.of_bound (by fun_prop) (Real.exp (|m| * ‖u‖ + |s * d / 2|)) (hρ.nm.mono fun v hv => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |m * ⟪u, v⟫| ≤ |m| * ‖u‖ := by
      rw [abs_mul]
      have := abs_real_inner_le_norm u v
      rw [hv, mul_one] at this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    linarith [le_abs_self (m * ⟪u, v⟫), neg_abs_le (s * d / 2)]

theorem norm_mean_sq : (Module.finrank ℝ E : ℝ) - 16 ≤ (∫ x : E, ‖x‖ ∂(stdGaussian E)) ^ 2 := by
  obtain ⟨h1, h2⟩ := gauss_vr (E := E) (f := fun x => ‖x‖) (L := 1) lipschitzWith_one_norm
  have := sq_expand h1 0
  simp only [sub_zero] at this
  rw [norm_sq_mean] at this
  simp only [NNReal.coe_one, one_pow, mul_one] at h2
  linarith

/-- Upper bound for the entropy of the side observation. -/
theorem prior_hi {ρ : Measure E} (hρ : Sph ρ) (hr : Ex.Rot ρ) {t : ℝ} (ht : 0 ≤ t) (hd : 16 < Module.finrank ℝ E) :
    As ρ t ≤ Module.finrank ℝ E * psg (t / Module.finrank ℝ E) + 8 * t / (Module.finrank ℝ E - 16) := by
  have hms := norm_mean_sq (E := E)
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hdd
  have d1 : 16 < d := by rw [hdd]; exact_mod_cast hd
  have d0 : 0 < d := by linarith
  set s := t / d with hs
  have s0 : 0 ≤ s := div_nonneg ht d0.le
  have h1 : 0 < 1 + s := by linarith
  have et : t = s * d := by rw [hs]; field_simp
  set m := ∫ x : E, ‖x‖ ∂(stdGaussian E) with hm
  have m2 : 0 < m ^ 2 := by linarith
  have m0 : 0 < m := lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) fun h => by rw [← h] at m2; norm_num at m2
  set a := -(d / 2 * Real.log (1 + s)) with ha
  set b := (2 * m ^ 2 * (1 + s))⁻¹ with hb
  have key (w : E) : Real.log (Zs ρ t w) ≤ a + b * ‖w‖ ^ 2 := by
    have h2 := uni_le hρ hr (m⁻¹ • w) s0
    rw [← hm, smul_smul, mul_inv_cancel₀ m0.ne', one_smul, ← hdd, ← et, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
    have h3 : Zs ρ t w = Real.exp (-(t / 2)) * ∫ v, Real.exp ⟪w, v⟫ ∂ρ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hρ.nm.mono fun v hv => ?_)
      simp only [en]
      rw [hv, ← Real.exp_add]; congr 1; ring
    have h4 : Zs ρ t w ≤ Real.exp (a + b * ‖w‖ ^ 2) := by
      rw [h3]
      refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add, ← Real.exp_add, ha, hb]; congr 1; field_simp; ring
    have := Real.log_le_log (hρ.ball.Zs_pos t w) h4
    rwa [Real.log_exp] at this
  have e1 : As ρ t = ∫ g, Zs ρ t (√t • g) * Real.log (Zs ρ t (√t • g)) ∂(stdGaussian E) := by
    have i := (((hρ.ball.kl_int t).fun_add (hρ.ball.Zs_int t))).sub (integrable_const (1:ℝ))
    have e (g : E) : Zs ρ t (√t • g) * Real.log (Zs ρ t (√t • g)) = klFun (Zs ρ t (√t • g)) + Zs ρ t (√t • g) - 1 := by rw [klFun]; ring
    simp_rw [e]
    rw [integral_sub ((hρ.ball.kl_int t).fun_add (hρ.ball.Zs_int t)) (integrable_const 1), integral_add (hρ.ball.kl_int t) (hρ.ball.Zs_int t),
      hρ.ball.Zs_one ht, As]; simp
  have i0 : Integrable (fun g => Zs ρ t (√t • g) * Real.log (Zs ρ t (√t • g))) (stdGaussian E) := by
    have i := (((hρ.ball.kl_int t).fun_add (hρ.ball.Zs_int t))).sub (integrable_const (1:ℝ))
    refine i.congr (Eventually.of_forall fun g => ?_)
    simp only [Pi.sub_apply, klFun]; ring
  rw [e1]
  refine (integral_mono i0 (log_int' hρ t a b) fun g => mul_le_mul_of_nonneg_left (key _) (hρ.ball.Zs_pos t _).le).trans ?_
  rw [log_eq hρ ht, ← hdd]
  have e2 : a + b * (t * (d + t)) = d * psg s + t / 2 * (d / m ^ 2 - 1) := by
    rw [psg, ha, hb, et]; field_simp; ring
  rw [e2]
  refine add_le_add le_rfl ?_
  have d16 : 0 < d - 16 := by linarith
  have e3 : d / m ^ 2 - 1 ≤ 16 / (d - 16) := by
    have : d / m ^ 2 ≤ d / (d - 16) := div_le_div_of_nonneg_left d0.le d16 hms
    have e4 : d / (d - 16) - 1 = 16 / (d - 16) := by field_simp; ring
    linarith
  refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The entropy of a Gaussian direction as a maximum over overlaps. -/
theorem psg_ge {r s : ℝ} (h1 : r < 1) (hs : 0 ≤ s) : (r + Real.log (1 - r) + s * r) / 2 ≤ psg s := by
  have h2 : 0 < 1 + s := by linarith
  have h3 : 0 < 1 - r := by linarith
  have := Real.log_le_sub_one_of_pos (mul_pos h3 h2)
  rw [Real.log_mul h3.ne' h2.ne'] at this
  unfold psg; linarith

theorem psg_at {s : ℝ} (hs : 0 ≤ s) : ∃ r ∈ Ico (0:ℝ) 1, psg s = (r + Real.log (1 - r) + s * r) / 2 := by
  have h2 : 0 < 1 + s := by linarith
  refine ⟨s / (1 + s), ⟨by positivity, (div_lt_one h2).mpr (by linarith)⟩, ?_⟩
  have e : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
  rw [e, Real.log_inv, psg]; field_simp; ring

end Full
