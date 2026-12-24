import Full.Eig
/-! The logarithm of the determinant is Lipschitz in the trace norm. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {c : ℝ} {A : E →L[ℝ] E} {a : ι → ℝ}

/-- Density of the Gaussian law with quadratic form `A ^ 2 + c ^ 2`. -/
def gq (c : ℝ) (A : E →L[ℝ] E) (x : E) : ℝ := Real.exp (Ph c A + (‖x‖ ^ 2 / 2 - qf c A x / 2))

theorem gq_cont : Continuous (gq c A) := by unfold gq qf; fun_prop

theorem gq_law (hc : 0 < c) (h : ∀ v, A v = dg e a v) : (stdGaussian E).map (dg e (bi c a)) = (stdGaussian E).withDensity fun x => ENNReal.ofReal (gq c A x) := by
  rw [gibbs_law hc h]
  simp_rw [gq, Ph_eq hc h, Real.exp_add]

theorem gq_lint (hc : 0 < c) (h : ∀ v, A v = dg e a v) {f : E → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (gq c A x) * f x ∂(stdGaussian E) = ∫⁻ x, f (dg e (bi c a) x) ∂(stdGaussian E) := by
  rw [← lintegral_map mf (dg_cont e _).measurable, gq_law hc h, lintegral_withDensity_eq_lintegral_mul _ gq_cont.measurable.ennreal_ofReal mf]
  rfl

theorem gq_int (hc : 0 < c) (h : ∀ v, A v = dg e a v) {f : E → ℝ} (mf : Measurable f) :
    (Integrable (fun x => gq c A x * f x) (stdGaussian E) ↔ Integrable (fun x => f (dg e (bi c a) x)) (stdGaussian E)) ∧
      ∫ x, gq c A x * f x ∂(stdGaussian E) = ∫ x, f (dg e (bi c a) x) ∂(stdGaussian E) := by
  have m1 := (gq_cont (c := c) (A := A)).measurable
  have h1 := gq_law hc h
  have e1 (x : E) : (ENNReal.ofReal (gq c A x)).toReal = gq c A x := ENNReal.toReal_ofReal (Real.exp_pos _).le
  constructor
  · have h2 := integrable_map_measure (μ := stdGaussian E) (f := dg e (bi c a)) (g := f) mf.aestronglyMeasurable (dg_cont e _).measurable.aemeasurable
    rw [h1, integrable_withDensity_iff_integrable_smul' m1.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
    simp_rw [e1, smul_eq_mul] at h2
    exact h2
  · have h2 := integral_map (μ := stdGaussian E) (φ := dg e (bi c a)) (f := f) (dg_cont e _).measurable.aemeasurable mf.aestronglyMeasurable
    rw [h1, integral_withDensity_eq_integral_toReal_smul m1.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
    simp_rw [e1, smul_eq_mul] at h2
    exact h2

theorem gq_one (hc : 0 < c) (h : ∀ v, A v = dg e a v) : Integrable (gq c A) (stdGaussian E) ∧ ∫ x, gq c A x ∂(stdGaussian E) = 1 := by
  have := gq_int hc h (f := fun _ => 1) measurable_const
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
  exact ⟨this.1.mpr (integrable_const _), this.2⟩

theorem bi_bound (hc : 0 < c) (k : ι) : bi c a k ≤ c⁻¹ ∧ |a k * bi c a k| ≤ 1 ∧ |a k * bi c a k ^ 2| ≤ (2 * c)⁻¹ := by
  have p0 : 0 < a k ^ 2 + c ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [bi]; exact inv_anti₀ hc (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a k)]))
  · rw [abs_mul, abs_of_pos (bi_pos hc a k), bi, mul_inv_le_iff₀ (Real.sqrt_pos.mpr p0), one_mul]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg c])
  · rw [bi_sq hc, abs_mul, abs_of_pos (inv_pos.mpr p0), mul_inv_le_iff₀ p0, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← sq_abs (a k)]
    nlinarith [sq_nonneg (|a k| - c)]

/-- Size of the Gaussian vector and of its image. -/
theorem gib_norm (hc : 0 < c) (h : ∀ v, A v = dg e a v) (x : E) : ‖dg e (bi c a) x‖ ≤ c⁻¹ * ‖x‖ ∧ ‖A (dg e (bi c a) x)‖ ≤ ‖x‖ := by
  refine ⟨dg_le e (by positivity) (fun k => ?_) x, ?_⟩
  · rw [abs_of_pos (bi_pos hc a k)]; exact (bi_bound hc k).1
  · rw [h, dg_dg]
    have := dg_le e (b := fun k => a k * bi c a k) zero_le_one (fun k => (bi_bound hc k).2.1) x
    rwa [one_mul] at this

/-- Mean of a product of two coordinates. -/
theorem gib_two (hc : 0 < c) (h : ∀ v, A v = dg e a v) (u w : E) :
    Integrable (fun x => ⟪u, dg e (bi c a) x⟫ * ⟪w, A (dg e (bi c a) x)⟫) (stdGaussian E) ∧
      |∫ x, ⟪u, dg e (bi c a) x⟫ * ⟪w, A (dg e (bi c a) x)⟫ ∂(stdGaussian E)| ≤ (2 * c)⁻¹ * (‖u‖ * ‖w‖) := by
  have e1 (x : E) : ⟪u, dg e (bi c a) x⟫ * ⟪w, A (dg e (bi c a) x)⟫ = ⟪x, dg e (bi c a) u⟫ * ⟪x, dg e (fun k => a k * bi c a k) w⟫ := by
    rw [h, dg_dg, ← dg_symm, ← dg_symm, real_inner_comm x, real_inner_comm x]
  simp_rw [e1]
  refine ⟨inner_sq_int _ _, ?_⟩
  rw [inner_cov, dg_symm, dg_dg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := dg_le e (b := fun k => bi c a k * (a k * bi c a k)) (by positivity : 0 ≤ (2 * c)⁻¹) (fun k => by
    rw [show bi c a k * (a k * bi c a k) = a k * bi c a k ^ 2 by ring]; exact (bi_bound hc k).2.2) w
  calc ‖u‖ * _ ≤ ‖u‖ * ((2 * c)⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

theorem Zf_pos (hc : 0 < c) (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) : Integrable (fun x => Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2)) (stdGaussian E) ∧ 0 < Zf c A := by
  obtain ⟨e, a, h⟩ := spec A hA
  exact ⟨(Zf_int hc h).1, by rw [(Zf_int hc h).2]; exact Real.exp_pos _⟩

/-- Upper bound for a change of the operator. -/
theorem Ph_step {J : Type} [Fintype J] (hc : 0 < c) (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {D : E →L[ℝ] E} (hD : ∀ v w, ⟪D v, w⟫ = ⟪v, D w⟫)
    {u w : J → E} (hu : ∀ v, D v = ∑ j, ⟪u j, v⟫ • w j) :
    Ph c (A + D) ≤ Ph c A + ((2 * c)⁻¹ * ∑ j, ‖u j‖ * ‖w j‖ + (‖D‖ * c⁻¹) ^ 2 / 2 * Module.finrank ℝ E) := by
  obtain ⟨e, a, h⟩ := spec A hA
  have hA' : ∀ v w, ⟪(A + D) v, w⟫ = ⟪v, (A + D) w⟫ := fun v w => by
    simp only [add_apply, inner_add_left, inner_add_right, hA, hD]
  obtain ⟨i1, z1⟩ := Zf_pos hc hA'
  set g : E → ℝ := fun x => ⟪D x, A x⟫ + ‖D x‖ ^ 2 / 2 with hg
  have eg (x : E) : ‖x‖ ^ 2 / 2 - qf c (A + D) x / 2 = (‖x‖ ^ 2 / 2 - qf c A x / 2) - g x := by
    have := norm_add_sq_real (A x) (D x)
    simp only [qf, hg, add_apply, this, real_inner_comm (D x)]; ring
  have mg : Measurable g := by fun_prop
  have eB (x : E) : g (dg e (bi c a) x) = ∑ j, ⟪u j, dg e (bi c a) x⟫ * ⟪w j, A (dg e (bi c a) x)⟫ + ‖D (dg e (bi c a) x)‖ ^ 2 / 2 := by
    simp only [hg]
    congr 1
    conv_lhs => rw [hu, sum_inner]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
  have b2 (x : E) : ‖D (dg e (bi c a) x)‖ ^ 2 / 2 ≤ (‖D‖ * c⁻¹) ^ 2 / 2 * ‖x‖ ^ 2 := by
    have : ‖D (dg e (bi c a) x)‖ ≤ ‖D‖ * c⁻¹ * ‖x‖ := by
      rw [mul_assoc]; exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (gib_norm hc h x).1 (norm_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [mul_pow (‖D‖ * c⁻¹)] at this; linarith
  have i2 : Integrable (fun x => ‖D (dg e (bi c a) x)‖ ^ 2 / 2) (stdGaussian E) :=
    (norm_sq_int.const_mul ((‖D‖ * c⁻¹) ^ 2 / 2)).mono' (((D.continuous.comp (dg_cont e _)).norm.pow 2).div_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact b2 x)
  have i3 : Integrable (fun x => ∑ j, ⟪u j, dg e (bi c a) x⟫ * ⟪w j, A (dg e (bi c a) x)⟫) (stdGaussian E) :=
    integrable_finsetSum _ fun j _ => (gib_two hc h (u j) (w j)).1
  have i4 : Integrable (fun x => g (dg e (bi c a) x)) (stdGaussian E) := by simp_rw [eB]; exact i3.add i2
  set m := ∫ x, g (dg e (bi c a) x) ∂(stdGaussian E) with hm
  have mb : m ≤ (2 * c)⁻¹ * ∑ j, ‖u j‖ * ‖w j‖ + (‖D‖ * c⁻¹) ^ 2 / 2 * Module.finrank ℝ E := by
    rw [hm]
    simp_rw [eB]
    rw [integral_add i3 i2, integral_finsetSum _ fun j _ => (gib_two hc h (u j) (w j)).1, Finset.mul_sum, ← norm_sq_mean, ← integral_const_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (gib_two hc h (u j) (w j)).2) (integral_mono i2 (norm_sq_int.const_mul _) b2)
  obtain ⟨g1i, g1e⟩ := gq_int hc h mg
  have g2 := g1i.mpr i4
  obtain ⟨o1, o2⟩ := gq_one hc h
  have low : Real.exp (-Ph c A) * Real.exp (-m) ≤ Zf c (A + D) := by
    have pt (x : E) : Real.exp (-Ph c A) * Real.exp (-m) * ((1 + m) * gq c A x - gq c A x * g x) ≤ Real.exp (‖x‖ ^ 2 / 2 - qf c (A + D) x / 2) := by
      have k1 := Real.add_one_le_exp (m - g x)
      have k2 : Real.exp (‖x‖ ^ 2 / 2 - qf c (A + D) x / 2) = Real.exp (-Ph c A) * Real.exp (-m) * (gq c A x * Real.exp (m - g x)) := by
        rw [gq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, eg]; congr 1; ring
      rw [k2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ gq c A x from (Real.exp_pos _).le)
      nlinarith
    have := integral_mono ((int_sub (o1.const_mul (1 + m)) g2).const_mul (Real.exp (-Ph c A) * Real.exp (-m))) i1 pt
    rw [integral_const_mul, integral_sub (o1.const_mul _) g2, integral_const_mul, o2, g1e, ← hm] at this
    rw [Zf]
    linarith
  have := Real.log_le_log (by positivity) low
  rw [← Real.exp_add, Real.log_exp] at this
  have e3 : Ph c (A + D) = -Real.log (Zf c (A + D)) := rfl
  linarith

/-- **The logarithm of the determinant is Lipschitz in the trace norm.** -/
theorem Ph_lip {J : Type} [Fintype J] (hc : 0 < c) (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {D : E →L[ℝ] E} (hD : ∀ v w, ⟪D v, w⟫ = ⟪v, D w⟫)
    {u w : J → E} (hu : ∀ v, D v = ∑ j, ⟪u j, v⟫ • w j) : Ph c (A + D) ≤ Ph c A + (2 * c)⁻¹ * ∑ j, ‖u j‖ * ‖w j‖ := by
  set S := (2 * c)⁻¹ * ∑ j, ‖u j‖ * ‖w j‖ with hS
  set K := (‖D‖ * c⁻¹) ^ 2 / 2 * Module.finrank ℝ E with hK
  have key (N : ℕ) (hN : 0 < N) : Ph c (A + D) ≤ Ph c A + S + K * (1 / (N : ℝ)) := by
    have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have ind (k : ℕ) : Ph c (A + ((k : ℝ) / N) • D) ≤ Ph c A + k * (S / N + K / N ^ 2) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := Ph_step (A := A + ((k : ℝ) / N) • D) (D := (N : ℝ)⁻¹ • D) (u := u) (w := fun j => (N : ℝ)⁻¹ • w j) hc
          (fun v w => by simp only [add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hA, hD]; rfl)
          (fun v w => by simp only [smul_apply, inner_smul_left, inner_smul_right, hD]; rfl)
          (fun v => by rw [smul_apply, hu, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
        have e1 : A + ((k : ℝ) / N) • D + (N : ℝ)⁻¹ • D = A + (((k + 1 : ℕ) : ℝ) / N) • D := by
          rw [add_assoc, ← add_smul]; congr 2; push_cast; field_simp
        have e2 : (2 * c)⁻¹ * ∑ j, ‖u j‖ * ‖(N : ℝ)⁻¹ • w j‖ = S / N := by
          simp_rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr N0).le]
          rw [hS, mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        have e3 : (‖(N : ℝ)⁻¹ • D‖ * c⁻¹) ^ 2 / 2 * Module.finrank ℝ E = K / N ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr N0).le, hK]; ring
        rw [e1, e2, e3] at h1
        push_cast at h1 ⊢
        linarith
    have := ind N
    rw [div_self N0.ne', one_smul] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have lim : Tendsto (fun N : ℕ => Ph c A + S + K * (1 / (N : ℝ))) atTop (𝓝 (Ph c A + S + K * 0)) := (tendsto_one_div_atTop_nhds_zero_nat.const_mul K).const_add _
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim ((eventually_gt_atTop 0).mono key)

end Full
