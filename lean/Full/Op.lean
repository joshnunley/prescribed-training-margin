import Full.Emp3
/-! The operator norm of the data matrix, by a volume argument. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The matrix with rows `x i`. -/
def rm (x : Fin n → E) : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i => innerSL ℝ (x i)

theorem rm_apply (x : Fin n → E) (v : E) (i : Fin n) : rm x v i = ⟪x i, v⟫ := rfl

theorem rm_sq (x : Fin n → E) (v : E) : ‖rm x v‖ ^ 2 = ∑ i, ⟪x i, v⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [rm_apply, Real.norm_eq_abs, sq_abs]

theorem rm_cont : Continuous fun x : Fin n → E => rm x := by
  rw [continuous_clm_apply]
  intro v
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  exact (continuous_apply i).inner continuous_const

theorem rm_meas : Measurable fun x : Fin n → E => ‖rm x‖ := rm_cont.norm.measurable

theorem rm_sum (x : Fin n → E) (v : E) : ∑ i, ⟪x i, v⟫ ^ 2 ≤ ‖rm x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← rm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((rm x).le_opNorm v) 2

/-- Exponential of the quadratic form, integrated over a ball. -/
def ballE (x : Fin n → E) : ℝ≥0∞ := ∫⁻ v in Metric.closedBall (0:E) 2, ENNReal.ofReal (Real.exp (‖rm x v‖ ^ 2 / 16))

theorem exp_mid (a b : E) (x : Fin n → E) : 2 * Real.exp (‖rm x b‖ ^ 2 / 16) ≤ Real.exp (‖rm x (a + b)‖ ^ 2 / 16) + Real.exp (‖rm x (a - b)‖ ^ 2 / 16) := by
  have h1 := parallelogram_law_with_norm ℝ (rm x a) (rm x b)
  rw [← map_add, ← map_sub] at h1
  have h2 := Real.add_one_le_exp (‖rm x (a + b)‖ ^ 2 / 16 - ‖rm x b‖ ^ 2 / 16)
  have h3 := Real.add_one_le_exp (‖rm x (a - b)‖ ^ 2 / 16 - ‖rm x b‖ ^ 2 / 16)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h2 h3
  have h4 := Real.exp_pos (‖rm x b‖ ^ 2 / 16)
  have h5 : 0 ≤ ‖rm x (a + b)‖ ^ 2 / 16 - ‖rm x b‖ ^ 2 / 16 + (‖rm x (a - b)‖ ^ 2 / 16 - ‖rm x b‖ ^ 2 / 16) := by nlinarith [sq_nonneg ‖rm x a‖]
  nlinarith [mul_nonneg h5 h4.le]

theorem ball_low (x : Fin n → E) {w : E} (hw : ‖w‖ ≤ 1) : ENNReal.ofReal (Real.exp (‖rm x w‖ ^ 2 / 16)) * volume (Metric.ball (0:E) 1) ≤ ballE x := by
  set F : E → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (‖rm x v‖ ^ 2 / 16)) with hF
  have mF : Measurable F := by
    have : Continuous fun v => ‖rm x v‖ := (rm x).continuous.norm
    exact ((Real.continuous_exp.comp ((this.pow 2).div_const 16)).measurable).ennreal_ofReal
  have key (w : E) (hw : ‖w‖ ≤ 1) : ∫⁻ v in Metric.ball (0:E) 1, F (v + w) ≤ ballE x := by
    have e1 : ballE x = ∫⁻ v, (Metric.closedBall (0:E) 2).indicator F (v + w) := by
      rw [lintegral_add_right_eq_self ((Metric.closedBall (0:E) 2).indicator F) w, lintegral_indicator Metric.isClosed_closedBall.measurableSet]; rfl
    rw [e1, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_mono fun v => ?_
    refine Set.indicator_le (g := fun v => (Metric.closedBall (0:E) 2).indicator F (v + w)) (fun v hv => ?_) v
    have : v + w ∈ Metric.closedBall (0:E) 2 := by
      rw [mem_closedBall_zero_iff]
      have := mem_ball_zero_iff.mp hv
      linarith [norm_add_le v w]
    simp only [Set.indicator_of_mem this, le_refl]
  have k1 := key w hw
  have k2 := key (-w) (by rwa [norm_neg])
  have h2 : 2 * (F w * volume (Metric.ball (0:E) 1)) ≤ 2 * ballE x := by
    rw [two_mul (ballE x)]
    refine le_trans ?_ (add_le_add k1 k2)
    have m1 : Measurable fun v => F (v + w) := mF.comp (by fun_prop)
    rw [← lintegral_add_left m1, ← mul_assoc, ← setLIntegral_const]
    refine lintegral_mono fun v => ?_
    simp only [hF]
    have e2 (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← sub_eq_add_neg, e2]
    exact ENNReal.ofReal_le_ofReal (exp_mid v w x)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2

/-- **The operator norm is controlled by a volume integral.** -/
theorem op_low (x : Fin n → E) : ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16)) * volume (Metric.ball (0:E) 1) ≤ ballE x := by
  have v0 : volume (Metric.ball (0:E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have v1 : volume (Metric.ball (0:E) 1) ≠ ∞ := measure_ball_lt_top.ne
  by_cases ht : ballE x = ∞
  · rw [ht]; exact le_top
  rw [← ENNReal.le_div_iff_mul_le (Or.inl v0) (Or.inl v1)]
  set a := ballE x / volume (Metric.ball (0:E) 1) with ha
  have at' : a ≠ ∞ := (ENNReal.div_lt_top ht v0).ne
  have h1 (w : E) (hw : ‖w‖ ≤ 1) : Real.exp (‖rm x w‖ ^ 2 / 16) ≤ a.toReal := by
    have := ball_low x hw
    rw [← ENNReal.le_div_iff_mul_le (Or.inl v0) (Or.inl v1), ← ha, ENNReal.ofReal_le_iff_le_toReal at'] at this
    exact this
  have a1 : 1 ≤ a.toReal := by have := h1 0 (by simp); simpa using this
  have h2 : ‖rm x‖ ≤ √(16 * Real.log a.toReal) := by
    refine (rm x).opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun w hw => ?_
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.log_le_log (Real.exp_pos _) (h1 w hw.le)
    rw [Real.log_exp] at this
    linarith
  rw [ENNReal.ofReal_le_iff_le_toReal at', ← Real.le_log_iff_exp_le (by linarith)]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg a1))] at h3
  linarith

/-- Exponential moment of a squared Gaussian. -/
def g4 : ℝ := ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂g1

theorem g4_int : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) g1 := by
  rw [show g1 = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero _ one_ne_zero]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (Eventually.of_forall fun x => gaussianPDF_lt_top)]
  have h : Integrable (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * x ^ 2)) := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 4)).const_mul _
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

theorem g4_one : 1 ≤ g4 := by
  have h := integral_mono (integrable_const (1:ℝ)) g4_int fun x => Real.one_le_exp (by positivity : 0 ≤ x ^ 2 / 4)
  refine le_trans (le_of_eq ?_) h
  simp

/-- First moment under independent standard Gaussian rows. -/
theorem ball_mean : ∫⁻ x, ballE x ∂(Measure.pi fun _ : Fin n => stdGaussian E) ≤ ENNReal.ofReal (g4 ^ n) * volume (Metric.closedBall (0:E) 2) := by
  have mF : Measurable fun p : (Fin n → E) × E => ENNReal.ofReal (Real.exp (‖rm p.1 p.2‖ ^ 2 / 16)) := by
    simp_rw [rm_sq]
    fun_prop
  unfold ballE
  rw [lintegral_lintegral_swap mF.aemeasurable, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun v hv => ?_
  have hv2 : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.mp hv
  have i1 : Integrable (fun x : E => Real.exp (⟪x, v⟫ ^ 2 / 16)) (stdGaussian E) ∧ ∫ x : E, Real.exp (⟪x, v⟫ ^ 2 / 16) ∂(stdGaussian E) ≤ g4 := by
    obtain ⟨w, hw, e⟩ : ∃ w : E, ‖w‖ ≤ 1 ∧ v = ‖v‖ • w := by
      by_cases h : v = 0
      · exact ⟨0, by simp, by simp [h]⟩
      · refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)], ?_⟩
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
    by_cases h : v = 0
    · subst h; simp only [inner_zero_right]; simp [g4_one]
    · have n0 := norm_pos_iff.mpr h
      have hw1 : ‖w‖ = 1 := by
        have := congrArg norm e
        rw [norm_smul, norm_norm] at this
        exact (mul_right_injective₀ n0.ne' (by simpa using this)).symm
      have il := inner_law (E := E) hw1
      have mi : Measurable fun x : E => ⟪x, w⟫ := by fun_prop
      have me : Measurable fun u : ℝ => Real.exp (u ^ 2 / 4) := by fun_prop
      have i2 : Integrable (fun x : E => Real.exp (⟪x, w⟫ ^ 2 / 4)) (stdGaussian E) := by
        have := g4_int; rw [show g1 = gaussianReal 0 1 from rfl, ← il] at this
        exact (integrable_map_measure me.aestronglyMeasurable mi.aemeasurable).1 this
      have le (x : E) : Real.exp (⟪x, v⟫ ^ 2 / 16) ≤ Real.exp (⟪x, w⟫ ^ 2 / 4) := by
        refine Real.exp_le_exp.mpr ?_
        rw [e, inner_smul_right, mul_pow]
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n0.le hv2 2) (sq_nonneg ⟪x, w⟫)
        linarith
      have i3 : Integrable (fun x : E => Real.exp (⟪x, v⟫ ^ 2 / 16)) (stdGaussian E) :=
        i2.mono' (by fun_prop) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact le x)
      refine ⟨i3, (integral_mono i3 i2 le).trans (le_of_eq ?_)⟩
      rw [g4, show g1 = gaussianReal 0 1 from rfl, ← il, integral_map mi.aemeasurable me.aestronglyMeasurable]
  simp_rw [rm_sq, Finset.sum_div, Real.exp_sum]
  have i4 : Integrable (fun x : Fin n → E => ∏ i, Real.exp (⟪x i, v⟫ ^ 2 / 16)) (Measure.pi fun _ : Fin n => stdGaussian E) :=
    Integrable.fintype_prod (f := fun _ => fun x : E => Real.exp (⟪x, v⟫ ^ 2 / 16)) fun _ => i1.1
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_fintype_prod_eq_prod (f := fun _ => fun x : E => Real.exp (⟪x, v⟫ ^ 2 / 16)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (integral_nonneg fun x => (Real.exp_pos _).le) i1.2 n

/-- **Exponential moment of the squared operator norm** of a Gaussian matrix. -/
theorem op_null : ∫⁻ x, ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16)) ∂(Measure.pi fun _ : Fin n => stdGaussian E) ≤
    ENNReal.ofReal (g4 ^ n * 2 ^ Module.finrank ℝ E) := by
  have v0 : volume (Metric.ball (0:E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have v1 : volume (Metric.ball (0:E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have m1 : Measurable fun x : Fin n → E => ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16)) :=
    (Real.measurable_exp.comp ((rm_meas.pow_const 2).div_const 16)).ennreal_ofReal
  have h1 := (lintegral_mono (μ := Measure.pi fun _ : Fin n => stdGaussian E) (fun x => op_low (E := E) x)).trans ball_mean
  rw [lintegral_mul_const _ m1, Measure.addHaar_closedBall _ _ two_pos.le, ← mul_assoc] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left v0 v1).mp h1
  rwa [← ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans g4_one) n)] at h2

end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- The planted law of the rows is dominated by the null law up to an exponential factor. -/
theorem dl_le (T : Tam h c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {F : (Fin n → S × E) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ω, F ω.1 ∂(dl ch ρ n t) ≤ ENNReal.ofReal (C ^ n) * ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) := by
  have := hρ.prob
  have := ch.prob
  have hC (m : S) (x : ℝ) : h m x ≤ C := (le_abs_self _).trans ((T.bl m).bd x)
  have m1 : Measurable fun ω : Dt S E n => F ω.1 := mF.comp measurable_fst
  have mL := (dat ch E n t).meas
  have b0 (ω : Dt S E n) (v : E) : (dat ch E n t).L ω v ≤ C ^ n * Real.exp (en t (√t • ω.2) v) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine (Finset.prod_le_prod (fun i _ => ch.nn _ _) fun i _ => hC (ω.1 i).1 ⟪(ω.1 i).2, v⟫).trans (le_of_eq ?_)
    simp
  have e1 : ∫⁻ ω, F ω.1 ∂(dl ch ρ n t) = ∫⁻ ω, ENNReal.ofReal ((dat ch E n t).ev ρ ω) * F ω.1 ∂(nullLaw π E n) := (dat ch E n t).law_lint m1
  have b1 (ω : Dt S E n) : ENNReal.ofReal ((dat ch E n t).ev ρ ω) ≤ ∫⁻ v, ENNReal.ofReal (C ^ n * Real.exp (en t (√t • ω.2) v)) ∂ρ := by
    refine le_trans ?_ (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (b0 ω v))
    by_cases hi : Integrable ((dat ch E n t).L ω) ρ
    · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => (dat ch E n t).nn ω v)).le
    · have : (dat ch E n t).ev ρ ω = 0 := integral_undef hi
      rw [this]; simp
  have mG : Measurable fun q : (Dt S E n) × E => ENNReal.ofReal (C ^ n * Real.exp (en t (√t • q.1.2) q.2)) * F q.1.1 := by
    refine Measurable.mul ?_ (mF.comp (by fun_prop))
    refine Measurable.ennreal_ofReal ?_
    have := (sd E t).meas.comp (by fun_prop : Measurable fun q : (Dt S E n) × E => (q.1.2, q.2))
    exact this.const_mul (C ^ n)
  rw [e1]
  refine (lintegral_mono fun ω => mul_le_mul_left (b1 ω) (F ω.1)).trans ?_
  have e2 (ω : Dt S E n) : (∫⁻ v, ENNReal.ofReal (C ^ n * Real.exp (en t (√t • ω.2) v)) ∂ρ) * F ω.1 = ∫⁻ v, ENNReal.ofReal (C ^ n * Real.exp (en t (√t • ω.2) v)) * F ω.1 ∂ρ := by
    refine (lintegral_mul_const _ ?_).symm
    exact ((((sd E t).meas.comp (by fun_prop : Measurable fun v : E => (ω.2, v)))).const_mul (C ^ n)).ennreal_ofReal
  simp_rw [e2]
  have : SFinite (nullLaw π E n) := by unfold nullLaw; infer_instance
  rw [lintegral_lintegral_swap mG.aemeasurable]
  have b2 : ∀ᵐ v ∂ρ, ∫⁻ ω, ENNReal.ofReal (C ^ n * Real.exp (en t (√t • ω.2) v)) * F ω.1 ∂(nullLaw π E n) =
      ENNReal.ofReal (C ^ n) * ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) := by
    filter_upwards [hρ.nm] with v hv
    have mv : Measurable fun y : E => ENNReal.ofReal (C ^ n * Real.exp (en t (√t • y) v)) :=
      ((((sd E t).meas.comp (by fun_prop : Measurable fun y : E => (y, v)))).const_mul (C ^ n)).ennreal_ofReal
    simp_rw [mul_comm _ (F _)]
    unfold nullLaw
    rw [lintegral_prod_mul mF.aemeasurable mv.aemeasurable]
    have o1 := (sd E t).one v hv
    have i1 : Integrable (fun y : E => Real.exp (en t (√t • y) v)) (stdGaussian E) := by
      by_contra hc
      have : ∫ y : E, Real.exp (en t (√t • y) v) ∂(stdGaussian E) = 1 := o1
      rw [integral_undef hc] at this; norm_num at this
    have C0 : 0 ≤ C ^ n := pow_nonneg ((T.bl (mark_nonempty π).some).nn) n
    simp_rw [ENNReal.ofReal_mul C0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun y => (Real.exp_pos _).le)]
    have o2 : ∫ y : E, Real.exp (en t (√t • y) v) ∂(stdGaussian E) = 1 := o1
    rw [o2, ENNReal.ofReal_one, mul_one, mul_comm]
  rw [lintegral_congr_ae b2, lintegral_const, measure_univ, mul_one]

/-- The rows of the data as a matrix. -/
def dx (ω : Dt S E n) : E →L[ℝ] EuclideanSpace ℝ (Fin n) := rm fun i => (ω.1 i).2

theorem dx_meas : Measurable fun ω : Dt S E n => ‖dx ω‖ := rm_meas.comp (by fun_prop)

theorem op_plant (T : Tam h c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖dx ω‖ ^ 2 / 16)) ∂(dl ch ρ n t) ≤ ENNReal.ofReal ((C * g4) ^ n * 2 ^ Module.finrank ℝ E) := by
  have := ch.prob
  have C0 : 0 ≤ C := (T.bl (mark_nonempty π).some).nn
  have m1 : Measurable fun x : Fin n → E => ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16)) :=
    (Real.measurable_exp.comp ((rm_meas.pow_const 2).div_const 16)).ennreal_ofReal
  have m2 : Measurable fun x : Fin n → S × E => fun i => (x i).2 := by fun_prop
  refine (dl_le T ch hρ n t (m1.comp m2)).trans ?_
  have mp : MeasurePreserving (fun x : Fin n → S × E => fun i => (x i).2) (Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) (Measure.pi fun _ : Fin n => stdGaussian E) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_snd
  have e1 := mp.lintegral_comp m1
  have e2 : ∫⁻ x, (((fun x : Fin n → E => ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16))) ∘ fun x : Fin n → S × E => fun i => (x i).2)) x ∂(Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (‖rm x‖ ^ 2 / 16)) ∂(Measure.pi fun _ : Fin n => stdGaussian E) := e1
  rw [e2]
  refine (mul_le_mul_right op_null _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg C0 n), mul_pow, mul_assoc]

end

/-- Powers are controlled by exponentials. -/
theorem pow_exp (j : ℕ) {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) : q ^ j ≤ b ^ j + 2 ^ j * j.factorial * (Real.exp (-(b / 2)) * Real.exp q) := by
  rcases le_total q b with h | h
  · have := pow_le_pow_left₀ hq h j
    have : 0 ≤ 2 ^ j * (j.factorial : ℝ) * (Real.exp (-(b / 2)) * Real.exp q) := by positivity
    linarith
  · have h1 := Real.pow_div_factorial_le_exp (q / 2) (by positivity) j
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h1
    have h2 : Real.exp (q / 2) ≤ Real.exp (-(b / 2)) * Real.exp q := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 ^ j * j.factorial)
    have := pow_nonneg hb j
    linarith

/-- **Moments of the operator norm** of the data matrix. -/
theorem Tam.op_mom (T : Tam h c C Λ) (ch : Chan π h) (hl : 0 < l) (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in Rg l, ∀ t : ℝ≥0,
    Integrable (fun ω => ‖dx ω‖ ^ (2 * j)) (dl ch (sphU (Ed k.1)) k.2 t) ∧ ∫ ω, ‖dx ω‖ ^ (2 * j) ∂(dl ch (sphU (Ed k.1)) k.2 t) ≤ B * (k.2 : ℝ) ^ j := by
  have := ch.prob
  have C0 : 0 ≤ C := (T.bl (mark_nonempty π).some).nn
  set a := Real.log (max 1 (C * g4)) + 2 * l * Real.log 2 with ha
  have a0 : 0 ≤ a := add_nonneg (Real.log_nonneg (le_max_left _ _)) (by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity)
  refine ⟨16 ^ j * ((2 * a) ^ j + 2 ^ j * j.factorial), by positivity, ?_⟩
  have hr : ∀ᶠ k in Rg l, (k.1 : ℝ) / k.2 < 2 * l := Rg.ratio.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hr, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k k1 hd1 hn t
  have d1 : 1 ≤ k.1 := by exact_mod_cast hd1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  obtain ⟨d, n⟩ := k
  simp only at *
  have hρ : Sph (sphU (Ed d)) := sphU_sph
  have := dl_prob ch n t hρ
  have n0 : (0:ℝ) < n := by linarith
  have mQ : Measurable fun ω : Dt S (Ed d) n => ‖dx ω‖ := dx_meas
  have mE : Measurable fun ω : Dt S (Ed d) n => Real.exp (‖dx ω‖ ^ 2 / 16) := Real.measurable_exp.comp ((mQ.pow_const 2).div_const 16)
  have h1 := op_plant T ch hρ n t
  have h2 : (C * g4) ^ n * 2 ^ Module.finrank ℝ (Ed d) ≤ Real.exp (a * n) := by
    have e1 : (C * g4) ^ n ≤ Real.exp (Real.log (max 1 (C * g4)) * n) := by
      rw [mul_comm (Real.log _) (n:ℝ), Real.exp_nat_mul, Real.exp_log (by positivity)]
      exact pow_le_pow_left₀ (mul_nonneg C0 (zero_le_one.trans g4_one)) (le_max_right _ _) n
    have e2 : (2:ℝ) ^ Module.finrank ℝ (Ed d) ≤ Real.exp (2 * l * Real.log 2 * n) := by
      rw [show Module.finrank ℝ (Ed d) = d by simp, ← Real.exp_log (pow_pos two_pos d), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      rw [div_lt_iff₀ n0] at k1
      have := mul_le_mul_of_nonneg_right k1.le (Real.log_nonneg (one_le_two (α := ℝ)))
      linarith
    rw [ha, add_mul, Real.exp_add]
    exact mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le
  have h3 := h1.trans (ENNReal.ofReal_le_ofReal h2)
  have i1 : Integrable (fun ω : Dt S (Ed d) n => Real.exp (‖dx ω‖ ^ 2 / 16)) (dl ch (sphU (Ed d)) n t) := by
    refine ⟨mE.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact h3.trans_lt ENNReal.ofReal_lt_top
  have h4 : ∫ ω, Real.exp (‖dx ω‖ ^ 2 / 16) ∂(dl ch (sphU (Ed d)) n t) ≤ Real.exp (a * n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun ω => (Real.exp_pos _).le)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h3
  set b := 2 * a * n with hb
  have b0 : 0 ≤ b := by positivity
  have pt (ω : Dt S (Ed d) n) : ‖dx ω‖ ^ (2 * j) ≤ 16 ^ j * (b ^ j + 2 ^ j * j.factorial * (Real.exp (-(b / 2)) * Real.exp (‖dx ω‖ ^ 2 / 16))) := by
    have := pow_exp j (by positivity : 0 ≤ ‖dx ω‖ ^ 2 / 16) b0
    rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)] at this
    linarith
  have i2 : Integrable (fun ω : Dt S (Ed d) n => 16 ^ j * (b ^ j + 2 ^ j * j.factorial * (Real.exp (-(b / 2)) * Real.exp (‖dx ω‖ ^ 2 / 16)))) (dl ch (sphU (Ed d)) n t) :=
    ((integrable_const _).fun_add ((i1.const_mul _).const_mul _)).const_mul _
  have i3 : Integrable (fun ω : Dt S (Ed d) n => ‖dx ω‖ ^ (2 * j)) (dl ch (sphU (Ed d)) n t) :=
    i2.mono' (mQ.pow_const _).aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt ω)
  refine ⟨i3, (integral_mono i3 i2 pt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) ((i1.const_mul _).const_mul _), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have h5 : Real.exp (-(b / 2)) * ∫ ω, Real.exp (‖dx ω‖ ^ 2 / 16) ∂(dl ch (sphU (Ed d)) n t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, hb]
    have : -(2 * a * n / 2) + a * n = 0 := by ring
    rw [this, Real.exp_zero]
  have h6 : (1:ℝ) ≤ (n:ℝ) ^ j := one_le_pow₀ hn
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2 ^ j * j.factorial)
  have h8 : (2:ℝ) ^ j * j.factorial ≤ 2 ^ j * j.factorial * (n:ℝ) ^ j := le_mul_of_one_le_right (by positivity) h6
  have h9 : b ^ j = (2 * a) ^ j * (n:ℝ) ^ j := by rw [hb, mul_pow (2 * a) (n:ℝ)]
  rw [mul_assoc (16 ^ j : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 16 ^ j)
  rw [h9]
  linarith

end Full
