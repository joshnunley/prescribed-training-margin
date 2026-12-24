import Full.Row1
/-! One fresh row of a smooth channel: posterior score, law of the mark and the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ}

theorem mark_nonempty (π : Measure S) [IsProbabilityMeasure π] : Nonempty S := by
  by_contra hS
  have := measure_univ (μ := π)
  rw [Set.univ_eq_empty_iff.mpr ⟨fun s => hS ⟨s⟩⟩, measure_empty] at this; exact zero_ne_one this

/-- **Posterior score along a fresh row.** -/
theorem Smo.row_score (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      ∫ y, (rw1 E ch).ev σ y * (∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) - sc h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2 ∂(rw1 E ch).P ≤
        ε + A * dv σ p := by
  have := ch.prob
  obtain ⟨A, hA, H⟩ := T.toTam.cav (π := π) T.m0 T.b1 T.m1 hp hε
  refine ⟨A, hA, fun E _ _ _ _ _ σ hσ => le_trans (le_of_eq ?_) (H E σ hσ)⟩
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : sv (fun g => h y.1 g * (h1 y.1 g / h y.1 g)) σ y.2 = sv (h1 y.1) σ y.2 := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have := (T.pos.trans_le (T.lo y.1 ⟪y.2, v⟫)).ne'
    simp only; field_simp
  have e2 := T.po_avg ch hσ (fun g => h1 y.1 g / h y.1 g) y
  rw [e] at e2
  exact congrArg (fun a => sv (h y.1) σ y.2 * (a - sc h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) e2

/-- Average of a test function under the limiting law of the mark and the scaled row value. -/
def lm (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) (ψ : S → ℝ → ℝ) : ℝ := ∫ q, gm (h q.1) p (√p * q.2) * ψ q.1 (√p * q.2) ∂(π.prod g1)

theorem Tam.row_law (T : Tam h c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {ψ : S → ℝ → ℝ} {K L : ℝ}
    (hψ : ∀ m, BL (ψ m) K L) (mψ : Measurable (Function.uncurry ψ)) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      |∫ y, (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn σ⟫ ∂(rw1 E ch).P - lm π h p ψ| ≤ ε + A * dv σ p := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have hK := (hψ m₀).nn
  have hL := (hψ m₀).nn'
  have hC := (T.bl m₀).nn
  have hΛ := (T.bl m₀).nn'
  have mh : Measurable (Function.uncurry h) := ch.meas
  set B := C * L + K * Λ with hB
  have B0 : 0 ≤ B := by positivity
  set R := 18 * (C * Λ) with hR
  have R0 : 0 ≤ R := by positivity
  set δ := ε / (2 * (K + B + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have hδ1 : (K + B) * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set η := ε * δ / (K * R + 1) with hη
  have η0 : 0 < η := by positivity
  have hη1 : K * R * η ≤ ε * δ := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_pos hε δ0]
  refine ⟨K * ((R / (2 * η) + 2 * Λ ^ 2) / (4 * δ)) + B / (4 * δ), by positivity, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  have hd := hσ.ball.mn_dv p
  have d0 := dv_nonneg σ p
  set m := mn σ with hm
  have k1 := svm_meas (E := E) mh σ
  have k3 : Measurable fun y : S × E => gm (h y.1) p ⟪y.2, m⟫ := (gmm_meas mh p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, m⟫))
  have k5 : Measurable fun y : S × E => ψ y.1 ⟪y.2, m⟫ := mψ.comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, m⟫))
  have i1 : Integrable (fun y : S × E => sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫) (π.prod (stdGaussian E)) :=
    Integrable.of_bound (k1.mul k5).aestronglyMeasurable (C * K) (Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul (avg_bd fun v => (T.bl y.1).bd _) ((hψ y.1).bd _) (norm_nonneg _) hC)
  have i2 : Integrable (fun y : S × E => gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫) (π.prod (stdGaussian E)) :=
    Integrable.of_bound (k3.mul k5).aestronglyMeasurable (C * K) (Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul (avg_bd fun v => (T.bl y.1).bd _) ((hψ y.1).bd _) (norm_nonneg _) hC)
  -- replace the posterior average of the density
  have s1 : |∫ y : S × E, sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E)) -
      ∫ y : S × E, gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E))| ≤
        K * (δ + (R * (η + dv σ p / (2 * η)) + 2 * Λ ^ 2 * dv σ p) / (4 * δ)) := by
    rw [← integral_sub i1 i2]
    have mq : Measurable fun y : S × E => (sv (h y.1) σ y.2 - gm (h y.1) p ⟪y.2, m⟫) ^ 2 := (k1.sub k3).pow_const 2
    have bq (y : S × E) : |(sv (h y.1) σ y.2 - gm (h y.1) p ⟪y.2, m⟫) ^ 2| ≤ (C + C) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (avg_bd fun v => (T.bl y.1).bd _) (avg_bd fun v => (T.bl y.1).bd _))) 2
    have iq : Integrable (fun y : S × E => (sv (h y.1) σ y.2 - gm (h y.1) p ⟪y.2, m⟫) ^ 2) (π.prod (stdGaussian E)) :=
      Integrable.of_bound mq.aestronglyMeasurable ((C + C) ^ 2) (Eventually.of_forall bq)
    have h3 := norm_integral_le_of_norm_le (μ := π.prod (stdGaussian E))
      (f := fun y : S × E => sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫ - gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫)
      (((integrable_const δ).fun_add (iq.div_const (4 * δ))).const_mul K) (Eventually.of_forall fun y => by
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul ((hψ y.1).bd _) (lin_abs δ0) (norm_nonneg _) hK)
    refine h3.trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (iq.div_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have h5 : ∫ y : S × E, (sv (h y.1) σ y.2 - gm (h y.1) p ⟪y.2, m⟫) ^ 2 ∂(π.prod (stdGaussian E)) ≤ R * (η + dv σ p / (2 * η)) + 2 * Λ ^ 2 * dv σ p :=
      pair_int mq bq fun s => gapp (T.bl s) hσ hp η0
    have h6 := div_le_div_of_nonneg_right h5 (by positivity : 0 ≤ 4 * δ)
    rw [← integral_div] at h6
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) hK
  -- compare the two Gaussian widths
  have F (s : S) : BL (fun u => gm (h s) p u * ψ s u) (C * K) B := by
    have := (gm_bl (T.bl s) p).mul (hψ s); exact this
  have mF : Measurable fun q : S × ℝ => gm (h q.1) p q.2 * ψ q.1 q.2 := (gmm_meas mh p).mul mψ
  have s2 : |∫ y : S × E, gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E)) - lm π h p ψ| ≤ B * (δ + dv σ p / (4 * δ)) := by
    have mm (s : S) : Measurable fun u => gm (h s) p u * ψ s u := mF.comp measurable_prodMk_left
    have e1 : ∫ y : S × E, gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E)) =
        ∫ s, ∫ b, gm (h s) p (‖m‖ * b) * ψ s (‖m‖ * b) ∂g1 ∂π := by
      rw [integral_prod _ i2]
      exact integral_congr_ae (Eventually.of_forall fun s => inner_any m (mm s))
    have j (a : ℝ) : Integrable (fun q : S × ℝ => gm (h q.1) p (a * q.2) * ψ q.1 (a * q.2)) (π.prod g1) :=
      Integrable.of_bound (mF.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, a * q.2))).aestronglyMeasurable (C * K) (Eventually.of_forall fun q => (F q.1).bd _)
    have j' (a : ℝ) (s : S) : Integrable (fun b : ℝ => gm (h s) p (a * b) * ψ s (a * b)) g1 :=
      Integrable.of_bound ((mm s).comp (by fun_prop : Measurable fun b : ℝ => a * b)).aestronglyMeasurable (C * K) (Eventually.of_forall fun q => (F s).bd _)
    rw [e1, lm, integral_prod _ (j _), ← integral_sub (j ‖m‖).integral_prod_left (j √p).integral_prod_left]
    refine avg_bd fun s => ?_
    rw [← integral_sub (j' _ s) (j' _ s)]
    have w : |‖m‖ - √p| ≤ δ + dv σ p / (4 * δ) := by
      have e2 : ‖m‖ = √(‖m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      rw [e2]
      refine (sqrt_diff (by positivity) h0).trans ((lin_sqrt (abs_nonneg _) δ0).trans ?_)
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hd (by positivity))
    have h4 := norm_integral_le_of_norm_le (μ := g1) (f := fun b : ℝ => gm (h s) p (‖m‖ * b) * ψ s (‖m‖ * b) - gm (h s) p (√p * b) * ψ s (√p * b))
      (abs_g1_int.const_mul (B * (δ + dv σ p / (4 * δ)))) (Eventually.of_forall fun b => by
        refine ((F s).lip _ _).trans ?_
        rw [← sub_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w B0) (abs_nonneg _))
    rw [integral_const_mul] at h4
    exact h4.trans (mul_le_of_le_one_right (by positivity) abs_g1)
  have tri := abs_sub_le (∫ y : S × E, sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E)))
    (∫ y : S × E, gm (h y.1) p ⟪y.2, m⟫ * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E))) (lm π h p ψ)
  have e : (fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, m⟫) = fun y => sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫ := rfl
  have goal : |∫ y : S × E, sv (h y.1) σ y.2 * ψ y.1 ⟪y.2, m⟫ ∂(π.prod (stdGaussian E)) - lm π h p ψ| ≤
      ε + (K * ((R / (2 * η) + 2 * Λ ^ 2) / (4 * δ)) + B / (4 * δ)) * dv σ p := by
    refine tri.trans ((add_le_add s1 s2).trans ?_)
    have a1 : K * (R * η / (4 * δ)) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have a2 : K * (δ + (R * (η + dv σ p / (2 * η)) + 2 * Λ ^ 2 * dv σ p) / (4 * δ)) + B * (δ + dv σ p / (4 * δ)) =
        (K + B) * δ + K * (R * η / (4 * δ)) + (K * ((R / (2 * η) + 2 * Λ ^ 2) / (4 * δ)) + B / (4 * δ)) * dv σ p := by ring
    rw [a2]; linarith
  exact goal

theorem Smo.rg_lip (T : Smo h h1 h2 c C Λ) (h0 : 0 ≤ p) (hp : p ≤ 1) : ∃ K, 0 ≤ K ∧ ∀ m u w, |rg h h1 p m u - rg h h1 p m w| ≤ K * |u - w| := by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  refine ⟨1 + K, by positivity, fun m u w => ?_⟩
  have e : rg h h1 p m u - rg h h1 p m w = (u - w) + (1 - p) * (sc h h1 p m u - sc h h1 p m w) := by unfold rg; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  have := mul_le_mul (by linarith : 1 - p ≤ 1) ((hK p m).1.lip u w) (abs_nonneg _) zero_le_one
  linarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Ex.po_mn_meas (e : Ex E) (σ : Measure E) [IsProbabilityMeasure σ] : Measurable fun ω => mn (e.po σ ω) := by
  have hk := e.po_meas σ
  let κ : Kernel e.Ω E := ⟨e.po σ, hk⟩
  have : IsMarkovKernel κ := ⟨fun ω => e.po_prob ω⟩
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := fun _ v => v) measurable_snd.stronglyMeasurable).measurable

/-- Squares are integrable against the law of the row. -/
theorem Tam.sq_int (T : Tam h c C Λ) (ch : Chan π h) {σ : Measure E} (hσ : Sph σ) {F : S × E → ℝ} (mF : Measurable F) {B : ℝ}
    (hF : ∀ y, |F y| ≤ B * (1 + ‖y.2‖)) : Integrable (fun y => (rw1 E ch).ev σ y * F y ^ 2) (rw1 E ch).P := by
  have := ch.prob
  have := hσ.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have i : Integrable (fun y : S × E => C * (B ^ 2 * (2 * (1 + ‖y.2‖ ^ 2)))) (π.prod (stdGaussian E)) :=
    ((((integrable_const 1).fun_add (norm_sq_int.comp_snd π)).const_mul 2).const_mul _).const_mul _
  have mm : Measurable fun y : S × E => (rw1 E ch).ev σ y * F y ^ 2 := ((rw1 E ch).ev_meas σ).mul (mF.pow_const 2)
  refine i.mono' mm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have s := T.rev_rng ch hσ y
  rw [norm_mul, Real.norm_of_nonneg (T.pos.le.trans s.1), norm_pow]
  refine mul_le_mul s.2 ?_ (by positivity) (T.bl m₀).nn
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hF y) 2
  refine h1.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - ‖y.2‖)]) (sq_nonneg _)

end

/-- Exchanging the argument of a Lipschitz test in a weighted average. -/
theorem weight_lip {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V W R : Z → ℝ} {F : Z → ℝ → ℝ} {K L : ℝ} (hL : 0 ≤ L)
    (mV : Measurable V) (m1 : Measurable fun y => F y (W y)) (m2 : Measurable fun y => F y (R y)) (V0 : ∀ y, 0 ≤ V y) (V1 : ∀ y, V y ≤ C)
    (hF : ∀ y, BL (F y) K L) (isq : Integrable (fun y => V y * (W y - R y) ^ 2) μ) {δ : ℝ} (δ0 : 0 < δ) :
    |∫ y, V y * F y (W y) ∂μ - ∫ y, V y * F y (R y) ∂μ| ≤ L * (C * δ + (∫ y, V y * (W y - R y) ^ 2 ∂μ) / (4 * δ)) := by
  have ib {G : Z → ℝ} (mG : Measurable G) (hG : ∀ y, |G y| ≤ K) : Integrable (fun y => V y * G y) μ :=
    Integrable.of_bound (mV.mul mG).aestronglyMeasurable (C * K) (Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_of_nonneg (V0 y)]; exact mul_le_mul (V1 y) (hG y) (norm_nonneg _) ((V0 y).trans (V1 y)))
  have i1 := ib m1 fun y => (hF y).bd _
  have i2 := ib m2 fun y => (hF y).bd _
  rw [← integral_sub i1 i2]
  have h3 := norm_integral_le_of_norm_le (μ := μ) (f := fun y => V y * F y (W y) - V y * F y (R y))
    (((integrable_const (C * δ)).fun_add (isq.div_const (4 * δ))).const_mul L) (Eventually.of_forall fun y => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (V0 y)]
      have b1 := ((hF y).lip (W y) (R y)).trans (mul_le_mul_of_nonneg_left (lin_abs δ0) hL)
      refine (mul_le_mul_of_nonneg_left b1 (V0 y)).trans ?_
      have b2 := mul_le_mul_of_nonneg_right (V1 y) (mul_nonneg hL δ0.le)
      have e5 : V y * (L * (δ + (W y - R y) ^ 2 / (4 * δ))) = V y * (L * δ) + L * (V y * (W y - R y) ^ 2 / (4 * δ)) := by ring
      rw [e5]; linarith)
  refine h3.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const _) (isq.div_const _), integral_div]
  simp

/-- **Law of the mark and the posterior mean along a fresh row.** -/
theorem Smo.row_test (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {ψ : S → ℝ → ℝ} {K L : ℝ}
    (hψ : ∀ m, BL (ψ m) K L) (mψ : Measurable (Function.uncurry ψ)) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      |∫ y, (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ∂(rw1 E ch).P - lm π h p fun m u => ψ m (rg h h1 p m u)| ≤ ε + A * dv σ p := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have hK := (hψ m₀).nn
  have hL := (hψ m₀).nn'
  have hC := (T.bl m₀).nn
  obtain ⟨R, R0, hR⟩ := T.rg_lip h0 hp
  obtain ⟨A1, hA1, H1⟩ := T.toTam.row_law ch h0 hp (ψ := fun m u => ψ m (rg h h1 p m u)) (fun m => (hψ m).comp (hR m))
    (mψ.comp (measurable_fst.prodMk (T.rg_meas p))) (half_pos hε)
  set δ := ε / (4 * (L * C + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have hδ1 : L * (C * δ) ≤ ε / 4 := by
    rw [hδ, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hL hC]
  obtain ⟨A2, hA2, H2⟩ := T.row_mean ch h0 hp (by positivity : 0 < ε * δ / (L + 1))
  have hη1 : L * (ε * δ / (L + 1) / (4 * δ)) ≤ ε / 4 := by
    have : L * (ε * δ / (L + 1) / (4 * δ)) = ε / 4 * (L / (L + 1)) := by field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨A1 + L * (A2 / (4 * δ)), by positivity, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  set m := mn σ with hm
  have mw : Measurable fun y : S × E => ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := measurable_snd.inner ((rw1 E ch).po_mn_meas σ)
  have mr : Measurable fun y : S × E => rg h h1 p y.1 ⟪y.2, m⟫ := (T.rg_meas p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, m⟫))
  have me : Measurable fun y : S × E => (rw1 E ch).ev σ y := (rw1 E ch).ev_meas σ
  have rng (y : S × E) := T.rev_rng ch hσ y
  have en (y : S × E) : 0 ≤ (rw1 E ch).ev σ y := T.pos.le.trans (rng y).1
  obtain ⟨Kr, Kr0, hKr⟩ := T.sc_bl
  have isq : Integrable (fun y : S × E => (rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, m⟫) ^ 2) (π.prod (stdGaussian E)) := by
    refine T.sq_int ch hσ (mw.sub mr) (B := 2 + Kr) fun y => ?_
    have a1 : |⟪y.2, mn ((rw1 E ch).po σ y)⟫| ≤ ‖y.2‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm ((rw1 E ch).po_sph hσ y).ball))
    have a2 : |⟪y.2, m⟫| ≤ ‖y.2‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm hσ.ball))
    have a3 : |rg h h1 p y.1 ⟪y.2, m⟫| ≤ ‖y.2‖ + Kr := by
      refine (abs_add_le _ _).trans (add_le_add a2 ?_)
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ((hKr p y.1).1.bd _)
    have := norm_nonneg y.2
    refine (abs_sub _ _).trans ((add_le_add a1 a3).trans ?_)
    nlinarith [mul_nonneg Kr0 this]
  have s0 := weight_lip (C := C) hL me (F := fun y : S × E => ψ y.1) (mψ.comp (measurable_fst.prodMk mw)) (mψ.comp (measurable_fst.prodMk mr)) en (fun y => (rng y).2)
    (fun y => hψ y.1) isq δ0
  have s1 := s0.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right (H2 E σ hσ) (by positivity : 0 ≤ 4 * δ))) hL)
  have s2 := H1 E σ hσ
  have tri := abs_sub_le (∫ y : S × E, (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ∂(π.prod (stdGaussian E)))
    (∫ y : S × E, (rw1 E ch).ev σ y * ψ y.1 (rg h h1 p y.1 ⟪y.2, m⟫) ∂(π.prod (stdGaussian E))) (lm π h p fun m u => ψ m (rg h h1 p m u))
  refine tri.trans ((add_le_add s1 s2).trans ?_)
  have e6 : L * (C * δ + (ε * δ / (L + 1) + A2 * dv σ p) / (4 * δ)) + (ε / 2 + A1 * dv σ p) =
      L * (C * δ) + L * (ε * δ / (L + 1) / (4 * δ)) + ε / 2 + (A1 + L * (A2 / (4 * δ))) * dv σ p := by ring
  rw [e6]; linarith

end Full
