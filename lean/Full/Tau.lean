import Full.Aux1
/-! Scalar identities for the limit law of mark and conditional mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- `lm` as a mean. -/
theorem lm_mean (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) (ψ : S → ℝ → ℝ) : lm π h p ψ = ∫ q, ψ q.1 (√p * q.2) ∂(noisyLaw π h p) := by
  have mg : Measurable fun q : S × ℝ => gm (h q.1) p (√p * q.2) := (gmm_meas ch.meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
  have g0 (q : S × ℝ) : 0 ≤ gm (h q.1) p (√p * q.2) := integral_nonneg fun _ => ch.nn _ _
  rw [noisy_eq ch h0 hp, integral_withDensity_eq_integral_toReal_smul mg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), lm]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [ENNReal.toReal_ofReal (g0 q), smul_eq_mul]

theorem noisy_prob (ch : Chan π h) (p : ℝ) : IsProbabilityMeasure (noisyLaw π h p) := by
  have := ch.prob
  have i1 : IsProbabilityMeasure (markLaw π h) := by
    refine ⟨?_⟩
    rw [markLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ch.int
      (Eventually.of_forall fun p => ch.nn _ _), show ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 from ch.one, ENNReal.ofReal_one]
  unfold noisyLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

/-- Integrability under the limit law. -/
theorem nl_int (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {ψ : S → ℝ → ℝ} (mψ : Measurable (Function.uncurry ψ)) {B : ℝ} (hψ : ∀ m u, |ψ m u| ≤ B * (1 + u ^ 2)) :
    Integrable (fun q : S × ℝ => ψ q.1 (√p * q.2)) (noisyLaw π h p) := by
  have := ch.prob
  have mg : Measurable fun q : S × ℝ => gm (h q.1) p (√p * q.2) := (gmm_meas ch.meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
  have g0 (q : S × ℝ) : 0 ≤ gm (h q.1) p (√p * q.2) := integral_nonneg fun _ => ch.nn _ _
  rw [noisy_eq ch h0 hp, integrable_withDensity_iff_integrable_smul' mg.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((lm_int T.toTam ch.meas (B := 2 * |B|) mψ (fun m u => (hψ m u).trans ?_) hp).1).congr (Eventually.of_forall fun q => by simp only [ENNReal.toReal_ofReal (g0 q), smul_eq_mul])
  have h1 : 1 + u ^ 2 ≤ 2 * (1 + u ^ 4) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  calc B * (1 + u ^ 2) ≤ |B| * (1 + u ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
    _ ≤ |B| * (2 * (1 + u ^ 4)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

/-- Mean of hidden coordinate times score. -/
theorem lm_u (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) :
    lm π h p (fun m u => u * sc h h1 p m u) = p * (lm π h p (fun m u => sc1 h h1 h2 p m u) + lm π h p (fun m u => sc h h1 p m u ^ 2)) := by
  have := ch.prob
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  have b1 (m : S) (u : ℝ) := (hK p m).1.bd u
  have b2 (m : S) (u : ℝ) := (hK p m).2.bd u
  have ms := T.sc_meas p
  have ms1 := T.sc1_meas p
  have i1 := T.nl_int ch h0 hp ms1 (B := K) (fun m u => (b2 m u).trans (by nlinarith [mul_nonneg K0 (sq_nonneg u)]))
  have i2 := T.nl_int ch h0 hp (ψ := fun m u => sc h h1 p m u ^ 2) (ms.pow_const 2) (B := K ^ 2) (fun m u => by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (b1 m u) 2).trans (by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg u)]))
  have e1 : lm π h p (fun m u => sc1 h h1 h2 p m u) + lm π h p (fun m u => sc h h1 p m u ^ 2) = lm π h p fun m u => sc1 h h1 h2 p m u + sc h h1 p m u ^ 2 := by
    rw [lm_mean ch h0 hp, lm_mean ch h0 hp, lm_mean ch h0 hp, ← integral_add i1 i2]
  have s2 : √p * √p = p := Real.mul_self_sqrt h0
  have pos (m : S) (u : ℝ) := (T.gm_pos p m u).ne'
  have C1 (m : S) (u : ℝ) : |gm (h1 m) p u| ≤ Λ := (gm_bl (T.b1 m) p).bd u
  have C2 (m : S) (u : ℝ) : |gm (h2 m) p u| ≤ Λ := (gm_bl (T.b2 m) p).bd u
  have mt : Measurable fun q : S × ℝ => (q.1, √p * q.2) := by fun_prop
  have m1 : Measurable fun q : S × ℝ => gm (h1 q.1) p (√p * q.2) := (gmm_meas T.m1 p).comp mt
  have m2 : Measurable fun q : S × ℝ => gm (h2 q.1) p (√p * q.2) := (gmm_meas T.m2 p).comp mt
  have j1 : Integrable (fun q : S × ℝ => q.2 * gm (h1 q.1) p (√p * q.2)) (π.prod g1) :=
    ((g1_id_int.comp_snd π).norm.mul_const Λ).mono' (measurable_snd.mul m1).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (C1 _ _) (norm_nonneg _))
  have j2 : Integrable (fun q : S × ℝ => gm (h2 q.1) p (√p * q.2)) (π.prod g1) := Integrable.of_bound m2.aestronglyMeasurable Λ (Eventually.of_forall fun q => C2 _ _)
  rw [e1]
  have e2 : lm π h p (fun m u => u * sc h h1 p m u) = √p * ∫ q : S × ℝ, q.2 * gm (h1 q.1) p (√p * q.2) ∂(π.prod g1) := by
    rw [lm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := pos q.1 (√p * q.2)
    simp only [sc]; field_simp
  have e3 : lm π h p (fun m u => sc1 h h1 h2 p m u + sc h h1 p m u ^ 2) = ∫ q : S × ℝ, gm (h2 q.1) p (√p * q.2) ∂(π.prod g1) := by
    rw [lm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := pos q.1 (√p * q.2)
    simp only [sc1]; field_simp; ring
  rw [e2, e3, integral_prod _ j1, integral_prod _ j2]
  have e4 (m : S) : ∫ B, B * gm (h1 m) p (√p * B) ∂g1 = √p * ∫ B, gm (h2 m) p (√p * B) ∂g1 := by
    have mm : Measurable fun B : ℝ => (m, B) := by fun_prop
    rw [← integral_const_mul]
    refine stein (f := fun B => gm (h1 m) p (√p * B)) (f' := fun B => √p * gm (h2 m) p (√p * B)) (fun B => ?_) ?_ ?_ ?_
    · have := (gm_deriv (T.b1 m) (T.d2 m) (T.b2 m) p (√p * B)).comp B ((hasDerivAt_id B).const_mul √p)
      convert! this using 1; ring
    · exact Integrable.of_bound (m1.comp mm).aestronglyMeasurable Λ (Eventually.of_forall fun q => C1 _ _)
    · exact (Integrable.of_bound (m2.comp mm).aestronglyMeasurable Λ (Eventually.of_forall fun q => C2 _ _)).const_mul _
    · exact (g1_id_int.norm.mul_const Λ).mono' (measurable_id.mul (m1.comp mm)).aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (C1 _ _) (norm_nonneg _))
  simp_rw [e4]
  rw [integral_const_mul, ← mul_assoc, s2]

end Smo
end Full
