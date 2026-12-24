import Full.Model
/-! The scalar information function of the paper is the function used in the proofs. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}

/-- Law of the mark `M` and the noisy margin `√q G + √(1 - q) N`. -/
def noisyLaw (π : Measure S) (h : S → ℝ → ℝ) (q : ℝ) : Measure (S × ℝ) :=
  ((markLaw π h).prod g1).map fun p => (p.1.1, √q * p.1.2 + √(1 - q) * p.2)

/-- The noisy margin and the margin, exchanged. -/
theorem swap_law {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (g1.prod g1).map (fun p : ℝ × ℝ => (√q * p.1 + √(1 - q) * p.2, p.1)) =
      (g1.prod g1).map fun p : ℝ × ℝ => (p.1, √q * p.1 + √(1 - q) * p.2) := by
  have hq := Real.sq_sqrt h0
  have hq' := Real.sq_sqrt (sub_nonneg.mpr h1)
  have := pair_map (μ := g1.prod g1) (X := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (Y := fun p => p.1) (by fun_prop) (by fun_prop)
    (r := √q) (by rw [hq]; exact h1) fun s t => by
      have e (p : ℝ × ℝ) : s * (√q * p.1 + √(1 - q) * p.2) + t * p.1 = (s * √q + t) * p.1 + (s * √(1 - q)) * p.2 := by ring
      simp_rw [e]
      have e2 : (s * √q + t) ^ 2 + (s * √(1 - q)) ^ 2 = s ^ 2 + 2 * √q * s * t + t ^ 2 := by linear_combination s ^ 2 * hq + s ^ 2 * hq'
      rw [two_cf, e2]
  rwa [hq] at this

theorem noisy_eq (ch : Chan π h) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    noisyLaw π h q = (π.prod g1).withDensity fun y => ENNReal.ofReal (gm (h y.1) q (√q * y.2)) := by
  have := ch.prob
  have mh : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  have m1 : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := by fun_prop
  have mg : Measurable fun y : S × ℝ => ENNReal.ofReal (gm (h y.1) q (√q * y.2)) := by
    have h2 : StronglyMeasurable fun p : (S × ℝ) × ℝ => h p.1.1 (√q * p.1.2 + √(1 - q) * p.2) := (ch.meas.comp m1).stronglyMeasurable
    exact (h2.integral_prod_right' (ν := g1)).measurable.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mh1 : Measurable fun p : (S × ℝ) × ℝ => ENNReal.ofReal (h p.1.1 p.1.2) := mh.comp measurable_fst
  have mF1 : Measurable fun p : (S × ℝ) × ℝ => F (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := hF.comp m1
  rw [noisyLaw, lintegral_map hF m1, markLaw, prod_withDensity_left mh, lintegral_withDensity_eq_lintegral_mul _ mh1 mF1,
    lintegral_withDensity_eq_lintegral_mul _ mg hF]
  have hG : Measurable fun p : (S × ℝ) × ℝ => ENNReal.ofReal (h p.1.1 p.1.2) * F (p.1.1, √q * p.1.2 + √(1 - q) * p.2) :=
    (mh.comp measurable_fst).mul (hF.comp m1)
  have hH : Measurable fun p : (S × ℝ) × ℝ => ENNReal.ofReal (h p.1.1 (√q * p.1.2 + √(1 - q) * p.2)) * F (p.1.1, p.1.2) :=
    (mh.comp m1).mul (hF.comp measurable_fst)
  have e1 : ∫⁻ p : (S × ℝ) × ℝ, ENNReal.ofReal (h p.1.1 p.1.2) * F (p.1.1, √q * p.1.2 + √(1 - q) * p.2) ∂((π.prod g1).prod g1) =
      ∫⁻ p : (S × ℝ) × ℝ, ENNReal.ofReal (h p.1.1 (√q * p.1.2 + √(1 - q) * p.2)) * F (p.1.1, p.1.2) ∂((π.prod g1).prod g1) := by
    rw [lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable, lintegral_prod _ hH.aemeasurable,
      lintegral_prod _ hH.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun m => ?_
    have hK : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (h m p.2) * F (m, p.1) :=
      (mh.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (m, p.2))).mul (hF.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (m, p.1)))
    have h2 := congrArg (fun μ => ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (h m p.2) * F (m, p.1) ∂μ) (swap_law h0 h1)
    beta_reduce at h2
    rw [lintegral_map hK (by fun_prop : Measurable fun p : ℝ × ℝ => (√q * p.1 + √(1 - q) * p.2, p.1)),
      lintegral_map hK (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, √q * p.1 + √(1 - q) * p.2))] at h2
    have hG2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (h m p.1) * F (m, √q * p.1 + √(1 - q) * p.2) :=
      hK.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (√q * p.1 + √(1 - q) * p.2, p.1))
    have hH2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (h m (√q * p.1 + √(1 - q) * p.2)) * F (m, p.1) :=
      hK.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, √q * p.1 + √(1 - q) * p.2))
    rw [lintegral_prod _ hG2.aemeasurable, lintegral_prod _ hH2.aemeasurable] at h2
    exact h2
  refine e1.trans ?_
  rw [lintegral_prod _ hH.aemeasurable]
  have hi : Integrable (fun p : (S × ℝ) × ℝ => h p.1.1 (√q * p.1.2 + √(1 - q) * p.2)) ((π.prod g1).prod g1) :=
    mix_int (W := fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2)) (f := fun p : S × ℝ => h p.1 p.2) m1 (mark_law h0 h1) ch.int
  refine lintegral_congr_ae (hi.prod_right_ae.mono fun y hy => ?_)
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (h y.1 (√q * y.2 + √(1 - q) * z)) := mh.comp (by fun_prop : Measurable fun z : ℝ => (y.1, √q * y.2 + √(1 - q) * z))
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ hm, ← ofReal_integral_eq_lintegral_ofReal hy (Eventually.of_forall fun _ => ch.nn _ _)]
  rfl

/-- `Ψ(q)` is the relative entropy of the mark and the noisy margin from their null law. -/
theorem psi_kl (ch : Chan π h) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : klDiv (noisyLaw π h q) (π.prod g1) = ENNReal.ofReal (Psi π h q) := by
  have := ch.prob
  have g0 (y : S × ℝ) : 0 ≤ gm (h y.1) q (√q * y.2) := integral_nonneg fun _ => ch.nn _ _
  have m1 : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := by fun_prop
  have mg : Measurable fun y : S × ℝ => ENNReal.ofReal (gm (h y.1) q (√q * y.2)) := by
    have h2 : StronglyMeasurable fun p : (S × ℝ) × ℝ => h p.1.1 (√q * p.1.2 + √(1 - q) * p.2) := (ch.meas.comp m1).stronglyMeasurable
    exact (h2.integral_prod_right' (ν := g1)).measurable.ennreal_ofReal
  have i1 : IsProbabilityMeasure (markLaw π h) := by
    refine ⟨?_⟩
    rw [markLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ch.int
      (Eventually.of_forall fun p => ch.nn _ _), show ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 from ch.one, ENNReal.ofReal_one]
  have i2 : IsProbabilityMeasure (noisyLaw π h q) := Measure.isProbabilityMeasure_map m1.aemeasurable
  have ac : noisyLaw π h q ≪ π.prod g1 := by rw [noisy_eq ch h0 h1]; exact withDensity_absolutelyContinuous _ _
  have rn : (noisyLaw π h q).rnDeriv (π.prod g1) =ᵐ[π.prod g1] fun y => ENNReal.ofReal (gm (h y.1) q (√q * y.2)) := by
    rw [noisy_eq ch h0 h1]; exact Measure.rnDeriv_withDensity _ mg
  rw [klDiv_eq_lintegral_klFun_of_ac ac, ch.psi_eq h0 h1, ofReal_integral_eq_lintegral_ofReal (ch.psi_int h0 h1)
    (Eventually.of_forall fun y => klFun_nonneg (g0 y))]
  refine lintegral_congr_ae (rn.mono fun y hy => ?_)
  simp only [hy, ENNReal.toReal_ofReal (g0 y)]

end Full
