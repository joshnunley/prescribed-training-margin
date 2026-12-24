import Full.Gib
/-! A coupling whose second variable is independent of a parameter. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X] {α : Measure A} {β : Measure X} {c : X → X → ℝ≥0∞} {C δ : ℝ≥0∞}

/-- **Transport with a parameter.** The density `f` is on pairs, and the new second variable is independent of the first one. -/
theorem TC.ind [IsProbabilityMeasure α] [IsProbabilityMeasure β] (h : TC β c C δ) (mc : Measurable (Function.uncurry c)) {f : A × X → ℝ} (mf : Measurable f) (f0 : ∀ q, 0 ≤ f q)
    (f1 : ∫⁻ q, ENNReal.ofReal (f q) ∂(α.prod β) = 1) :
    ∃ (Γ : Measure ((A × X) × X)) (α' : Measure A), IsProbabilityMeasure Γ ∧ IsProbabilityMeasure α' ∧ Γ.map Prod.fst = (α.prod β).withDensity (fun q => ENNReal.ofReal (f q)) ∧
      Γ.map (fun q => (q.1.1, q.2)) = α'.prod β ∧ ∫⁻ q, c q.1.2 q.2 ∂Γ ≤ C * Ent (α.prod β) f + δ := by
  obtain ⟨g, k, mg, g0, g1, mk, k0, k1, e⟩ := split (μ := α) (ν := β) (A := Unit) (f := fun _ => f) (mf.comp measurable_snd) (fun _ => f0) fun _ => f1
  have mg' : Measurable (g ()) := mg.comp measurable_prodMk_left
  have mk' : Measurable (Function.uncurry fun a => k ((), a)) := mk.comp (by fun_prop : Measurable fun q : A × X => (((), q.1), q.2))
  obtain ⟨K, hK, K1, K2⟩ := h A (fun a => k ((), a)) mk' (fun a => k0 ((), a)) fun a => k1 ((), a)
  have mo := mf.ennreal_ofReal
  set ν := (α.prod β).withDensity fun q => ENNReal.ofReal (f q) with hν
  have pν : IsProbabilityMeasure ν := ⟨by rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, f1]⟩
  set α' := α.withDensity fun a => ENNReal.ofReal (g () a) with hα'
  have pα : IsProbabilityMeasure α' := ⟨by rw [hα', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, g1]⟩
  have int {F : (A × X) × X → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(ν ⊗ₘ K) =
      ∫⁻ a, ENNReal.ofReal (g () a) * ∫⁻ x, ENNReal.ofReal (k ((), a) x) * ∫⁻ y, F ((a, x), y) ∂(K (a, x)) ∂β ∂α := by
    have m1 := mF.lintegral_kernel_prod_right' (κ := K)
    rw [Measure.lintegral_compProd mF, hν, lintegral_withDensity_eq_lintegral_mul _ mo m1, lintegral_prod _ (mo.mul m1).aemeasurable]
    refine lintegral_congr_ae ((e ()).mono fun a ha => ?_)
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ha.mono fun x hx => ?_)
    simp only [Pi.mul_apply]
    rw [hx, ENNReal.ofReal_mul (g0 _ _), mul_assoc]
  refine ⟨ν ⊗ₘ K, α', inferInstance, pα, Measure.fst_compProd ν K, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    have mm : Measurable fun q : (A × X) × X => (q.1.1, q.2) := by fun_prop
    rw [lintegral_map mG mm]
    refine (int (F := fun q => G (q.1.1, q.2)) (mG.comp mm)).trans ?_
    rw [lintegral_prod _ mG.aemeasurable, hα', lintegral_withDensity_eq_lintegral_mul _ mg'.ennreal_ofReal mG.lintegral_prod_right']
    refine lintegral_congr fun a => ?_
    simp only [Pi.mul_apply]
    rw [K1 a (fun y => G (a, y)) (mG.comp measurable_prodMk_left)]
  · have mgE : Measurable fun a => ENNReal.ofReal (g () a) * Ent β (k ((), a)) := by
      have : Measurable fun a => Ent β (k ((), a)) := by
        unfold Ent
        exact ((measurable_klFun.comp mk').ennreal_ofReal).lintegral_prod_right'
      exact mg'.ennreal_ofReal.mul this
    have mcE : Measurable fun a => C * (ENNReal.ofReal (g () a) * Ent β (k ((), a))) := mgE.const_mul C
    have mkf : Measurable fun q => ENNReal.ofReal (klFun (f q)) := (measurable_klFun.comp mf).ennreal_ofReal
    have mcc : Measurable fun q : (A × X) × X => c q.1.2 q.2 := mc.comp (by fun_prop : Measurable fun q : (A × X) × X => (q.1.2, q.2))
    rw [int mcc]
    calc ∫⁻ a, ENNReal.ofReal (g () a) * ∫⁻ x, ENNReal.ofReal (k ((), a) x) * ∫⁻ y, c x y ∂(K (a, x)) ∂β ∂α
        ≤ ∫⁻ a, (C * (ENNReal.ofReal (g () a) * Ent β (k ((), a))) + ENNReal.ofReal (g () a) * δ) ∂α := by
          refine lintegral_mono fun a => (mul_le_mul_right (K2 a) _).trans (le_of_eq ?_)
          ring
      _ = C * ∫⁻ a, ENNReal.ofReal (g () a) * Ent β (k ((), a)) ∂α + δ := by
          rw [lintegral_add_left mcE, lintegral_const_mul _ mgE, lintegral_mul_const _ mg'.ennreal_ofReal, g1, one_mul]
      _ ≤ C * Ent (α.prod β) f + δ := by
          gcongr
          rw [Ent, lintegral_prod _ mkf.aemeasurable]
          refine lintegral_mono_ae ((e ()).mono fun a ha => ?_)
          have mka : Measurable (k ((), a)) := mk'.comp measurable_prodMk_left
          refine le_trans ?_ (le_of_eq (lintegral_congr_ae (ha.mono fun x hx => by rw [hx])).symm)
          exact le_trans le_add_self (ent_scale mka (k0 ((), a)) (k1 ((), a)) (g0 () a))

end Full
