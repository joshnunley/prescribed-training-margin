import Full.Tg2
import Full.Dis
/-! A coupling of a law with the image of a reference law, from a bound for the logarithm of the density. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {X : Type} [MeasurableSpace X]

theorem TC.mono {μ : Measure X} {c : X → X → ℝ≥0∞} {C C' δ δ' : ℝ≥0∞} (h : TC μ c C δ) (hC : C ≤ C') (hδ : δ ≤ δ') : TC μ c C' δ' := by
  intro A _ f mf f0 f1
  obtain ⟨K, hK, K1, K2⟩ := h A f mf f0 f1
  exact ⟨K, hK, K1, fun a => (K2 a).trans (by gcongr)⟩

/-- **Coupling with an image of the reference law.** -/
theorem cpl_gen {Q : Measure X} [IsProbabilityMeasure Q] {c : X → X → ℝ≥0∞} {C δ : ℝ≥0∞} (tc : TC Q c C δ) (mc : Measurable (Function.uncurry c)) {Θ : X → X} (mΘ : Measurable Θ)
    {β : Measure X} {Λ f g : X → ℝ} (mΛ : Measurable Λ) (hΘ : Q.map Θ = β.withDensity fun x => ENNReal.ofReal (Real.exp (Λ x))) (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x)
    {P : Measure X} [IsProbabilityMeasure P] (hP : P = β.withDensity fun x => ENNReal.ofReal (f x)) (hg : ∀ᵐ x ∂β, 0 < f x → Real.log (f x) - Λ x ≤ g x) {V : ℝ} (h : Mb P g V) :
    ∃ Γ : Measure (X × X), IsProbabilityMeasure Γ ∧ Γ.map (fun q => Θ q.1) = P ∧ Γ.map Prod.snd = Q ∧ ∫⁻ q, c q.1 q.2 ∂Γ ≤ C * ENNReal.ofReal V + δ := by
  let F (x : X) : ℝ := f (Θ x) * Real.exp (-Λ (Θ x))
  have mF : Measurable F := (mf.comp mΘ).mul (Real.measurable_exp.comp (mΛ.comp mΘ).neg)
  have F0 (x) : 0 ≤ F x := mul_nonneg (f0 _) (Real.exp_pos _).le
  have mo : Measurable fun x => ENNReal.ofReal (f x) := mf.ennreal_ofReal
  have me : Measurable fun x => ENNReal.ofReal (Real.exp (Λ x)) := (Real.measurable_exp.comp mΛ).ennreal_ofReal
  have key {G : X → ℝ≥0∞} (mG : Measurable G) : ∫⁻ x, ENNReal.ofReal (F x) * G (Θ x) ∂Q = ∫⁻ y, G y ∂P := by
    have m1 : Measurable fun y => ENNReal.ofReal (f y * Real.exp (-Λ y)) * G y := (mf.mul (Real.measurable_exp.comp mΛ.neg)).ennreal_ofReal.mul mG
    have e1 : ∫⁻ x, ENNReal.ofReal (F x) * G (Θ x) ∂Q = ∫⁻ y, ENNReal.ofReal (f y * Real.exp (-Λ y)) * G y ∂(Q.map Θ) := (lintegral_map m1 mΘ).symm
    rw [e1, hΘ, lintegral_withDensity_eq_lintegral_mul _ me m1, hP, lintegral_withDensity_eq_lintegral_mul _ mo mG]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have F1 : ∫⁻ x, ENNReal.ofReal (F x) ∂Q = 1 := by
    have := key (G := fun _ => 1) measurable_const
    simpa using this
  have mFo : Measurable fun x => ENNReal.ofReal (F x) := mF.ennreal_ofReal
  have hd : (Q.withDensity fun x => ENNReal.ofReal (F x)).map Θ = P := by
    refine Measure.ext_of_lintegral _ fun G mG => ?_
    have m2 : Measurable fun x => G (Θ x) := mG.comp mΘ
    rw [lintegral_map mG mΘ, lintegral_withDensity_eq_lintegral_mul _ mFo m2]
    exact key mG
  have hg' : ∀ᵐ x ∂Q, 0 < F x → Real.log (F x) ≤ g (Θ x) := by
    have h1 : ∀ᵐ y ∂(Q.map Θ), 0 < f y → Real.log (f y) - Λ y ≤ g y := by rw [hΘ]; exact (withDensity_absolutelyContinuous _ _).ae_le hg
    refine (ae_of_ae_map mΘ.aemeasurable h1).mono fun x hx hF => ?_
    have fp : 0 < f (Θ x) := by
      rcases (f0 (Θ x)).eq_or_lt with h2 | h2
      · simp only [F, ← h2, zero_mul, lt_irrefl] at hF
      · exact h2
    have := hx fp
    simp only [F]
    rw [Real.log_mul fp.ne' (Real.exp_pos _).ne', Real.log_exp]; linarith
  have hE : Ent Q F ≤ ENNReal.ofReal V := ent_log mF F0 rfl F1 hg' (h.map mΘ hd)
  obtain ⟨K, hK, K1, K2⟩ := tc Unit (fun _ => F) (mF.comp measurable_snd) (fun _ => F0) fun _ => F1
  have mu : Measurable fun x : X => ((), x) := measurable_prodMk_left
  have p1 : IsProbabilityMeasure (Q.withDensity fun x => ENNReal.ofReal (F x)) := ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, F1]⟩
  have LL {G : X × X → ℝ≥0∞} (mG : Measurable G) : ∫⁻ q, G q ∂((Q.withDensity fun x => ENNReal.ofReal (F x)) ⊗ₘ (K.comap _ mu)) = ∫⁻ x, ENNReal.ofReal (F x) * ∫⁻ y, G (x, y) ∂(K ((), x)) ∂Q := by
    have m3 : Measurable fun x => ∫⁻ y, G (x, y) ∂(K.comap _ mu x) := mG.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd mG, lintegral_withDensity_eq_lintegral_mul _ mFo m3]; rfl
  refine ⟨(Q.withDensity fun x => ENNReal.ofReal (F x)) ⊗ₘ (K.comap _ mu), inferInstance, ?_, ?_, ?_⟩
  · have h1 := Measure.map_map (μ := (Q.withDensity fun x => ENNReal.ofReal (F x)) ⊗ₘ (K.comap _ mu)) mΘ measurable_fst
    have h2 : ((Q.withDensity fun x => ENNReal.ofReal (F x)) ⊗ₘ (K.comap _ mu)).map Prod.fst = Q.withDensity fun x => ENNReal.ofReal (F x) := Measure.fst_compProd _ _
    rw [h2, hd] at h1
    exact h1.symm
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    have h3 : Measurable fun q : X × X => G q.2 := mG.comp measurable_snd
    rw [lintegral_map mG measurable_snd, LL h3]
    exact K1 () G mG
  · refine (LL mc).le.trans ((K2 ()).trans ?_)
    gcongr
end Full
