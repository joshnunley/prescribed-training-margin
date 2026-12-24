import Full.Fin7
/-! Joint law of the direction and the data, and posterior means of coarser data. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Ex
variable (e : Ex E) {ρ : Measure E}

/-- Joint law of the direction and the data. -/
def jl (ρ : Measure E) : Measure (E × e.Ω) := (ρ.prod e.P).withDensity fun q => ENNReal.ofReal (e.L q.2 q.1)

theorem jl_dens : Measurable fun q : E × e.Ω => ENNReal.ofReal (e.L q.2 q.1) := (e.meas.comp measurable_swap).ennreal_ofReal

/-- Direction first. -/
theorem jl_lint (hρ : Sph ρ) {F : E × e.Ω → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(e.jl ρ) = ∫⁻ v, ∫⁻ ω, F (v, ω) ∂(e.tr v) ∂ρ := by
  have := hρ.prob
  rw [jl, lintegral_withDensity_eq_lintegral_mul _ e.jl_dens mF, lintegral_prod _ (e.jl_dens.mul mF).aemeasurable]
  refine lintegral_congr fun v => ?_
  have m1 : Measurable fun ω => F (v, ω) := mF.comp measurable_prodMk_left
  rw [tr, lintegral_withDensity_eq_lintegral_mul _ ((e.meas_left v).ennreal_ofReal) m1]
  rfl

theorem jl_prob (hρ : Sph ρ) : IsProbabilityMeasure (e.jl ρ) := by
  have := hρ.prob
  refine ⟨?_⟩
  have h1 := e.jl_lint hρ (F := fun _ => 1) measurable_const
  rw [lintegral_one] at h1
  rw [h1, lintegral_congr_ae (g := fun _ => 1) (hρ.nm.mono fun v hv => ?_), lintegral_one, measure_univ]
  have := e.tr_prob hv
  simp only [lintegral_one, measure_univ]

/-- Data first. -/
theorem jl_po (hρ : Sph ρ) {F : E × e.Ω → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(e.jl ρ) = ∫⁻ ω, ∫⁻ v, F (v, ω) ∂(e.po ρ ω) ∂(e.law ρ) := by
  have := hρ.prob
  have := e.pk_markov hρ
  have mI : Measurable fun ω => ∫⁻ v, F (v, ω) ∂(e.po ρ ω) := (mF.comp measurable_swap).lintegral_kernel_prod_right' (κ := e.pk ρ)
  rw [jl, lintegral_withDensity_eq_lintegral_mul _ e.jl_dens mF, lintegral_prod_symm _ (e.jl_dens.mul mF).aemeasurable, law,
    lintegral_withDensity_eq_lintegral_mul _ (e.ev_meas ρ).ennreal_ofReal mI]
  refine lintegral_congr_ae ((e.good hρ).mono fun ω hi => ?_)
  have mL : Measurable fun v => ENNReal.ofReal (e.L ω v) := (e.meas_right ω).ennreal_ofReal
  have mF' : Measurable fun v => F (v, ω) := mF.comp measurable_prodMk_right
  simp only [Pi.mul_apply]
  by_cases h0 : 0 < e.ev ρ ω
  · rw [e.po_pos h0, lintegral_withDensity_eq_lintegral_mul _ (((e.meas_right ω).const_mul _).ennreal_ofReal) mF', ← lintegral_const_mul _ ((((e.meas_right ω).const_mul _).ennreal_ofReal).mul mF')]
    refine lintegral_congr fun v => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul h0.le, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  · have h1 : e.ev ρ ω = 0 := le_antisymm (not_lt.mp h0) (e.ev_nn ρ ω)
    have h2 := (integral_eq_zero_iff_of_nonneg (e.nn ω) hi).mp h1
    rw [h1, ENNReal.ofReal_zero, zero_mul, lintegral_congr_ae (g := fun _ => 0) (h2.mono fun v hv => ?_), lintegral_zero]
    have : e.L ω v = 0 := hv
    simp only [this, ENNReal.ofReal_zero, zero_mul]

theorem jl_map_fst (hρ : Sph ρ) : (e.jl ρ).map Prod.fst = ρ := by
  have := hρ.prob
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : E × e.Ω => F q.1 := mF.comp measurable_fst
  rw [lintegral_map mF measurable_fst, e.jl_lint hρ m1]
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have := e.tr_prob hv
  simp only [lintegral_const, measure_univ, mul_one]

theorem jl_map_snd (hρ : Sph ρ) : (e.jl ρ).map Prod.snd = e.law ρ := by
  have := hρ.prob
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : E × e.Ω => F q.2 := mF.comp measurable_snd
  rw [lintegral_map mF measurable_snd, e.jl_po hρ m1]
  refine lintegral_congr fun ω => ?_
  have := (e.po_sph hρ ω).prob
  simp only [lintegral_const, measure_univ, mul_one]

/-- The joint law as a product of the law of the data and the posterior law. -/
theorem jl_eq (hρ : Sph ρ) [SFinite ρ] [IsMarkovKernel (e.pk ρ)] [IsProbabilityMeasure (e.law ρ)] : e.jl ρ = (e.law ρ ⊗ₘ e.pk ρ).map Prod.swap := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : e.Ω × E => F q.swap := mF.comp measurable_swap
  rw [e.jl_po hρ mF, lintegral_map mF measurable_swap, Measure.lintegral_compProd m1]
  rfl

theorem jl_nm (hρ : Sph ρ) : ∀ᵐ q ∂(e.jl ρ), ‖q.1‖ = 1 := by
  have h1 : ∀ᵐ v ∂((e.jl ρ).map Prod.fst), ‖v‖ = 1 := by rw [e.jl_map_fst hρ]; exact hρ.nm
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- Averages against functions of the data only see the posterior mean. -/
theorem jl_inner (hρ : Sph ρ) {f : e.Ω → E} (mf : Measurable f) {B : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ B) : ∫ q, ⟪q.1, f q.2⟫ ∂(e.jl ρ) = ∫ ω, ⟪mn (e.po ρ ω), f ω⟫ ∂(e.law ρ) := by
  have := hρ.prob
  have := e.pk_markov hρ
  have := e.law_prob hρ
  have := e.jl_prob hρ
  have mG : Measurable fun q : E × e.Ω => ⟪q.1, f q.2⟫ := measurable_fst.inner (mf.comp measurable_snd)
  have iG : Integrable (fun q : E × e.Ω => ⟪q.1, f q.2⟫) (e.jl ρ) := Integrable.of_bound mG.aestronglyMeasurable B ((e.jl_nm hρ).mono fun q hq => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hq, one_mul]; exact hf _)
  rw [e.jl_eq hρ] at iG ⊢
  have i2 : Integrable (fun q : e.Ω × E => ⟪q.swap.1, f q.swap.2⟫) (e.law ρ ⊗ₘ e.pk ρ) := (integrable_map_measure mG.aestronglyMeasurable measurable_swap.aemeasurable).mp iG
  rw [integral_map measurable_swap.aemeasurable mG.aestronglyMeasurable, Measure.integral_compProd i2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hb := (e.po_sph hρ ω).ball
  simp only [Prod.fst_swap, Prod.snd_swap]
  have h1 : ∫ v, ⟪v, f ω⟫ ∂(e.po ρ ω) = ∫ v, ⟪f ω, v⟫ ∂(e.po ρ ω) := integral_congr_ae (Eventually.of_forall fun v => real_inner_comm _ _)
  have h2 : ∫ v, ⟪v, f ω⟫ ∂(e.po ρ ω) = ⟪mn (e.po ρ ω), f ω⟫ := by rw [h1, integral_inner hb.id_int, real_inner_comm]; rfl
  exact h2
end Ex
end Full
