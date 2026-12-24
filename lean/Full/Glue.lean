import Mathlib.Probability.Kernel.Disintegration.Integral
/-! Gluing of two couplings along a common marginal. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace Full

theorem glue {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {Γ : Measure (X × Y)} {Δ : Measure (Y × Z)}
    [IsProbabilityMeasure Γ] [IsProbabilityMeasure Δ] (h : Γ.map Prod.snd = Δ.map Prod.fst) :
    ∃ Θ : Measure ((X × Y) × Z), IsProbabilityMeasure Θ ∧ Θ.map Prod.fst = Γ ∧ Θ.map (fun q => (q.1.2, q.2)) = Δ := by
  refine ⟨Γ ⊗ₘ (Δ.condKernel.comap Prod.snd measurable_snd), inferInstance, Measure.fst_compProd _ _, ?_⟩
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : (X × Y) × Z => (q.1.2, q.2) := by fun_prop
  have m3 : Measurable fun q : (X × Y) × Z => F (q.1.2, q.2) := mF.comp m1
  rw [lintegral_map mF m1, Measure.lintegral_compProd m3]
  simp only [Kernel.comap_apply]
  have m2 : Measurable fun y : Y => ∫⁻ z, F (y, z) ∂(Δ.condKernel y) := Measurable.lintegral_kernel_prod_right' mF
  have e := lintegral_map (μ := Γ) m2 measurable_snd
  rw [← e, h]
  exact Measure.lintegral_condKernel mF
end Full
