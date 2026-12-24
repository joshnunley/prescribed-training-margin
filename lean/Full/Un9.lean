import Full.Un8
import Mathlib.Probability.Moments.SubGaussian
/-! **Counting errors on fresh rows**: Hoeffding's inequality and the test error of a direction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

/-- Error frequencies of independent copies. -/
theorem hoeff {X ι : Type} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {B : Set X} (mB : MeasurableSet B) (hη : 0 ≤ η) (hι : 0 < Fintype.card ι) :
    (Measure.pi fun _ : ι => μ).real {y | Fintype.card ι * η ≤ ∑ i, (B.indicator (fun _ => (1:ℝ)) (y i) - μ.real B)} ≤ Real.exp (-(2 * Fintype.card ι * η ^ 2)) ∧
    (Measure.pi fun _ : ι => μ).real {y | Fintype.card ι * η ≤ ∑ i, (μ.real B - B.indicator (fun _ => (1:ℝ)) (y i))} ≤ Real.exp (-(2 * Fintype.card ι * η ^ 2)) := by
  have mI : Measurable (B.indicator fun _ => (1:ℝ)) := measurable_const.indicator mB
  have e0 : ∫ x, B.indicator (fun _ => (1:ℝ)) x ∂μ = μ.real B := by rw [integral_indicator_const _ mB, smul_eq_mul, mul_one]
  have sg : HasSubgaussianMGF (fun x => B.indicator (fun _ => (1:ℝ)) x - μ.real B) (1 / 4) μ := by
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := B.indicator fun _ => (1:ℝ)) (a := 0) (b := 1) mI.aemeasurable (Eventually.of_forall fun x => by
      by_cases h : x ∈ B
      · rw [indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
      · rw [indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩)
    rw [e0] at this
    convert this using 1
    ext; simp; norm_num
  have sg' (i : ι) : HasSubgaussianMGF (fun y : ι → X => B.indicator (fun _ => (1:ℝ)) (y i) - μ.real B) (1 / 4) (Measure.pi fun _ : ι => μ) := by
    have M := measurePreserving_eval (fun _ : ι => μ) i
    exact HasSubgaussianMGF.of_map M.measurable.aemeasurable (by rw [M.map_eq]; exact sg)
  have ind : iIndepFun (fun (i : ι) (y : ι → X) => B.indicator (fun _ => (1:ℝ)) (y i) - μ.real B) (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun _ x => B.indicator (fun _ => (1:ℝ)) x - μ.real B) fun _ => (mI.sub_const _).aemeasurable
  have N0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast hι
  have ex : -(Fintype.card ι * η) ^ 2 / (2 * ((∑ _i : ι, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) = -(2 * Fintype.card ι * η ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ]; push_cast; rw [nsmul_eq_mul]; field_simp; ring
  constructor
  · have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (s := Finset.univ) (fun i _ => sg' i) (ε := Fintype.card ι * η) (by positivity)
    rw [ex] at this; exact this
  · have ind' := ind.comp (fun _ x => -x) fun _ => measurable_neg
    have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind' (s := Finset.univ) (fun i _ => (sg' i).neg) (ε := Fintype.card ι * η) (by positivity)
    rw [ex] at this
    simpa only [Function.comp, neg_sub] using this

/-- **The error of a direction on one signed row.** -/
theorem rlw_err (C : Cls f) {v w : Ed d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : (rlw f v).real {y | ⟪y, w⟫ ≤ 0} = risk f ⟪w, v⟫ := by
  have ch := C.marg.chan
  have mT : Measurable fun q : (Unit × Ed d) × Bool => (sgy q.2 • q.1.2, q.2) := by have := sgy_meas; fun_prop
  have mS : MeasurableSet {q : Ed d × Bool | sgy q.2 * ⟪q.1, w⟫ ≤ 0} := by have := sgy_meas; exact measurableSet_le (by fun_prop) measurable_const
  have mR : MeasurableSet {y : Ed d | ⟪y, w⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have : IsProbabilityMeasure (rowLaw dU (U1 f) v) := row_prob ch v
  rw [← C.terr_eq hv hw, terr, C.obv_eq, map_measureReal_apply mT mS]
  have e : (fun q : (Unit × Ed d) × Bool => (sgy q.2 • q.1.2, q.2)) ⁻¹' {q : Ed d × Bool | sgy q.2 * ⟪q.1, w⟫ ≤ 0} = {q : Unit × Ed d | ⟪q.2, w⟫ ≤ 0} ×ˢ univ := by
    ext q
    simp only [mem_preimage, Set.mem_ofPred_eq, real_inner_smul_left, ← mul_assoc, sgy_mul, one_mul, mem_prod, mem_univ, and_true]
  rw [e, measureReal_prod_prod, probReal_univ, mul_one, rt_eq ch hv]
  have M := rx_row C.dns ch v
  rw [← M.map_eq, map_measureReal_apply M.measurable mR]; rfl
end Full
