import Full.Sft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! **The test error has a strictly negative derivative** in the inner product, inside `(-1, 1)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {c : ℝ}

/-- The standard normal density. -/
def gph (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
theorem gph_pos (x : ℝ) : 0 < gph x := gaussianPDFReal_pos _ _ _ one_ne_zero
theorem gph_neg (x : ℝ) : gph (-x) = gph x := by simp [gph, gaussianPDFReal_def]
theorem gph_cont : Continuous gph := by unfold gph; rw [gaussianPDFReal_def]; fun_prop
theorem gph_le (x : ℝ) : gph x ≤ 1 := by
  unfold gph
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have a : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith [Real.pi_gt_three]))
  have b : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)
  exact mul_le_one₀ a (Real.exp_pos _).le b

theorem pP_der (x : ℝ) : HasDerivAt pP (gph x) x := by
  have i (a : ℝ) : IntegrableOn gph (Iic a) := (integrable_gaussianPDFReal 0 1).integrableOn
  have e (y : ℝ) : pP y = ∫ t in Iic y, gph t := by
    unfold pP g1
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    exact ENNReal.toReal_ofReal (integral_nonneg fun t => (gph_pos t).le)
  have e2 : pP = fun y => pP 0 + ∫ t in (0:ℝ)..y, gph t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (i 0) (i y), e, e]; ring
  rw [e2]
  exact ((gph_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

namespace Cls
variable (C : Cls f)
include C

/-- The derivative of `a ↦ E Φ(-a G)`. -/
theorem slp_der (a : ℝ) : HasDerivAt (fun a => ∫ x, f x * pP (-(a * x)) ∂g1) (∫ x, -(x * f x) * gph (a * x) ∂g1) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (F := fun a x => f x * pP (-(a * x))) (F' := fun a x => -(x * f x) * gph (a * x)) (x₀ := a) (bound := fun x => |x * f x|) (s := univ) univ_mem
    (Eventually.of_forall fun a => ?_) ?_ ?_ (Eventually.of_forall fun x a _ => ?_) C.int1.abs (Eventually.of_forall fun x a _ => ?_)).2
  · exact (C.meas.mul (pP_cont.comp (by fun_prop : Continuous fun x : ℝ => -(a * x))).measurable).aestronglyMeasurable
  · refine C.int0.mono (C.meas.mul (pP_cont.comp (by fun_prop : Continuous fun x : ℝ => -(a * x))).measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (pP_nn _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pP_le _)
  · exact ((measurable_id.mul C.meas).neg.mul (gph_cont.comp (by fun_prop : Continuous fun x : ℝ => a * x)).measurable).aestronglyMeasurable
  · rw [norm_mul, norm_neg, Real.norm_of_nonneg (gph_pos _).le]
    exact mul_le_of_le_one_right (abs_nonneg _) (gph_le _)
  · have d : HasDerivAt (fun a : ℝ => -(a * x)) (-(1 * x)) a := ((hasDerivAt_id a).mul_const x).neg
    have := ((pP_der (-(a * x))).comp a d).const_mul (f x)
    refine this.congr_deriv ?_
    rw [gph_neg]; ring

/-- The sign of the derivative, by pairing `G` with `-G`. -/
theorem slp_neg (a : ℝ) : ∫ x, -(x * f x) * gph (a * x) ∂g1 < 0 := by
  set u : ℝ → ℝ := fun x => x * f x * gph (a * x)
  have mu : Measurable u := (measurable_id.mul C.meas).mul (gph_cont.comp (by fun_prop : Continuous fun x : ℝ => a * x)).measurable
  have iu : Integrable u g1 := C.int1.mono mu.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_of_nonneg (gph_pos _).le]; exact mul_le_of_le_one_right (norm_nonneg _) (gph_le _))
  have iv : Integrable (fun x => u (-x)) g1 := neg_mp.integrable_comp mu.aestronglyMeasurable |>.mpr iu
  have e1 : ∫ x, u (-x) ∂g1 = ∫ x, u x ∂g1 := by
    have := integral_map (μ := g1) neg_mp.measurable.aemeasurable (f := u) mu.aestronglyMeasurable
    rw [neg_mp.map_eq] at this; exact this.symm
  have e2 : ∫ x, -(x * f x) * gph (a * x) ∂g1 = -∫ x, u x ∂g1 := by
    rw [← integral_neg]; congr 1; funext x; simp only [u]; ring
  have e3 (x : ℝ) : u x + u (-x) = x * (f x - f (-x)) * gph (a * x) := by
    simp only [u]; rw [mul_neg, gph_neg]; ring
  have e4 : ∫ x, x * (f x - f (-x)) * gph (a * x) ∂g1 = 2 * ∫ x, u x ∂g1 := by
    simp_rw [← e3]; rw [integral_add iu iv, e1]; ring
  have i4 : Integrable (fun x => x * (f x - f (-x)) * gph (a * x)) g1 := by simp_rw [← e3]; exact iu.add iv
  have nn (x : ℝ) : 0 ≤ x * (f x - f (-x)) * gph (a * x) := by
    refine mul_nonneg ?_ (gph_pos _).le
    rcases le_total 0 x with h | h
    · exact mul_nonneg h (sub_nonneg.mpr (C.mono (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (C.mono (by linarith)))
  have pos : 0 < ∫ x, x * (f x - f (-x)) * gph (a * x) ∂g1 := by
    refine (integral_pos_iff_support_of_nonneg nn i4).mpr ?_
    obtain ⟨s, t, hst⟩ := C.nc
    wlog hl : s ≤ t generalizing s t
    · exact this t s (Ne.symm hst) (le_of_not_ge hl)
    have fab : f s < f t := lt_of_le_of_ne (C.mono hl) hst
    refine (g1_Ioi (max |s| |t|)).trans_le (measure_mono fun x hx => ?_)
    have hx : max |s| |t| < x := hx
    have h3 : f (-x) ≤ f s := C.mono (by linarith [neg_abs_le s, le_max_left |s| |t|])
    have h4 : f t ≤ f x := C.mono (by linarith [le_abs_self t, le_max_right |s| |t|])
    have x0 : 0 < x := lt_of_le_of_lt (le_max_of_le_left (abs_nonneg _)) hx
    exact (mul_pos (mul_pos x0 (by linarith)) (gph_pos _)).ne'
  rw [e2]
  linarith

/-- **`R'(c) < 0`** for `|c| < 1`. -/
theorem risk_der (h1 : -1 < c) (h2 : c < 1) : ∃ D < 0, HasDerivAt (risk f) D c := by
  have p : 0 < 1 - c ^ 2 := by nlinarith
  have s0 : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr p
  have ds : HasDerivAt (fun c : ℝ => √(1 - c ^ 2)) (-c / √(1 - c ^ 2)) c := by
    have a : HasDerivAt (fun c : ℝ => 1 - c ^ 2) (-(2 * c)) c := by
      have := ((hasDerivAt_id c).pow 2).const_sub 1
      exact this.congr_deriv (by simp)
    refine (a.sqrt p.ne').congr_deriv ?_
    field_simp
  have dq : HasDerivAt (fun c : ℝ => c / √(1 - c ^ 2)) ((√(1 - c ^ 2))⁻¹ ^ 3) c := by
    refine ((hasDerivAt_id c).div ds s0.ne').congr_deriv ?_
    have e : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt p.le
    simp only [id]
    generalize √(1 - c ^ 2) = w at s0 e
    field_simp
    linear_combination e
  have d := (C.slp_der (c / √(1 - c ^ 2))).comp c dq
  refine ⟨_, mul_neg_of_neg_of_pos (C.slp_neg _) (pow_pos (inv_pos.mpr s0) 3), d.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds h1 h2] with b hb
  rw [C.risk_phi hb.1 hb.2, C.mlw_int]
  simp only [Function.comp]
  congr 1
  funext x
  have : -(b * x) / √(1 - b ^ 2) = -(b / √(1 - b ^ 2) * x) := by ring
  rw [this]; rfl
end Cls
end Full
