import Full.Sft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! **Smooth dependence of the Gaussian integrals** in the Lagrange formula on the threshold, the slope and the multiplier. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}

/-- `m - t ζ - λ F` as a linear function of `((m, t), λ)`. -/
def Lq (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) - q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) - q.2 • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ

theorem Lq_ap (q : ℝ × ℝ) (x : (ℝ × ℝ) × ℝ) : Lq q x = x.1.1 - q.1 * x.1.2 - q.2 * x.2 := rfl

theorem Lq_nm (q : ℝ × ℝ) : ‖Lq q‖ ≤ 1 + |q.1| + |q.2| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [Lq_ap, Real.norm_eq_abs]
  have a : |x.1.1| ≤ ‖x‖ := (norm_fst_le x.1).trans (norm_fst_le x)
  have b : |x.1.2| ≤ ‖x‖ := (norm_snd_le x.1).trans (norm_fst_le x)
  have c : |x.2| ≤ ‖x‖ := norm_snd_le x
  calc |x.1.1 - q.1 * x.1.2 - q.2 * x.2| ≤ |x.1.1| + |q.1 * x.1.2| + |q.2 * x.2| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ ‖x‖ + |q.1| * ‖x‖ + |q.2| * ‖x‖ := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

theorem Lq_cont : Continuous Lq := by unfold Lq; fun_prop

/-- Differentiation under the integral, with a continuous derivative. -/
theorem str_int {φ φ' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt φ (φ' s) s) (h2 : Continuous φ') (hw : Measurable w) (hi : ∀ x, Integrable (fun q => w q * φ (Lq q x)) ν)
    (hb : ∀ x : (ℝ × ℝ) × ℝ, ∃ B : ℝ × ℝ → ℝ, Integrable B ν ∧ ∀ q, ∀ y ∈ Metric.ball x 1, ‖(w q * φ' (Lq q y)) • Lq q‖ ≤ B q) (x : (ℝ × ℝ) × ℝ) :
    HasStrictFDerivAt (fun x => ∫ q, w q * φ (Lq q x) ∂ν) (∫ q, (w q * φ' (Lq q x)) • Lq q ∂ν) x := by
  have mL (y : (ℝ × ℝ) × ℝ) : Continuous fun q => Lq q y := by simp only [Lq_ap]; fun_prop
  have m (y : (ℝ × ℝ) × ℝ) : AEStronglyMeasurable (fun q => (w q * φ' (Lq q y)) • Lq q) ν :=
    ((hw.mul (h2.comp (mL y)).measurable).aestronglyMeasurable).smul Lq_cont.aestronglyMeasurable
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (f' := fun x => ∫ q, (w q * φ' (Lq q x)) • Lq q ∂ν) (Eventually.of_forall fun y => ?_) ?_
  · obtain ⟨B, a, b⟩ := hb y
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y one_pos) (Eventually.of_forall fun z => (hi z).aestronglyMeasurable) (hi y) (m y) (Eventually.of_forall b) a (Eventually.of_forall fun q z _ => ?_)
    have := ((h1 (Lq q z)).comp_hasFDerivAt z (Lq q).hasFDerivAt).const_mul (w q)
    rwa [smul_smul] at this
  · obtain ⟨B, a, b⟩ := hb x
    refine continuousAt_of_dominated (Eventually.of_forall m) ?_ a (Eventually.of_forall fun q => ?_)
    · filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy using Eventually.of_forall fun q => b q y hy
    · exact ((continuous_const.mul (h2.comp (Lq q).continuous)).smul continuous_const).continuousAt

/-- `E[w (b - N' - λF)₊]`. -/
def Iw (ν : Measure (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ := ∫ q, w q * pK (Lq q x) ∂ν
/-- `E (b - N' - λF)₊²`. -/
def Jv (ν : Measure (ℝ × ℝ)) (x : (ℝ × ℝ) × ℝ) : ℝ := ∫ q, pV (Lq q x) ∂ν

/-- The bounding function `1 + |ζ| + |F|`. -/
def bq (q : ℝ × ℝ) : ℝ := 1 + |q.1| + |q.2|

namespace Sc
variable (h : Sc ν)
include h

theorem bml : MemLp bq 2 ν := by
  have := h.prob
  exact ((memLp_const (1:ℝ)).add h.z2.abs).add h.f2.abs

theorem pK_ml (x : (ℝ × ℝ) × ℝ) : MemLp (fun q => pK (Lq q x)) 2 ν := by
  have := h.prob
  refine ((h.bml.const_mul ‖x‖).add (memLp_const (pK 0))).mono (pK_cont.comp (by simp only [Lq_ap]; fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pK_nn _)]
  refine (pK_le _).trans (le_trans ?_ (le_abs_self _))
  have := (Lq q).le_opNorm x
  rw [Real.norm_eq_abs] at this
  have := this.trans (mul_le_mul_of_nonneg_right (Lq_nm q) (norm_nonneg x))
  simp only [Pi.add_apply, bq]
  linarith

theorem Iw_der (hw : Measurable w) (hw2 : MemLp w 2 ν) (x : (ℝ × ℝ) × ℝ) : HasStrictFDerivAt (Iw ν w) (∫ q, (w q * pP (Lq q x)) • Lq q ∂ν) x := by
  refine str_int pK_der pP_cont hw (fun x => hw2.integrable_mul (h.pK_ml x)) (fun x => ⟨fun q => |w q| * bq q, hw2.abs.integrable_mul h.bml, fun q y _ => ?_⟩) x
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pP_nn _)]
  refine mul_le_mul ?_ (Lq_nm q) (norm_nonneg _) (abs_nonneg _)
  exact mul_le_of_le_one_right (abs_nonneg _) (pP_le _)

theorem Iw_int (hw : Measurable w) (hw2 : MemLp w 2 ν) (x v : (ℝ × ℝ) × ℝ) : (∫ q, (w q * pP (Lq q x)) • Lq q ∂ν) v = ∫ q, w q * pP (Lq q x) * Lq q v ∂ν := by
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · refine (hw2.abs.integrable_mul h.bml).mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact ((hw.mul (pP_cont.comp (by simp only [Lq_ap]; fun_prop : Continuous fun q => Lq q x)).measurable).aestronglyMeasurable).smul Lq_cont.aestronglyMeasurable
    · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pP_nn _)]
      refine mul_le_mul ?_ (Lq_nm q) (norm_nonneg _) (abs_nonneg _)
      exact mul_le_of_le_one_right (abs_nonneg _) (pP_le _)

/-- The derivative of `E (b - N' - λF)₊²`. -/
theorem Jv_der (x : (ℝ × ℝ) × ℝ) : HasStrictFDerivAt (Jv ν) (∫ q, (1 * (2 * pK (Lq q x))) • Lq q ∂ν) x := by
  have := h.prob
  have e : Jv ν = fun x => ∫ q, 1 * pV (Lq q x) ∂ν := by funext x; simp only [one_mul]; rfl
  rw [e]
  have V (s : ℝ) : |pV s| ≤ 2 * s ^ 2 + 2 := by
    have n : 0 ≤ pV s := integral_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg n]
    have i1 : Integrable (fun y : ℝ => 2 * s ^ 2 + 2 * y ^ 2) g1 := (integrable_const _).add (g1_ml2.integrable_sq.const_mul 2)
    have var : ∫ y : ℝ, y ^ 2 ∂g1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at this
      simpa [integral_id_gaussianReal] using this
    refine (integral_mono (mx_ml s).integrable_sq i1 fun y => ?_).trans_eq ?_
    · simp only
      have a : max 0 (s - y) ^ 2 ≤ (s - y) ^ 2 := by
        rcases le_total 0 (s - y) with q | q
        · rw [max_eq_right q]
        · rw [max_eq_left q, zero_pow two_ne_zero]; exact sq_nonneg _
      nlinarith [sq_nonneg (s + y)]
    · rw [integral_add (integrable_const _) (g1_ml2.integrable_sq.const_mul 2), integral_const_mul 2 (fun y : ℝ => y ^ 2), var]; simp
  refine str_int pV_der (continuous_const.mul pK_cont) measurable_const (fun x => ?_) (fun x => ⟨fun q => 2 * ((‖x‖ + 1) * bq q + pK 0) * bq q, ?_, fun q y hy => ?_⟩) x
  · have i : Integrable (fun q => 2 * (‖x‖ * bq q) ^ 2 + 2) ν := (((h.bml.const_mul ‖x‖).integrable_sq).const_mul 2).add (integrable_const _)
    refine i.mono' (continuous_const.mul (pV_cont.comp (by simp only [Lq_ap]; fun_prop : Continuous fun q => Lq q x))).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [one_mul, Real.norm_eq_abs]
    refine (V _).trans ?_
    have := (Lq q).le_opNorm x
    rw [Real.norm_eq_abs] at this
    have := this.trans (mul_le_mul_of_nonneg_right (Lq_nm q) (norm_nonneg x))
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this
    have e : (1 + |q.1| + |q.2|) * ‖x‖ = ‖x‖ * bq q := by unfold bq; ring
    rw [e] at this
    linarith
  · have a : MemLp (fun q => 2 * ((‖x‖ + 1) * bq q + pK 0)) 2 ν := ((h.bml.const_mul _).add (memLp_const _)).const_mul 2
    exact a.integrable_mul h.bml
  · rw [norm_smul, one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (pK_nn _))]
    have b0 : 0 ≤ bq q := by unfold bq; positivity
    have p0 := pK_nn 0
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Lq_nm q) (norm_nonneg _) (by positivity)
    refine (pK_le _).trans (add_le_add_left ?_ _)
    have := (Lq q).le_opNorm y
    rw [Real.norm_eq_abs] at this
    refine this.trans ((mul_le_mul_of_nonneg_right (Lq_nm q) (norm_nonneg y)).trans ?_)
    have c : ‖y‖ ≤ ‖x‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have := norm_le_norm_add_norm_sub' y x
      linarith
    exact (mul_le_mul_of_nonneg_left c b0).trans_eq (mul_comm _ _)

theorem Jv_int (x v : (ℝ × ℝ) × ℝ) : (∫ q, (1 * (2 * pK (Lq q x))) • Lq q ∂ν) v = 2 * (v.1.1 * Iw ν (fun _ => 1) x - v.1.2 * Iw ν (fun q => q.1) x - v.2 * Iw ν (fun q => q.2) x) := by
  have := h.prob
  have i1 : Integrable (fun q => 1 * pK (Lq q x)) ν := (memLp_const (p := 2) (1:ℝ)).integrable_mul (h.pK_ml x)
  have i2 : Integrable (fun q => q.1 * pK (Lq q x)) ν := h.z2.integrable_mul (h.pK_ml x)
  have i3 : Integrable (fun q => q.2 * pK (Lq q x)) ν := h.f2.integrable_mul (h.pK_ml x)
  rw [ContinuousLinearMap.integral_apply]
  · have e (q : ℝ × ℝ) : ((1 * (2 * pK (Lq q x))) • Lq q) v = 2 * (v.1.1 * (1 * pK (Lq q x)) - v.1.2 * (q.1 * pK (Lq q x)) - v.2 * (q.2 * pK (Lq q x))) := by
      change (1 * (2 * pK (Lq q x))) * Lq q v = _
      rw [Lq_ap q v]; ring
    simp_rw [e]
    have j : Integrable (fun q => v.1.1 * (1 * pK (Lq q x)) - v.1.2 * (q.1 * pK (Lq q x))) ν := (i1.const_mul _).sub (i2.const_mul _)
    rw [integral_const_mul, integral_sub j (i3.const_mul _), integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul v.1.1, integral_const_mul v.1.2, integral_const_mul v.2]
    rfl
  · have a := ((h.pK_ml x).const_mul 2).integrable_mul h.bml
    refine a.mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (continuous_const.mul (continuous_const.mul (pK_cont.comp (by simp only [Lq_ap]; fun_prop : Continuous fun q => Lq q x)))).aestronglyMeasurable.smul Lq_cont.aestronglyMeasurable
    · rw [norm_smul, one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (pK_nn _))]
      exact mul_le_mul_of_nonneg_left (Lq_nm q) (mul_nonneg zero_le_two (pK_nn _))
end Sc
end Full
