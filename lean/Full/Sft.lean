import Full.Mo1
import Full.Geo1
import Full.Rk1
/-! **Gaussian positive parts**: `K(x) = E (x - N)₊` and `V(x) = E (x - N)₊²` with `V' = 2K` and `K' = Φ`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {x y : ℝ}

/-- `Φ(x) = P(N ≤ x)`. -/
def pP (x : ℝ) : ℝ := g1.real (Iic x)
/-- `K(x) = E (x - N)₊`. -/
def pK (x : ℝ) : ℝ := ∫ y, max 0 (x - y) ∂g1
/-- `V(x) = E (x - N)₊²`. -/
def pV (x : ℝ) : ℝ := ∫ y, max 0 (x - y) ^ 2 ∂g1

theorem pP_nn (x : ℝ) : 0 ≤ pP x := measureReal_nonneg
theorem pP_le (x : ℝ) : pP x ≤ 1 := measureReal_le_one
theorem pP_lt (x : ℝ) : pP x < 1 := by
  have a : pP x = 1 - g1.real (Ioi x) := by rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, pP]; ring
  have : 0 < g1.real (Ioi x) := ENNReal.toReal_pos (g1_Ioi x).ne' (measure_ne_top _ _)
  linarith
theorem pP_pos (x : ℝ) : 0 < pP x := (ENNReal.toReal_pos (g1_Iio x).ne' (measure_ne_top _ _)).trans_le (measureReal_mono Iio_subset_Iic_self)

theorem pP_int (x : ℝ) : pP x = ∫ y, (Iic x).indicator (fun _ => (1:ℝ)) y ∂g1 := by rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, pP]

theorem pP_cont : Continuous pP := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have e : pP = fun x => ∫ y, (Iic x).indicator (fun _ => (1:ℝ)) y ∂g1 := funext pP_int
  rw [e]
  refine continuousAt_of_dominated (bound := fun _ => 1) (Eventually.of_forall fun x => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) (Eventually.of_forall fun x => Eventually.of_forall fun y => ?_) (integrable_const _) ?_
  · by_cases hy : y ∈ Iic x
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  · have : ∀ᵐ y ∂g1, y ≠ x := by rw [ae_iff]; simpa using g1_pt x
    filter_upwards [this] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · refine (continuousAt_const (x := x) (y := (1:ℝ))).congr ((lt_mem_nhds h).mono fun z hz => ?_)
      exact (indicator_of_mem (show y ∈ Iic z from le_of_lt hz) (fun _ => (1:ℝ))).symm
    · refine (continuousAt_const (x := x) (y := (0:ℝ))).congr ((gt_mem_nhds h).mono fun z hz => ?_)
      exact (indicator_of_notMem (show y ∉ Iic z from not_le.mpr hz) (fun _ => (1:ℝ))).symm

theorem mx_int (x : ℝ) : Integrable (fun y => max 0 (x - y)) g1 := by
  have : Integrable (fun y : ℝ => x - y) g1 := (integrable_const _).sub (g1_ml2.integrable (by norm_num))
  exact (integrable_const 0).sup this
theorem mx_ml (x : ℝ) : MemLp (fun y : ℝ => max 0 (x - y)) 2 g1 := (MemLp.zero (ε := ℝ)).sup ((memLp_const x).sub g1_ml2)

theorem mx_lip (a b y : ℝ) : |max 0 (a - y) - max 0 (b - y)| ≤ |a - b| := by
  have := abs_max_sub_max_le_abs (a - y) (b - y) 0
  rw [max_comm 0, max_comm 0]
  exact this.trans_eq (by congr 1; ring)

theorem pK_der (x : ℝ) : HasDerivAt pK (pP x) x := by
  have := hasDerivAt_integral_of_dominated_loc_of_lip (μ := g1) (F := fun x y => max 0 (x - y)) (F' := (Iic x).indicator fun _ => (1:ℝ)) (x₀ := x) (bound := fun _ => 1) (s := univ) univ_mem
    (Eventually.of_forall fun x => (mx_int x).aestronglyMeasurable) (mx_int x) (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
    (Eventually.of_forall fun y => LipschitzOnWith.of_dist_le_mul fun a _ b _ => by simpa [Real.dist_eq] using mx_lip a b y) (integrable_const _) ?_
  · rw [← pP_int] at this; exact this.2
  · have : ∀ᵐ y ∂g1, y ≠ x := by rw [ae_iff]; simpa using g1_pt x
    filter_upwards [this] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · rw [indicator_of_mem (show y ∈ Iic x from h.le)]
      refine ((hasDerivAt_id x).sub_const y).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun z hz => ?_)
      exact max_eq_right (sub_nonneg.mpr (le_of_lt hz))
    · rw [indicator_of_notMem (show y ∉ Iic x from not_le.mpr h)]
      refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun z hz => ?_)
      exact max_eq_left (sub_nonpos.mpr (le_of_lt hz))

theorem pV_der (x : ℝ) : HasDerivAt pV (2 * pK x) x := by
  have b : Integrable (fun y : ℝ => 2 * (|x| + 1 + |y|)) g1 := ((integrable_const _).add (g1_ml2.integrable (by norm_num)).abs).const_mul 2
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (F := fun x y => max 0 (x - y) ^ 2) (F' := fun x y => 2 * max 0 (x - y)) (x₀ := x) (bound := fun y => 2 * (|x| + 1 + |y|)) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x => (mx_ml x).integrable_sq.aestronglyMeasurable) (mx_ml x).integrable_sq ((mx_int x).const_mul 2).aestronglyMeasurable
    (Eventually.of_forall fun y z hz => ?_) b (Eventually.of_forall fun y z _ => ?_)
  · rw [integral_const_mul] at this; exact this.2
  · rw [Metric.mem_ball, Real.dist_eq] at hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two (le_max_left _ _))]
    refine mul_le_mul_of_nonneg_left (max_le (by positivity) ?_) zero_le_two
    have := abs_lt.mp hz
    linarith [le_abs_self x, neg_abs_le y]
  · rcases lt_trichotomy y z with h | h | h
    · rw [max_eq_right (sub_nonneg.mpr h.le)]
      have := ((hasDerivAt_id z).sub_const y).pow 2
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun w hw => ?_)
      simp only [Pi.pow_apply, id]
      rw [max_eq_right (sub_nonneg.mpr (le_of_lt hw))]
    · subst h
      rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO]
      simp only [sub_self, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
      filter_upwards [Metric.ball_mem_nhds y hc] with w hw
      rw [Metric.mem_ball, Real.dist_eq] at hw
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
      have a : |max 0 (w - y)| ≤ |w - y| := by rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (abs_nonneg _) (le_abs_self _)
      exact mul_le_mul (a.trans hw.le) a (abs_nonneg _) hc.le
    · rw [max_eq_left (sub_nonpos.mpr h.le), mul_zero]
      refine (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun w hw => ?_)
      simp only
      rw [max_eq_left (sub_nonpos.mpr (le_of_lt hw)), zero_pow two_ne_zero]

theorem pK_cont : Continuous pK := continuous_iff_continuousAt.mpr fun x => (pK_der x).continuousAt
theorem pV_cont : Continuous pV := continuous_iff_continuousAt.mpr fun x => (pV_der x).continuousAt
theorem pK_nn (x : ℝ) : 0 ≤ pK x := integral_nonneg fun _ => le_max_left _ _

theorem pK_pos (x : ℝ) : 0 < pK x := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => le_max_left _ _) (mx_int x)).mpr ((g1_Iio x).trans_le (measure_mono fun y hy => ?_))
  have : 0 < x - y := sub_pos.mpr hy
  exact (lt_max_of_lt_right this).ne'

theorem pK_lip (a b : ℝ) : |pK a - pK b| ≤ |a - b| := by
  unfold pK
  rw [← integral_sub (mx_int a) (mx_int b)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono ((mx_int a).sub (mx_int b)).abs (integrable_const |a - b|) fun y => mx_lip a b y).trans_eq (by simp)
theorem pK_le (x : ℝ) : pK x ≤ |x| + pK 0 := by
  have := (le_abs_self _).trans (pK_lip x 0)
  rw [sub_zero] at this; linarith
end Full
