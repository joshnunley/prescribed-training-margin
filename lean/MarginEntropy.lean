import MarginCone

open Real Filter MeasureTheory
noncomputable section
namespace TrainingMargin.Entropy

def positive (x : ℝ) := x * max 0 (log x)

theorem support {r x : ℝ} (hr : 1 < r) (hx : 0 ≤ x) :
    positive r + (1+log r)*(x-r) ≤ positive x := by
  rw [positive,positive,max_eq_right (log_pos hr).le]
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    linarith only [hr]
  · have p := lt_trans zero_lt_one hr
    have l := log_le_sub_one_of_pos (div_pos p h)
    rw [log_div p.ne' h.ne'] at l
    have m := mul_le_mul_of_nonneg_right l h.le
    rw [sub_mul,sub_mul, div_mul_cancel₀ _ h.ne'] at m
    linarith only [m, mul_le_mul_of_nonneg_left (le_max_right 0 (log x)) h.le]

/-- The negative log tail does not require a lower bound on a row density. -/
theorem negative {x K : ℝ} (hk : 1 ≤ K) (hx : 0 < x) (h : x ≤ exp (-K)) :
    -x * log x ≤ K * exp (-K) := by
  have p := exp_pos (-K)
  have l := log_le_sub_one_of_pos (div_pos p hx)
  rw [log_div p.ne' hx.ne',log_exp] at l
  have m := mul_le_mul_of_nonneg_right l hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at m
  linarith only [m,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- At fixed side information, x is the row likelihood evaluated at a null
    input under the posterior distribution of the latent direction. -/
theorem predictive [IsProbabilityMeasure μ] {x : Ω → ℝ} (nn : 0 ≤ᵐ[μ] x)
    (hi : Integrable x μ) (h : Integrable (fun t => positive (x t)) μ) :
    positive (∫ t, x t ∂μ) ≤ ∫ t, positive (x t) ∂μ := by
  let r := ∫ t, x t ∂μ
  rcases le_or_gt r 1 with a|a
  · have b : 0 ≤ r := integral_nonneg_of_ae nn
    have l : log r ≤ 0 := log_nonpos b a
    change positive r ≤ _
    rw [positive,max_eq_left l,mul_zero]
    apply integral_nonneg_of_ae
    filter_upwards [nn] with t ht
    exact mul_nonneg ht (le_max_left _ _)
  · have i : Integrable (fun t => (1+log r)*(x t-r)) μ := (hi.sub (integrable_const r)).const_mul (1 + log r)
    have le : (∫ t, positive r + (1+log r)*(x t-r) ∂μ) ≤ ∫ t, positive (x t) ∂μ := by
      apply integral_mono_ae ((integrable_const _).add i) h
      filter_upwards [nn] with t ht
      exact support a ht
    rw [integral_add (integrable_const _) i,integral_const_mul,
      integral_sub hi (integrable_const r)] at le
    simpa [r] using le

/-- If the large-value event A is measurable for the conditioning field,
    the conditional-mean identity supplies the comparison of integrals on A.
    This turns a first moment tail of the original variable into one for
    its conditional average. The measure here is the restriction to A. -/
theorem tail {X Y : Ω → ℝ} {K : ℝ} (hx : Integrable X μ) (hy : Integrable Y μ)
    (ht : Integrable (fun t => max 0 (X t-K)) μ)
    (high : ∀ᵐ t ∂μ, 2*K ≤ Y t)
    (compare : (∫ t, Y t ∂μ) ≤ ∫ t, X t ∂μ) :
    (∫ t, Y t ∂μ) ≤ 2 * ∫ t, max 0 (X t-K) ∂μ := by
  have a : (∫ t, 2*X t - Y t ∂μ) ≤ ∫ t, 2 * max 0 (X t-K) ∂μ := by
    apply integral_mono_ae (((hx.const_mul _).sub hy)) (ht.const_mul _)
    filter_upwards [high] with t hh
    change 2*X t - Y t ≤ 2*max 0 (X t-K)
    linarith only [hh,le_max_right 0 (X t-K)]
  rw [integral_sub (hx.const_mul _) hy, integral_const_mul, integral_const_mul] at a
  linarith only [a,compare]

end TrainingMargin.Entropy

#print axioms TrainingMargin.Entropy.support
#print axioms TrainingMargin.Entropy.negative
#print axioms TrainingMargin.Entropy.predictive
#print axioms TrainingMargin.Entropy.tail
