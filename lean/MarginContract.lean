import MarginCorrection

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Correction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E →ₗ[ℝ] EuclideanSpace ℝ ι} {b y z : EuclideanSpace ℝ ι}
  {w v : E} {K α c B : ℝ}

/-- The accepted curvature test and the projected step's comparison
    against all points in the unit ball give geometric loss decrease. -/
theorem contract (hw : ‖w‖ ≤ 1) (sl : Slack A b c)
    (hy : ∀ i, y i = max 0 ((b-A w) i))
    (test : ∀ x, ‖x‖ ≤ 1 → ‖z‖^2 ≤ ‖y‖^2 - 2*⟪y,A (x-w)⟫ + K*‖x-w‖^2)
    (hk : 0 ≤ K) (ha : 0 ≤ α) (hc : 4*K*α ≤ c) (hb : α * ‖y‖ ≤ 1) :
    ‖z‖^2 ≤ (1-α*c)*‖y‖^2 := by
  obtain ⟨u,hu,h⟩ := progress sl hy
  let t := α*‖y‖
  have ht : 0 ≤ t := mul_nonneg ha (norm_nonneg _)
  have hi : (1-t) • w + t • u ∈ Metric.closedBall (0:E) 1 :=
    convex_closedBall (0:E) (1:ℝ)
      (by simpa [Metric.mem_closedBall] using hw) (by simpa [Metric.mem_closedBall] using hu)
      (sub_nonneg.mpr hb) ht (by ring)
  rw [Metric.mem_closedBall,dist_zero_right] at hi
  have r := test _ hi
  have e : (1-t) • w + t • u - w = t • (u-w) := by
    rw [sub_smul,one_smul,smul_sub]; abel
  rw [e,map_smul,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at r
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_sub_le_of_le hu hw) ht) 2) hk
  have j := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans h) ht
  have q := mul_le_mul_of_nonneg_right hc (mul_nonneg ha (sq_nonneg ‖y‖))
  dsimp [t] at r m j
  linarith only [r,m,j,q]

/-- A model minimizer has a short step, even before the acceptance test. -/
theorem motion (hw : ‖w‖ ≤ 1) (hb : 0 ≤ B)
    (model : ∀ x, ‖x‖ ≤ 1 → K*‖v-w‖^2 - 2*⟪y,A (v-w)⟫ ≤
      K*‖x-w‖^2 - 2*⟪y,A (x-w)⟫)
    (hk : 1 ≤ K) (hA : ∀ x, ‖A x‖ ≤ B*‖x‖) :
    ‖v-w‖ ≤ 2*B*‖y‖ := by
  have h := model w hw
  simp only [sub_self, norm_zero,
    mul_zero, map_zero, inner_zero_right] at h
  have le := (le_abs_self _).trans (abs_real_inner_le_norm y (A (v-w)))
  have u := le.trans (mul_le_mul_of_nonneg_left (hA (v-w)) (norm_nonneg _))
  by_cases zero : ‖v-w‖ = 0
  · rw [zero]; positivity
  apply le_of_mul_le_mul_right _ ((norm_nonneg _).lt_of_ne (Ne.symm zero))
  linarith only [h,u,mul_le_mul_of_nonneg_right hk (sq_nonneg ‖v-w‖)]

end TrainingMargin.Correction

#print axioms TrainingMargin.Correction.contract
#print axioms TrainingMargin.Correction.motion
