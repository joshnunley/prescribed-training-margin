import MarginContract

open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Correction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x w z g : E} {K B : ℝ}

def ball (x : E) := if ‖x‖ ≤ 1 then x else unit x

theorem inside (x : E) : ‖ball x‖ ≤ 1 := by
  rw [ball]
  split
  · assumption
  · rename_i h
    exact (norm_unit (norm_pos_iff.mp (by linarith))).le

theorem closest (x : E) (hz : ‖z‖ ≤ 1) : ‖ball x - x‖ ≤ ‖z - x‖ := by
  rw [ball]
  split
  · rw [sub_self,norm_zero]
    exact norm_nonneg _
  · rename_i h
    have hp : 0 < ‖x‖ := by linarith
    have he : ‖unit x-x‖ = ‖x‖-1 := by
      rw [unit]
      have r : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul,one_smul]
      rw [r,norm_smul,Real.norm_eq_abs,abs_of_nonpos
        (sub_nonpos.mpr ((inv_le_one₀ hp).mpr (le_of_not_ge h)))]
      field_simp
      ring
    rw [he,norm_sub_rev]
    exact (show ‖x‖-1 ≤ ‖x‖-‖z‖ by linarith only [hz]).trans (norm_sub_norm_le x z)

/-- Gradient step compared with every feasible competitor, in the scaling
    of twice the loss and with g the negative gradient. -/
theorem minimizes (hk : 0 < K) (hz : ‖z‖ ≤ 1) :
    let v := ball (w+K⁻¹ • g)
    K*‖v-w‖^2 - 2*⟪g,v-w⟫ ≤ K*‖z-w‖^2 - 2*⟪g,z-w⟫ := by
  intro v
  have h : ‖v-(w+K⁻¹ • g)‖ ≤ ‖z-(w+K⁻¹ • g)‖ := closest _ hz
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hk.le
  rw [← sub_sub,← sub_sub,norm_sub_sq_real (v-w),norm_sub_sq_real (z-w),
    real_inner_smul_right,real_inner_smul_right,real_inner_comm g (v-w),
    real_inner_comm g (z-w)] at q
  field_simp at q
  linarith only [q]

theorem step_length (hk : 1 ≤ K) (hw : ‖w‖ ≤ 1) :
    ‖ball (w+K⁻¹ • g)-w‖ ≤ ‖g‖ := by
  let v := ball (w+K⁻¹ • g)
  have hp : 0 < K := by linarith
  by_cases h : ‖w+K⁻¹ • g‖ ≤ 1
  · rw [ball,if_pos h,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hp).mpr hk)
  · have hv : ‖v‖ = 1 := by
      unfold v ball
      rw [if_neg h,norm_unit (norm_pos_iff.mp (by linarith))]
    have he : w+K⁻¹ • g = ‖w+K⁻¹ • g‖ • v := by
      have hh : 0 < ‖w+K⁻¹ • g‖ := by linarith
      unfold v ball
      rw [if_neg h,unit,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
    have aux : ‖v-w‖^2 ≤ ‖(w+K⁻¹ • g)-w‖^2 := by
      have u := (le_abs_self _).trans (abs_real_inner_le_norm v w)
      rw [hv,one_mul] at u
      rw [he,norm_sub_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),hv,real_inner_smul_left]
      nlinarith only [sq_nonneg (‖w+K⁻¹ • g‖ - 1),
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (u.trans hw))]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at aux
    exact le_trans (le_of_sq_le_sq aux (by positivity))
      (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hp).mpr hk))

end TrainingMargin.Correction

#print axioms TrainingMargin.Correction.inside
#print axioms TrainingMargin.Correction.closest
#print axioms TrainingMargin.Correction.minimizes
#print axioms TrainingMargin.Correction.step_length
