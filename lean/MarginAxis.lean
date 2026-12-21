import MarginCone

open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Axis
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e w v : E} {a : ℝ}

def orient (e v : E) := if ⟪e,v⟫ < 0 then -v else v

theorem axis_abs (e v : E) : ⟪e, orient e v⟫ = |⟪e,v⟫| := by
  unfold orient
  split
  · rename_i h
    rw [inner_neg_right, abs_of_neg h]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

def off (e w : E) := w - ⟪w,e⟫ • e

theorem orth (he : ‖e‖ = 1) : ⟪off e w,e⟫ = 0 := by
  rw [off, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

theorem shrink (he : ‖e‖ = 1) (hw : ‖w‖ = 1) : ‖off e w‖^2 ≤ 1 := by
  rw [off,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    he,hw,mul_one,sq_abs]
  nlinarith only [sq_nonneg ⟪w,e⟫]

theorem split_error (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (u : E) (hu : u = v ∨ u = -v) :
    (⟪w,u⟫ - a * ⟪w,e⟫)^2 ≤ 2*(⟪e,u⟫ - a)^2 + 2*⟪off e w,v⟫^2 := by
  have ho : ⟪off e w, v⟫^2 = (⟪w,u⟫ - ⟪w,e⟫ * ⟪e,u⟫)^2 := by
    rw [off,inner_sub_left,real_inner_smul_left]
    rcases hu with rfl|rfl
    · rfl
    · rw [inner_neg_right,inner_neg_right]; ring
  have h := abs_real_inner_le_norm w e
  rw [he,hw,one_mul] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at h'
  rw [ho]
  linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (⟪e,u⟫ - a)),
    sq_nonneg ((⟪w,u⟫ - ⟪w,e⟫ * ⟪e,u⟫) - ⟪w,e⟫*(⟪e,u⟫ - a))]

variable [MeasurableSpace Ω] {μ : Measure Ω} {V U : Ω → E}

/-- Fix the observed data and any independent randomness. μ is the posterior.
    Take a = √p, U = V for asymmetric laws and U = orient e ∘ V otherwise. -/
theorem prediction (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (sgn : ∀ᵐ x ∂μ, U x = V x ∨ U x = -V x)
    (fi : Integrable (fun x => (⟪e,U x⟫-a)^2) μ)
    (fo : Integrable (fun x => ⟪off e w,V x⟫^2) μ)
    (fw : Integrable (fun x => (⟪w,U x⟫-a*⟪w,e⟫)^2) μ)
    {ε δ : ℝ} (hd : 0 ≤ δ)
    (along : ∫ x, (⟪e,U x⟫-a)^2 ∂μ ≤ ε)
    (moment : ∀ r : E, ⟪r,e⟫ = 0 → (∫ x, ⟪r,V x⟫^2 ∂μ) ≤ δ*‖r‖^2) :
    (∫ x, (⟪w,U x⟫-a*⟪w,e⟫)^2 ∂μ) ≤ 2*ε+2*δ := by
  have hb := (moment _ (orth he)).trans
    (mul_le_of_le_one_right hd (shrink he hw))
  refine le_trans (b := ∫ x, 2*(⟪e,U x⟫-a)^2 + 2*⟪off e w,V x⟫^2 ∂μ) ?_ ?_
  · apply integral_mono_ae fw ((fi.const_mul 2).add (fo.const_mul 2))
    filter_upwards [sgn] with x hx
    exact split_error he hw _ hx
  · rw [integral_add (fi.const_mul 2) (fo.const_mul 2), integral_const_mul,integral_const_mul]
    linarith only [along,hb]

end TrainingMargin.Axis

#print axioms TrainingMargin.Axis.axis_abs
#print axioms TrainingMargin.Axis.orth
#print axioms TrainingMargin.Axis.shrink
#print axioms TrainingMargin.Axis.split_error
#print axioms TrainingMargin.Axis.prediction
