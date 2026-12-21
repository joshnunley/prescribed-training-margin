import MarginCone

open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ι → E} {a : ι → ℝ} {h : ℝ} {e v w : E}

theorem combination (nn : ∀ i, 0 ≤ a i) (hw : feasible X h w) :
    (∑ i, a i)*h ≤ ⟪∑ i, a i • X i, w⟫ := by
  rw [sum_inner,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hw.2 i) (nn i)

theorem margin_cap (nn : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1)
    (hw : feasible X h w) : h ≤ ‖∑ i, a i • X i‖ := by
  have l := (combination nn hw).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rwa [one,one_mul,hw.1,mul_one] at l

/-- Exact height projection, for interpreting the illustration.
    No numerical optimizer is assumed to return exact multipliers. -/
theorem height_projection (nn : ∀ i, 0 ≤ a i) (hv : v ≠ 0)
    (kkt : v = e + ∑ i, a i • X i) (pr : ∀ i, h ≤ ⟪X i,v⟫)
    (cp : ⟪∑ i, a i • X i,v⟫ = (∑ i,a i)*h) :
    feasible X (h/‖v‖) (unit v) ∧
      ∀ w, feasible X (h/‖v‖) w → ⟪e,w⟫ ≤ ⟪e,unit v⟫ := by
  refine ⟨⟨norm_unit hv,fun i => ?_⟩,fun w hw => ?_⟩
  · rw [unit,real_inner_smul_right,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pr i) (by positivity)
  have s := combination nn hw
  rw [← mul_div_assoc] at s
  have l := (le_abs_self _).trans (abs_real_inner_le_norm v w)
  rw [hw.1,mul_one] at l
  have he : e = v - ∑ i, a i • X i := eq_sub_iff_add_eq.mpr kkt.symm
  have hu : ⟪v,unit v⟫ = ‖v‖ := by
    rw [unit,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]
  rw [he,inner_sub_left,inner_sub_left,hu,unit,real_inner_smul_right,cp,← div_eq_inv_mul]
  linarith only [s,l]

/-- The sole information about the initial direction needed after validation. -/
theorem change_axis {e' : E} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (best : ⟪e',v⟫ ≤ ⟪e',w⟫) : ⟪e,v⟫ - 2*‖e-e'‖ ≤ ⟪e,w⟫ := by
  have a := abs_real_inner_le_norm (e-e') v
  have b := abs_real_inner_le_norm (e-e') w
  rw [inner_sub_left,hv,mul_one] at a
  rw [inner_sub_left,hw,mul_one] at b
  linarith only [best,(abs_le.mp a).2,(abs_le.mp b).1]

end TrainingMargin

#print axioms TrainingMargin.combination
#print axioms TrainingMargin.margin_cap
#print axioms TrainingMargin.height_projection
#print axioms TrainingMargin.change_axis
