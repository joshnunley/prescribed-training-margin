import MarginRatio

open Real
noncomputable section
namespace TrainingMargin.Transfer

variable {u p β a : ℝ}

theorem curvature {t : ℝ} (h : 0 < 1 + β*t) :
    1 - β * (t/(1+β*t)) = (1+β*t)⁻¹ ∧
    (t/(1+β*t)) / (1 - β * (t/(1+β*t))) = t := by
  have he : 1 - β * (t/(1+β*t)) = (1+β*t)⁻¹ := by field_simp; ring
  rw [he]
  exact ⟨rfl,by rw [div_inv_eq_mul,div_mul_cancel₀ _ h.ne']⟩

/-- The logarithmic cost of the smooth change of variables is L.
    m = E[BF]. The signed determinant uses E[f_b] = m - a. -/
theorem cancellation (Ψ m L : ℝ) (hu : 0 < u) (hp : 0 < p)
    (hq : p < 1) (hb : β = (1-p)/p) (ha : a = u^2*p^2/(1-p)) :
    -(Ψ + β*m + β^2*a/2 - L) + u^2*(1/2-log (u*√a)) +
    (u^2*log (u^2/β) - L + β*(m-a)) = -(Ψ + u^2*(p+log (1-p))/2) := by
  have H : 0 < 1-p := sub_pos.mpr hq
  have A : 0 < a := ha.symm ▸ by positivity
  have B : 0 < β := hb.symm ▸ by positivity
  have e1 : β*a = u^2*p := by rw [ha,hb]; field_simp
  have e2 : β^2*a = u^2*(1-p) := by rw [ha,hb]; field_simp
  have eq : (u^2/β)^2 * (1-p) = (u*√a)^2 := by
    rw [mul_pow,Real.sq_sqrt A.le,ha,hb]
    field_simp
  have hh := congrArg Real.log eq
  rw [log_mul (by positivity) H.ne',log_pow,log_pow] at hh
  norm_num at hh
  linarith only [e1,e2,congrArg (fun x => u^2*x) hh]

end TrainingMargin.Transfer

#print axioms TrainingMargin.Transfer.curvature
#print axioms TrainingMargin.Transfer.cancellation
