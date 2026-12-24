import Full.Fh6
/-! **The logistic density ratio** is log-concave, so its curve `(1 - s) I(s) / s` decreases. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {θ : ℝ}

theorem logistic_lcv (hθ : 0 < θ) : Lcv (fun x => 2 * logistic θ x) (fun x => θ * (1 - logistic θ x)) (2 + θ) where
  pos x := by unfold logistic; positivity
  bd x := by have := (logistic_link hθ).le x; linarith
  lb x := by
    have a := (logistic_link hθ).le x
    have b := (logistic_link hθ).nn x
    rw [abs_of_nonneg (mul_nonneg hθ.le (by linarith))]
    nlinarith
  der x := by
    have d : HasDerivAt (fun x => 1 + Real.exp (-(θ * x))) (Real.exp (-(θ * x)) * -(θ * 1)) x := (((hasDerivAt_id' x).const_mul θ).neg.exp).const_add 1
    have p : 1 + Real.exp (-(θ * x)) ≠ 0 := by positivity
    have := (d.inv p).const_mul 2
    convert! this using 1
    unfold logistic; field_simp; ring
  an x y h := mul_le_mul_of_nonneg_left (by have := (logistic_link hθ).mono h; linarith) hθ.le
  sq := by rw [(logistic_link hθ).sq_one, (logistic_link hθ).cls.one]

/-- **The logistic link.** -/
theorem logistic_dec (hθ : 0 < θ) : Gdec fun x => 2 * logistic θ x := (logistic_lcv hθ).gdec (logistic_link hθ).cls

end Full
