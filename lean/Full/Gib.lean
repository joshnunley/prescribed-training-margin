import Full.Val5
/-! The auxiliary Gaussian vector around the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Logarithm of the density of `μ + R (A ^ 2 + c ^ 2) ^ (-1/2) ξ` with respect to the standard Gaussian law. -/
def yl (c R : ℝ) (A : E →L[ℝ] E) (μ y : E) : ℝ := Ph c A - Module.finrank ℝ E * Real.log R + ‖y‖ ^ 2 / 2 - qf c A (y - μ) / (2 * R ^ 2)

/-- Fourth moment of a linear form. -/
theorem lin_four (u : E) : Integrable (fun x : E => ⟪u, x⟫ ^ 4) (stdGaussian E) ∧ ∫ x : E, ⟪u, x⟫ ^ 4 ∂(stdGaussian E) = ‖u‖ ^ 4 * m4 := by
  by_cases h : u = 0
  · subst h; simp
  have n0 := norm_ne_zero_iff.mpr h
  set v := ‖u‖⁻¹ • u with hv
  have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have ex (x : E) : ⟪u, x⟫ ^ 4 = ‖u‖ ^ 4 * ⟪x, v⟫ ^ 4 := by
    have : u = ‖u‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ n0, one_smul]
    conv_lhs => rw [this, real_inner_smul_left, real_inner_comm]
    ring
  have il := inner_law (E := E) nv
  have mi : Measurable fun x : E => ⟪x, v⟫ := by fun_prop
  simp_rw [ex]
  have i1 : Integrable (fun x : E => ⟪x, v⟫ ^ 4) (stdGaussian E) := by
    have := m4_int
    rw [show g1 = gaussianReal 0 1 from rfl, ← il] at this
    exact (integrable_map_measure (by fun_prop) mi.aemeasurable).1 this
  refine ⟨i1.const_mul _, ?_⟩
  rw [integral_const_mul, m4, show g1 = gaussianReal 0 1 from rfl, ← il, integral_map mi.aemeasurable (by fun_prop)]

/-- **Law of the auxiliary vector.** -/
theorem yl_law {c R : ℝ} (hc : 0 < c) (hR : 0 < R) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (μ : E) : ∃ B : E → E, Continuous B ∧
    (∀ ξ, ‖B ξ‖ ≤ c⁻¹ * ‖ξ‖) ∧ (∀ ξ, ‖A (B ξ)‖ ≤ ‖ξ‖) ∧ (∀ ξ, qf c A (B ξ) = ‖ξ‖ ^ 2) ∧ (∀ u, ∃ u', ‖u'‖ ≤ c⁻¹ * ‖u‖ ∧ ∀ ξ, ⟪u, B ξ⟫ = ⟪u', ξ⟫) ∧
    ∀ F : E → ℝ≥0∞, Measurable F → ∫⁻ y, ENNReal.ofReal (Real.exp (yl c R A μ y)) * F y ∂(stdGaussian E) = ∫⁻ ξ, F (μ + R • B ξ) ∂(stdGaussian E) := by
  obtain ⟨e, a, h⟩ := spec A hA
  have b0 := bi_pos hc a
  refine ⟨dg e (bi c a), dg_cont e _, fun ξ => (gib_norm hc h ξ).1, fun ξ => (gib_norm hc h ξ).2, fun ξ => ?_, fun u => ⟨dg e (bi c a) u, (gib_norm hc h u).1, fun ξ => (dg_symm e _ u ξ).symm⟩, fun F mF => ?_⟩
  · rw [qf, h, dg_dg, dg_sq, dg_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← e.sum_sq_inner_right ξ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have p0 : 0 < a k ^ 2 + c ^ 2 := by positivity
    have := bi_sq hc a k
    rw [mul_pow, this]; field_simp
  have Rb (k) : 0 < R * bi c a k := mul_pos hR (b0 k)
  have eld (x : E) : ld e (fun k => R * bi c a k) x = Ph c A - Module.finrank ℝ E * Real.log R + ‖x‖ ^ 2 / 2 - qf c A x / (2 * R ^ 2) := by
    have e1 : ‖x‖ ^ 2 = ∑ k, ⟪e k, x⟫ ^ 2 := (e.sum_sq_inner_right x).symm
    have e2 : (Module.finrank ℝ E : ℝ) * Real.log R = ∑ _k : Fin (Module.finrank ℝ E), Real.log R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ld, qf, h, dg_sq, Ph_eq hc h, e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have p0 : 0 < a k ^ 2 + c ^ 2 := by positivity
    rw [Real.log_mul hR.ne' (b0 k).ne', mul_pow, bi_sq hc, bi, Real.log_inv, Real.log_sqrt p0.le]
    field_simp; ring
  have ml : Measurable fun x : E => ENNReal.ofReal (Real.exp (ld e (fun k => R * bi c a k) x)) := by unfold ld; fun_prop
  have e3 (ξ : E) : dg e (fun k => R * bi c a k) ξ = R • dg e (bi c a) ξ := by simp only [dg, Finset.smul_sum, smul_smul, mul_assoc]
  have mG : Measurable fun x : E => F (μ + x) := mF.comp (by fun_prop)
  have h1 : ∫⁻ ξ, F (μ + R • dg e (bi c a) ξ) ∂(stdGaussian E) = ∫⁻ x, ENNReal.ofReal (Real.exp (ld e (fun k => R * bi c a k) x)) * F (μ + x) ∂(stdGaussian E) := by
    simp_rw [← e3]
    rw [← lintegral_map (f := fun x => F (μ + x)) mG (dg_cont e _).measurable, dg_law e Rb, lintegral_withDensity_eq_lintegral_mul _ ml mG]
    rfl
  rw [h1]
  have h2 := shift_lintegral μ (f := fun y => ENNReal.ofReal (Real.exp (ld e (fun k => R * bi c a k) (y - μ))) * F y) ((ml.comp (by fun_prop)).mul mF)
  simp only [add_sub_cancel_right] at h2
  simp_rw [add_comm μ]
  rw [h2]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  rw [eld, yl, norm_sub_sq_real]; ring

end Full
