import MarginCorrection

open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Correction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B : E →ₗ[ℝ] EuclideanSpace ℝ ι} {b d : EuclideanSpace ℝ ι}
  {c ε δ : ℝ}

theorem transfer (h : Slack A b c) (hb : ‖b-d‖ ≤ δ)
    (hm : ∀ x, ‖x‖ ≤ 1 → ‖A x-B x‖ ≤ ε) : Slack B d (c-ε-δ) := by
  intro y hy
  obtain ⟨v,hv,hu⟩ := h y hy
  refine ⟨v,hv,?_⟩
  have a := abs_real_inner_le_norm y (A v-B v)
  have r := abs_real_inner_le_norm y (b-d)
  rw [inner_sub_right] at a r hu ⊢
  linarith only [hu,(abs_le.mp a).2,(abs_le.mp r).1,
    mul_le_mul_of_nonneg_left hb (norm_nonneg y),mul_le_mul_of_nonneg_left (hm v hv) (norm_nonneg y)]

variable {y f : E}

theorem near_parallel (hy : ‖y‖ = 1) (hf : ‖f‖ = 1) (align : 0 ≤ ⟪y,f⟫) :
    ‖y-f‖^2 ≤ 2*‖y - ⟪y,f⟫ • f‖^2 := by
  have h := abs_real_inner_le_norm y f
  rw [abs_of_nonneg align, hy,hf,one_mul] at h
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg align,hy,hf]
  nlinarith only [mul_nonneg align (sub_nonneg.mpr h)]

/-- The two parts of the normalized auxiliary test.
    Far from f use the cost gap, close to f use the weighted-mean gap. -/
theorem two_cases {G : E → ℝ} {a k L r : ℝ} (hy : ‖y‖ = 1) (hf : ‖f‖ = 1)
    (align : 0 ≤ ⟪y,f⟫) (lip : G f - G y ≤ L * ‖y-f‖)
    (far : a*‖y - ⟪y,f⟫ • f‖ - ε ≤ G y)
    (near : k ≤ G f) (ha : 0 ≤ a) (hl : 0 ≤ L) (hr : 0 ≤ r)
    (small : 2*L*r ≤ k/2) (err : ε ≤ a*r/2) :
    min (a*r/2) (k/2) ≤ G y := by
  rcases le_total r ‖y - ⟪y,f⟫ • f‖ with h|h
  · exact (min_le_left _ _).trans (by linarith only [mul_le_mul_of_nonneg_left h ha,far,err])
  · have b : ‖y-f‖ ≤ 2*r := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [near_parallel hy hf align, pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg r]
    exact (min_le_right _ _).trans (by
      linarith only [near,lip,small,mul_le_mul_of_nonneg_left b hl])

end TrainingMargin.Correction

#print axioms TrainingMargin.Correction.transfer
#print axioms TrainingMargin.Correction.near_parallel
#print axioms TrainingMargin.Correction.two_cases
