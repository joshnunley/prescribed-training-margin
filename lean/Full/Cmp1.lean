import Full.Lim2
/-! Comparison of the determinant of the data matrix with the determinant of a coupled matrix: entropy of the data with the auxiliary vector, and the bound for one pair of matrices. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Relative entropy from an upper bound for the logarithm of the density. -/
theorem ent_log {X : Type} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ} (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x)
    (hν : ν = μ.withDensity fun x => ENNReal.ofReal (f x)) (f1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) (hg : ∀ᵐ x ∂μ, 0 < f x → Real.log (f x) ≤ g x) {B : ℝ} (h : Mb ν g B) : Ent μ f ≤ ENNReal.ofReal B := by
  subst hν
  have i0 : Integrable f μ := ⟨mf.aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall f0), f1]; exact ENNReal.one_lt_top⟩
  have e0 : ∫ x, f x ∂μ = 1 := by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall f0) mf.aestronglyMeasurable, f1, ENNReal.toReal_one]
  have i1 : Integrable (fun x => f x * g x) μ := by
    have := (integrable_withDensity_iff_integrable_smul' mf.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h.1
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (f0 x), smul_eq_mul]
  have e1 : ∫ x, f x * g x ∂μ ≤ B := by
    have := h.2
    rw [integral_withDensity_eq_integral_toReal_smul mf.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
    simpa only [ENNReal.toReal_ofReal (f0 _), smul_eq_mul] using this
  have i3 : Integrable (fun x => f x * g x + 1) μ := i1.add (integrable_const 1)
  have pt : ∀ᵐ x ∂μ, klFun (f x) ≤ f x * g x + 1 - f x := hg.mono fun x hgx => by
    rw [klFun]
    rcases (f0 x).eq_or_lt with hx | hx
    · rw [← hx]; simp
    · have := mul_le_mul_of_nonneg_left (hgx hx) hx.le; linarith
  calc Ent μ f ≤ ∫⁻ x, ENNReal.ofReal (f x * g x + 1 - f x) ∂μ := lintegral_mono_ae (pt.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
    _ = ENNReal.ofReal (∫ x, (f x * g x + 1 - f x) ∂μ) := (ofReal_integral_eq_lintegral_ofReal (i3.sub i0) (pt.mono fun x hx => (klFun_nonneg (f0 x)).trans hx)).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) e1)
      rw [integral_sub i3 i0, integral_add i1 (integrable_const _), e0]; simp

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Mean of the log likelihood under the law of the data. -/
theorem Ex.log_mb (e : Ex E) (hρ : Sph ρ) : Mb (e.law ρ) (fun ω => Real.log (e.ev ρ ω)) (e.inf ρ) := by
  have := hρ.prob
  have i1 : Integrable (fun ω => e.ev ρ ω * Real.log (e.ev ρ ω)) e.P :=
    (((e.inf_int hρ).sub (integrable_const 1)).add (e.ev_int hρ)).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply, Pi.sub_apply, klFun]; ring)
  constructor
  · refine (integrable_withDensity_iff_integrable_smul' (e.ev_meas ρ).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr (i1.congr (Eventually.of_forall fun ω => ?_))
    simp only [ENNReal.toReal_ofReal (e.ev_nn ρ ω), smul_eq_mul]
  · rw [e.law_int hρ, Ex.inf]
    have i3 : Integrable (fun ω => e.ev ρ ω * Real.log (e.ev ρ ω) + 1) e.P := i1.add (integrable_const 1)
    have e2 : ∫ ω, klFun (e.ev ρ ω) ∂e.P = ∫ ω, ((e.ev ρ ω * Real.log (e.ev ρ ω) + 1) - e.ev ρ ω) ∂e.P := rfl
    rw [e2, integral_sub i3 (e.ev_int hρ), integral_add i1 (integrable_const _), e.ev_one hρ]; simp

variable {n : ℕ}
theorem rows_four (x : Fin n → E) : ∑ i, ‖x i‖ ^ 4 ≤ Module.finrank ℝ E * ‖rm x‖ ^ 4 := by
  have row (i : Fin n) : ‖x i‖ ^ 2 ≤ ‖rm x‖ ^ 2 := by
    by_cases hi : x i = 0
    · rw [hi, norm_zero, zero_pow two_ne_zero]; positivity
    · have h4 := (Finset.single_le_sum (f := fun j => ⟪x j, x i⟫ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (rm_sum x (x i))
      simp only [real_inner_self_eq_norm_sq] at h4
      rw [sq (‖x i‖ ^ 2)] at h4
      exact le_of_mul_le_mul_right h4 (pow_pos (norm_pos_iff.mpr hi) 2)
  calc ∑ i, ‖x i‖ ^ 4 ≤ ∑ i, ‖rm x‖ ^ 2 * ‖x i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (row i) (sq_nonneg ‖x i‖); nlinarith
    _ ≤ ‖rm x‖ ^ 2 * (Module.finrank ℝ E * ‖rm x‖ ^ 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (rows_sq _) (sq_nonneg _)
    _ = _ := by ring

/-- Weighted sum of the margins along the deviation. -/
theorem sum_dev (hn : 0 < n) (x : Fin n → E) (δ : E) {η : ℝ} (hη : 0 < η) : (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |⟪x i, δ⟫| * ‖x i‖ ^ 2) ≤
    1 / 2 * (η * (Module.finrank ℝ E * (‖rm x‖ ^ 6 * ((n : ℝ)⁻¹) ^ 4)) + ‖δ‖ ^ 2 / η) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |⟪x i, δ⟫|) fun i => ‖x i‖ ^ 2
  simp only [sq_abs] at h2
  have e4 (i : Fin n) : (‖x i‖ ^ 2) ^ 2 = ‖x i‖ ^ 4 := by ring
  simp only [e4] at h2
  set P := ∑ i, |⟪x i, δ⟫| * ‖x i‖ ^ 2 with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => by positivity
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have h3 : P ^ 2 ≤ (‖rm x‖ ^ 2 * ‖δ‖ ^ 2) * (d * ‖rm x‖ ^ 4) := h2.trans (mul_le_mul (rm_sum x δ) (rows_four x) (Finset.sum_nonneg fun i _ => by positivity) (by positivity))
  set a := η * (d * (‖rm x‖ ^ 6 * ((n : ℝ)⁻¹) ^ 4)) with ha
  set b := ‖δ‖ ^ 2 / η with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have h4 : ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * P)) ^ 2 ≤ a * b := by
    have e1 : a * b = ((n : ℝ)⁻¹) ^ 4 * ((‖rm x‖ ^ 2 * ‖δ‖ ^ 2) * (d * ‖rm x‖ ^ 4)) := by rw [ha, hb]; field_simp
    have e2 : ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * P)) ^ 2 = ((n : ℝ)⁻¹) ^ 4 * P ^ 2 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (a - b)]

/-- Distance of a row from a coupled row. -/
theorem row_dist {u : E} (hu : ‖u‖ ≤ 1) (z : ℝ) (w w' : E) : ‖rwz u z w - w'‖ ^ 2 ≤ 4 * z ^ 2 + 10 * ‖w - w'‖ ^ 2 + 8 * ⟪w', u⟫ ^ 2 := by
  have h1 := rwz_sub hu z w
  have h2 : ‖rwz u z w - w'‖ ^ 2 ≤ 2 * ‖rwz u z w - w‖ ^ 2 + 2 * ‖w - w'‖ ^ 2 := by
    have e : rwz u z w - w' = (rwz u z w - w) + (w - w') := by abel
    rw [e]
    have := norm_add_le (rwz u z w - w) (w - w')
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [sq_nonneg (‖rwz u z w - w‖ - ‖w - w'‖)]
  have h3 : ⟪w, u⟫ ^ 2 ≤ 2 * ‖w - w'‖ ^ 2 + 2 * ⟪w', u⟫ ^ 2 := by
    have e : ⟪w, u⟫ = ⟪w - w', u⟫ + ⟪w', u⟫ := by rw [inner_sub_left]; ring
    have h4 : ⟪w - w', u⟫ ^ 2 ≤ ‖w - w'‖ ^ 2 := by
      have := (abs_real_inner_le_norm (w - w') u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [e]
    nlinarith [sq_nonneg (⟪w - w', u⟫ - ⟪w', u⟫)]
  linarith

/-- **Comparison for one pair of matrices.** -/
theorem cmp_one (hn : 0 < n) {b K η r : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hη : 0 < η) (hr : 0 < r) (L : ℝ) {t t' : Fin n → ℝ} {x x' : Fin n → E} {δ : E}
    (h1 : ∀ i, |t i - t' i| ≤ K * |⟪x i, δ⟫|) (h2 : ∀ i, |t' i| ≤ K) :
    Ph b (Om L t x) ≤ Ph b (Om L t' x') + n * ((2 * b)⁻¹ * K * (1 / 2 * (η * (Module.finrank ℝ E * (‖rm x‖ ^ 6 * ((n : ℝ)⁻¹) ^ 4)) + ‖δ‖ ^ 2 / η) +
      ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (r / 2 * ∑ i, ‖x i - x' i‖ ^ 2 + (∑ i, ‖x' i‖ ^ 2 + ∑ i, ‖x i‖ ^ 2) / r)))) ) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (Om_lip hb L t' t x' x).trans (add_le_add le_rfl ?_)
  have h3 : ∑ i, (|t i - t' i| * ‖x i‖ ^ 2 + |t' i| * (‖x i - x' i‖ * (‖x' i‖ + ‖x i‖))) ≤
      K * ∑ i, |⟪x i, δ⟫| * ‖x i‖ ^ 2 + K * (r / 2 * ∑ i, ‖x i - x' i‖ ^ 2 + (∑ i, ‖x' i‖ ^ 2 + ∑ i, ‖x i‖ ^ 2) / r) := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
    · have e : r / 2 * ∑ i, ‖x i - x' i‖ ^ 2 + (∑ i, ‖x' i‖ ^ 2 + ∑ i, ‖x i‖ ^ 2) / r = ∑ i, (r / 2 * ‖x i - x' i‖ ^ 2 + (‖x' i‖ ^ 2 + ‖x i‖ ^ 2) / r) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [e, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul (h2 i) (young hr) (by positivity) hK
  have h4 := sum_dev hn x δ hη
  set P := ∑ i, |⟪x i, δ⟫| * ‖x i‖ ^ 2
  set Q := r / 2 * ∑ i, ‖x i - x' i‖ ^ 2 + (∑ i, ‖x' i‖ ^ 2 + ∑ i, ‖x i‖ ^ 2) / r
  set Z := 1 / 2 * (η * (Module.finrank ℝ E * (‖rm x‖ ^ 6 * ((n : ℝ)⁻¹) ^ 4)) + ‖δ‖ ^ 2 / η)
  calc _ ≤ (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * P + K * Q)) := by gcongr
    _ = n * ((2 * b)⁻¹ * K * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * P) + (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * Q))) := by field_simp
    _ ≤ _ := by gcongr
end
end Full
