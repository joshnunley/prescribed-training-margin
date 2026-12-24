import Full.Nm3
/-! **The fitted direction for two Gaussian classes** is the direction of the signed sample mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {d n : ℕ} {a : ℝ}

/-- The first moment of an exponential tilt of a rotation invariant law on the sphere points along the tilt. -/
theorem tilt_dir [Nontrivial (Ed d)] (ha : 0 < a) (S : Ed d) : ∃ c : ℝ, 0 < c ∧ ∫ v, Real.exp (a * ⟪S, v⟫) • v ∂(sphU (Ed d)) = c • S := by
  have hσ := sphU_sph (E := Ed d)
  have := hσ.prob
  set σ := sphU (Ed d) with hs
  have inv (O : Ed d ≃ₗᵢ[ℝ] Ed d) : MeasurePreserving O σ σ := ⟨O.continuous.measurable, sphU_rot O⟩
  have bd : ∀ᵐ v ∂σ, ‖Real.exp (a * ⟪S, v⟫) • v‖ ≤ Real.exp (a * ‖S‖) := hσ.nm.mono fun v hv => by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha.le)
    have := real_inner_le_norm S v
    rwa [hv, mul_one] at this
  have i : Integrable (fun v => Real.exp (a * ⟪S, v⟫) • v) σ := (integrable_const _).mono' (by fun_prop) bd
  set M := ∫ v, Real.exp (a * ⟪S, v⟫) • v ∂σ with hM
  have ip (y : Ed d) : ⟪y, M⟫ = ∫ v, Real.exp (a * ⟪S, v⟫) * ⟪y, v⟫ ∂σ := by
    rw [hM, ← integral_inner i]; simp only [inner_smul_right]
  rcases eq_or_ne S 0 with h0 | h0
  · refine ⟨1, one_pos, ?_⟩
    rw [h0, smul_zero]
    refine ext_inner_left ℝ fun y => ?_
    rw [ip, h0, inner_zero_right]
    simp only [inner_zero_left, mul_zero, Real.exp_zero, one_mul]
    have := (inv (LinearIsometryEquiv.neg ℝ)).integral_comp (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding (fun v => ⟪y, v⟫)
    simp only [LinearIsometryEquiv.coe_neg, inner_neg_right, integral_neg] at this
    linarith
  · have n0 : 0 < ‖S‖ ^ 2 := by have := norm_pos_iff.mpr h0; positivity
    -- positive component
    have i0 : Integrable (fun v => ⟪S, v⟫) σ := (integrable_const ‖S‖).mono' (by fun_prop) (hσ.nm.mono fun v hv => by
      have := norm_inner_le_norm (𝕜 := ℝ) S v
      rwa [hv, mul_one] at this)
    have z0 : ∫ v, ⟪S, v⟫ ∂σ = 0 := by
      have := (inv (LinearIsometryEquiv.neg ℝ)).integral_comp (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding (fun v => ⟪S, v⟫)
      simp only [LinearIsometryEquiv.coe_neg, inner_neg_right, integral_neg] at this
      linarith
    have i1 : Integrable (fun v => Real.exp (a * ⟪S, v⟫) * ⟪S, v⟫) σ := by
      have := i.const_inner (𝕜 := ℝ) S
      simpa only [inner_smul_right] using this
    have pt (x : ℝ) : 0 ≤ Real.exp (a * x) * x - x := by
      rcases le_total 0 x with h | h
      · have := Real.one_le_exp (mul_nonneg ha.le h); nlinarith
      · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le h); nlinarith
    have pos : 0 < ⟪S, M⟫ := by
      have e : ⟪S, M⟫ = ∫ v, (Real.exp (a * ⟪S, v⟫) * ⟪S, v⟫ - ⟪S, v⟫) ∂σ := by rw [integral_sub i1 i0, z0, sub_zero, ip]
      rw [e]
      refine lt_of_le_of_ne (integral_nonneg fun v => pt _) fun hz => ?_
      have ae := (integral_eq_zero_iff_of_nonneg (fun v => pt _) (i1.sub i0)).mp hz.symm
      have ae2 : ∀ᵐ v ∂σ, ⟪S, v⟫ = 0 := ae.mono fun v hv => by
        have hv : Real.exp (a * ⟪S, v⟫) * ⟪S, v⟫ - ⟪S, v⟫ = 0 := hv
        by_contra hne
        have h1 : (Real.exp (a * ⟪S, v⟫) - 1) * ⟪S, v⟫ = 0 := by linarith
        have h2 := (mul_eq_zero.mp h1).resolve_right hne
        have h3 : a * ⟪S, v⟫ = 0 := by
          have : Real.exp (a * ⟪S, v⟫) = 1 := by linarith
          exact Real.exp_eq_one_iff _ |>.mp this
        exact hne ((mul_eq_zero.mp h3).resolve_left ha.ne')
      -- every direction is orthogonal to almost every point
      have ae3 : ∀ᵐ v ∂σ, ∀ i : Fin d, v i = 0 := ae_all_iff.mpr fun i => by
        obtain ⟨O, hO⟩ := Ex.rot_to (v := EuclideanSpace.single i (1:ℝ)) (w := ‖S‖⁻¹ • S) (by simp [norm_smul, h0])
        filter_upwards [(inv O).quasiMeasurePreserving.ae ae2] with v hv
        have : ⟪‖S‖⁻¹ • S, O v⟫ = 0 := by rw [inner_smul_left, hv, mul_zero]
        rw [← hO, O.inner_map_map] at this
        simpa [EuclideanSpace.inner_single_left] using this
      obtain ⟨v, h1, h2⟩ := (ae3.and hσ.nm).exists
      have : v = 0 := by ext i; exact h1 i
      rw [this, norm_zero] at h2; exact zero_ne_one h2
    refine ⟨⟪S, M⟫ / ‖S‖ ^ 2, div_pos pos n0, ?_⟩
    refine ext_inner_left ℝ fun y => ?_
    set y1 := y - (⟪S, y⟫ / ‖S‖ ^ 2) • S with hy1
    have o : ⟪S, y1⟫ = 0 := by rw [hy1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp; ring
    have o2 : ⟪y1, S⟫ = 0 := by rw [real_inner_comm]; exact o
    have z1 : ⟪y1, M⟫ = 0 := by
      let R := (ℝ ∙ y1)ᗮ.reflection
      have rS : R S = S := (ℝ ∙ y1)ᗮ.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr o2)
      have ry : R y1 = -y1 := Submodule.reflection_orthogonalComplement_singleton_eq_neg y1
      have := (inv R).integral_comp R.toHomeomorph.measurableEmbedding (fun v => Real.exp (a * ⟪S, v⟫) * ⟪y1, v⟫)
      have e1 (v : Ed d) : ⟪S, R v⟫ = ⟪S, v⟫ := by nth_rewrite 1 [← rS]; exact R.inner_map_map _ _
      have e2 (v : Ed d) : ⟪y1, R v⟫ = -⟪y1, v⟫ := by
        have : ⟪R y1, R v⟫ = ⟪y1, v⟫ := R.inner_map_map _ _
        rw [ry, inner_neg_left] at this; linarith
      simp only [e1, e2, mul_neg, integral_neg] at this
      rw [ip]; linarith
    have : y = y1 + (⟪S, y⟫ / ‖S‖ ^ 2) • S := by rw [hy1]; abel
    rw [this, inner_add_left, inner_add_left, z1, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, o2, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp; ring

/-- **The fitted direction** of two Gaussian classes is the normalized sum of the signed rows. -/
theorem locf_dir {μ : ℝ} (hμ : 0 < μ) (d n : ℕ) (x : Fin n → Unit × Ed d) : fitDir (U1 (locf μ)) d n x = dr (∑ i, (x i).2) := by
  rcases subsingleton_or_nontrivial (Ed d) with hd | hd
  · exact Subsingleton.elim _ _
  have hσ := sphU_sph (E := Ed d)
  have := hσ.prob
  set S := ∑ i, (x i).2 with hS
  obtain ⟨c, c0, e⟩ := tilt_dir hμ S
  have L (v : Ed d) : lik (U1 (locf μ)) x v = Real.exp (-(n * (μ ^ 2 / 2))) * Real.exp (μ * ⟪S, v⟫) := by
    unfold lik
    change ∏ i, Real.exp (μ * ⟪(x i).2, v⟫ - μ ^ 2 / 2) = _
    rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner]
    simp; ring
  have il : Integrable (lik (U1 (locf μ)) x) (sphU (Ed d)) := by
    have e : lik (U1 (locf μ)) x = fun v => Real.exp (-(n * (μ ^ 2 / 2))) * Real.exp (μ * ⟪S, v⟫) := funext L
    rw [e]
    refine Integrable.const_mul ((integrable_const (Real.exp (μ * ‖S‖))).mono' (by fun_prop) (hσ.nm.mono fun v hv => ?_)) _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hμ.le)
    have := real_inner_le_norm S v
    rwa [hv, mul_one] at this
  have lp (v : Ed d) : 0 < lik (U1 (locf μ)) x v := by rw [L]; positivity
  have Z : 0 < ∫ v, lik (U1 (locf μ)) x v ∂(sphU (Ed d)) := by
    rw [integral_pos_iff_support_of_nonneg (fun v => (lp v).le) il]
    have : Function.support (lik (U1 (locf μ)) x) = univ := by ext v; simp [(lp v).ne']
    rw [this, measure_univ]; exact one_pos
  set z := ∫ v, lik (U1 (locf μ)) x v ∂(sphU (Ed d)) with hz
  have P : ∫ v, v ∂(post (U1 (locf μ)) d n x) = (z⁻¹ * Real.exp (-(n * (μ ^ 2 / 2))) * c) • S := by
    rw [post, if_pos Z, integral_withDensity_eq_integral_toReal_smul₀ (by
      have : lik (U1 (locf μ)) x = fun v => Real.exp (-(n * (μ ^ 2 / 2))) * Real.exp (μ * ⟪S, v⟫) := funext L
      rw [this]; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e1 (v : Ed d) : (ENNReal.ofReal (z⁻¹ * lik (U1 (locf μ)) x v)).toReal • v = (z⁻¹ * Real.exp (-(n * (μ ^ 2 / 2)))) • Real.exp (μ * ⟪S, v⟫) • v := by
      rw [ENNReal.toReal_ofReal (mul_pos (inv_pos.mpr Z) (lp v)).le, L, smul_smul, mul_assoc]
    simp only [← hz, e1]
    rw [integral_smul, e, smul_smul]
  rw [fitDir, P, dr, dr, norm_smul, smul_smul]
  have k : 0 < z⁻¹ * Real.exp (-(n * (μ ^ 2 / 2))) * c := by positivity
  rw [Real.norm_of_nonneg k.le, mul_inv]
  congr 1
  field_simp
end Full
