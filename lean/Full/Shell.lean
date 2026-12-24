import Full.Bump
/-! Two deterministic consequences of a large spherical integral. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Weighted sum of squares of the rows. -/
def qs' (t : Fin n → ℝ) (x : Fin n → E) (v : E) : ℝ := ∑ i, t i * ⟪x i, v⟫ ^ 2

/-- The operator `L - (1/n) ∑ t_i x_i x_iᵀ`. -/
def Om (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) : E →L[ℝ] E :=
  L • ContinuousLinearMap.id ℝ E - (n : ℝ)⁻¹ • ∑ i, t i • (innerSL ℝ (x i)).smulRight (x i)

theorem Om_apply (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) (v : E) : Om L t x v = L • v - (n : ℝ)⁻¹ • ∑ i, (t i * ⟪x i, v⟫) • x i := by
  simp only [Om, sub_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

theorem Om_inner (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) (v w : E) : ⟪Om L t x v, w⟫ = L * ⟪v, w⟫ - (n : ℝ)⁻¹ * ∑ i, t i * (⟪x i, v⟫ * ⟪x i, w⟫) := by
  rw [Om_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring

theorem Om_symm (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) (v w : E) : ⟪Om L t x v, w⟫ = ⟪v, Om L t x w⟫ := by
  rw [real_inner_comm (Om L t x w) v, Om_inner, Om_inner, real_inner_comm v w]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Om_quad (hn : 0 < n) (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) (v : E) : qs' t x v = n * (L * ‖v‖ ^ 2 - ⟪Om L t x v, v⟫) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Om_inner, real_inner_self_eq_norm_sq, qs']
  have e : ∑ i, t i * (⟪x i, v⟫ * ⟪x i, v⟫) = ∑ i, t i * ⟪x i, v⟫ ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  rw [e]; field_simp; ring

theorem qs'_cont (t : Fin n → ℝ) (x : Fin n → E) : Continuous (qs' t x) := by unfold qs'; fun_prop

theorem qs'_smul (t : Fin n → ℝ) (x : Fin n → E) (r : ℝ) (v : E) : qs' t x (r • v) = r ^ 2 * qs' t x v := by
  rw [qs', qs', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring

/-- Spherical integral of the likelihood. -/
def EV (t : Fin n → ℝ) (x : Fin n → E) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (Real.exp (qs' t x v / 2)) ∂(sphU E)

/-- Shell around the typical length. -/
def Sh (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (δ : ℝ) : Set E := {ξ | |‖ξ‖ ^ 2 - Module.finrank ℝ E| ≤ δ * Module.finrank ℝ E}

theorem Sh_meas (δ : ℝ) : MeasurableSet (Sh E δ) := measurableSet_le (f := fun ξ : E => |‖ξ‖ ^ 2 - Module.finrank ℝ E|) (by fun_prop) measurable_const

variable {t : Fin n → ℝ} {x : Fin n → E} {M δ : ℝ}

/-- The integral over the shell. -/
theorem shell_low [Nontrivial E] (hM : ∀ v, |qs' t x v| ≤ M * ‖v‖ ^ 2) (hδ : 0 < δ) (hδ1 : δ < 1) (hd : 2 * v4 ≤ δ ^ 2 * Module.finrank ℝ E) :
    ENNReal.ofReal (1 / 2 * Real.exp (-(δ * M / 2))) * EV t x ≤ ∫⁻ ξ in Sh E δ, ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * Module.finrank ℝ E))) ∂(stdGaussian E) := by
  have dN : 0 < Module.finrank ℝ E := Module.finrank_pos
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast dN
  have M0 : 0 ≤ M := by
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    have := (abs_nonneg _).trans (hM v); rw [hv] at this; linarith
  set I : Set ℝ := {r | |r ^ 2 - d| ≤ δ * d} with hI
  have mI : MeasurableSet I := measurableSet_le (f := fun r : ℝ => |r ^ 2 - d|) (by fun_prop) measurable_const
  have eS : Sh E δ = {ξ : E | ‖ξ‖ ∈ I} := rfl
  have mf : Measurable fun v : E => ENNReal.ofReal (Real.exp (qs' t x v / 2)) := (((qs'_cont t x).div_const 2).rexp).measurable.ennreal_ofReal
  have h1 := polar mI mf
  have h2 := shell_prob hδ hd dN
  have h3 : ENNReal.ofReal (1 / 2) ≤ stdGaussian E {ξ : E | ‖ξ‖ ∈ I} := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr h2
  rw [ENNReal.ofReal_mul (by norm_num), mul_assoc, mul_left_comm]
  refine (mul_le_mul_right (mul_le_mul_left h3 (EV t x)) _).trans ?_
  rw [EV, ← h1, eS, ← lintegral_const_mul _ (show Measurable fun ξ : E => ENNReal.ofReal (Real.exp (qs' t x (‖ξ‖⁻¹ • ξ) / 2)) from mf.comp (by fun_prop))]
  refine setLIntegral_mono (((qs'_cont t x).div_const _).rexp).measurable.ennreal_ofReal fun ξ hξ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hξ' : |‖ξ‖ ^ 2 - d| ≤ δ * d := hξ
  have r0 : 0 < ‖ξ‖ ^ 2 := by have := (abs_le.mp hξ').1; nlinarith
  have r1 : ‖ξ‖ ≠ 0 := fun h => by rw [h] at r0; norm_num at r0
  set v := ‖ξ‖⁻¹ • ξ with hv
  have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ r1]
  have ev : qs' t x ξ = ‖ξ‖ ^ 2 * qs' t x v := by rw [← qs'_smul, hv, smul_smul, mul_inv_cancel₀ r1, one_smul]
  have b := hM v
  rw [nv, one_pow, mul_one] at b
  have b2 : |(‖ξ‖ ^ 2 - d) * qs' t x v| ≤ δ * d * M := by rw [abs_mul]; exact mul_le_mul hξ' b (abs_nonneg _) (by positivity)
  have b3 := (abs_le.mp b2).1
  rw [ev, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have : ‖ξ‖ ^ 2 * qs' t x v * (2 * d)⁻¹ - (-(δ * M * 2⁻¹) + qs' t x v * 2⁻¹) = ((‖ξ‖ ^ 2 - d) * qs' t x v + δ * d * M) * (2 * d)⁻¹ := by field_simp; ring
  have : 0 ≤ ((‖ξ‖ ^ 2 - d) * qs' t x v + δ * d * M) * (2 * d)⁻¹ := mul_nonneg (by linarith) (by positivity)
  linarith

/-- **Upper bound for the determinant** when the spherical integral is not small and there is no very negative eigenvalue. -/
theorem det_up [Nontrivial E] {L c y : ℝ} (hn : 0 < n) (hc : 0 < c) (hM : ∀ v, |qs' t x v| ≤ M * ‖v‖ ^ 2) (hδ : 0 < δ) (hδ1 : δ < 1) (hd : 2 * v4 ≤ δ ^ 2 * Module.finrank ℝ E)
    (ha : ∀ v, -(c / 2) * ‖v‖ ^ 2 ≤ ⟪Om L t x v, v⟫) (hy : ENNReal.ofReal (Real.exp (-y)) ≤ EV t x) :
    Ph c (Om L t x) ≤ -(Module.finrank ℝ E * Real.log (n / Module.finrank ℝ E)) - Module.finrank ℝ E + n * L + 2 * n * c + 2 * y + 2 * Real.log 2 +
      δ * (Module.finrank ℝ E + n * (|L| + 2 * c) + M) := by
  have dN : 0 < Module.finrank ℝ E := Module.finrank_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast dN
  obtain ⟨e, a, h⟩ := spec (Om L t x) (Om_symm L t x)
  have ak (k) : -(c / 2) ≤ a k := by
    have := ha (e k)
    rw [h, dg_inner, e.norm_eq_one] at this
    have e2 : ∑ j, a j * (⟪e j, e k⟫ * ⟪e j, e k⟫) = a k := by simp [e.inner_eq_ite]
    rw [e2] at this; linarith
  have p (k) : 0 < a k + 2 * c := by linarith [ak k]
  set κ := (n : ℝ) / d with hκ
  have κ0 : 0 < κ := by positivity
  set b : Fin (Module.finrank ℝ E) → ℝ := fun k => (√(κ * (a k + 2 * c)))⁻¹ with hb
  have b0 (k) : 0 < b k := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos κ0 (p k)))
  set Y := ∑ k, Real.log (κ * (a k + 2 * c)) / 2 with hY
  have eld (ξ : E) : ld e b ξ = Y + (‖ξ‖ ^ 2 / 2 - κ / 2 * (⟪Om L t x ξ, ξ⟫ + 2 * c * ‖ξ‖ ^ 2)) := by
    have e1 : ‖ξ‖ ^ 2 = ∑ k, ⟪e k, ξ⟫ ^ 2 := (e.sum_sq_inner_right ξ).symm
    rw [ld, h, dg_inner, e1, hY, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have q := mul_pos κ0 (p k)
    simp only [hb]
    rw [inv_pow, Real.sq_sqrt q.le, Real.log_inv, Real.log_sqrt q.le]
    have : ⟪e k, ξ⟫ ^ 2 / (2 * (κ * (a k + 2 * c))⁻¹) = κ / 2 * (a k * (⟪e k, ξ⟫ * ⟪e k, ξ⟫) + 2 * c * ⟪e k, ξ⟫ ^ 2) := by field_simp
    rw [this]; ring
  -- total mass one
  have mass : ∫⁻ ξ, ENNReal.ofReal (Real.exp (ld e b ξ)) ∂(stdGaussian E) = 1 := by
    have p1 : IsProbabilityMeasure ((stdGaussian E).map (dg e b)) := Measure.isProbabilityMeasure_map (dg_cont e _).measurable.aemeasurable
    have h2 := p1.measure_univ
    rwa [dg_law e b0, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  -- lower bound on the shell
  set K := Y + d / 2 - n / 2 * (L + 2 * c) - δ / 2 * (d + n * (|L| + 2 * c)) with hK
  have low : ENNReal.ofReal (Real.exp K) * ∫⁻ ξ in Sh E δ, ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * d))) ∂(stdGaussian E) ≤ 1 := by
    rw [← mass]
    refine le_trans ?_ (setLIntegral_le_lintegral (Sh E δ) _)
    rw [← lintegral_const_mul _ (((qs'_cont t x).div_const _).rexp).measurable.ennreal_ofReal]
    have ml : Measurable (ld e b) := by unfold ld; fun_prop
    refine setLIntegral_mono ml.exp.ennreal_ofReal fun ξ hξ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hξ' : |‖ξ‖ ^ 2 - d| ≤ δ * d := hξ
    rw [eld, Om_quad hn L t x ξ, hK]
    have e1 : (n : ℝ) * (L * ‖ξ‖ ^ 2 - ⟪Om L t x ξ, ξ⟫) / (2 * d) = κ / 2 * (L * ‖ξ‖ ^ 2) - κ / 2 * ⟪Om L t x ξ, ξ⟫ := by rw [hκ]; field_simp
    have e2 : κ * d = n := by rw [hκ]; field_simp
    have b2 : |(‖ξ‖ ^ 2 - d) * (1 - κ * (L + 2 * c))| ≤ δ * d * (1 + κ * (|L| + 2 * c)) := by
      rw [abs_mul]
      refine mul_le_mul hξ' ?_ (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_pos κ0]
      have : |L + 2 * c| ≤ |L| + 2 * c := (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * c)])
      linarith [mul_le_mul_of_nonneg_left this κ0.le]
    have b3 := (abs_le.mp b2).1
    have e3 : δ * d * (1 + κ * (|L| + 2 * c)) = δ * (d + n * (|L| + 2 * c)) := by rw [← e2]; ring
    have e4 : (‖ξ‖ ^ 2 - d) * (1 - κ * (L + 2 * c)) = ‖ξ‖ ^ 2 - κ * (L + 2 * c) * ‖ξ‖ ^ 2 - d + n * (L + 2 * c) := by rw [← e2]; ring
    rw [e3, e4] at b3
    rw [e1]; linarith
  have h1 := shell_low hM hδ hδ1 hd
  have h2 := (mul_le_mul_right ((mul_le_mul_right hy _).trans h1) (ENNReal.ofReal (Real.exp K))).trans low
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  have h3 : Real.exp (K - Real.log 2 - δ * M / 2 - y) ≤ 1 := by
    refine le_trans (le_of_eq ?_) h2
    have : (1:ℝ) / 2 = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [this, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h4 := Real.exp_le_one_iff.mp h3
  -- comparison with the determinant
  have h5 : Ph c (Om L t x) ≤ 2 * Y - d * Real.log κ := by
    rw [Ph_eq hc h, hY, Finset.mul_sum]
    have : d * Real.log κ = ∑ _k : Fin (Module.finrank ℝ E), Real.log κ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Real.log_mul κ0.ne' (p k).ne']
    have q : a k ^ 2 + c ^ 2 ≤ (a k + 2 * c) ^ 2 := by nlinarith [ak k, mul_nonneg hc.le (by linarith [ak k] : 0 ≤ a k + c / 2)]
    have := Real.log_le_log (by positivity) q
    rw [Real.log_pow] at this
    push_cast at this; linarith
  rw [hK] at h4
  linarith

end Full
