import Full.Quad
/-! Length and direction of a Gaussian vector. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rot_char {ρ : Measure E} (hr : Ex.Rot ρ) {v w : E} (h : ‖v‖ = ‖w‖) : charFun ρ v = charFun ρ w := by
  obtain ⟨R, rfl⟩ := Ex.rot_to h
  conv_rhs => rw [← hr R]
  rw [charFun_apply, charFun_apply, integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [R.inner_map_map]

/-- There is only one rotation invariant law on the sphere. -/
theorem rot_unique {ρ ρ' : Measure E} (h : Sph ρ) (hr : Ex.Rot ρ) (h' : Sph ρ') (hr' : Ex.Rot ρ') : ρ = ρ' := by
  have := h.prob
  have := h'.prob
  obtain ⟨w, hw⟩ : ∃ w : E, ‖w‖ = 1 := h.nm.exists
  have key {μ ν : Measure E} (i : IsProbabilityMeasure ν) (hμ : Ex.Rot μ) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (r : ℝ) : ∫ v, charFun μ (r • v) ∂ν = charFun μ (r • w) := by
    have : ∫ v, charFun μ (r • v) ∂ν = ∫ _, charFun μ (r • w) ∂ν := integral_congr_ae (hν.mono fun v hv => rot_char hμ (by rw [norm_smul, norm_smul, hv, hw]))
    rw [this, integral_const, probReal_univ, one_smul]
  have sw (r : ℝ) : ∫ v, charFun ρ (r • v) ∂ρ' = ∫ v, charFun ρ' (r • v) ∂ρ := by
    simp_rw [charFun_apply]
    have i : Integrable (fun p : E × E => Complex.exp ((⟪p.2, r • p.1⟫ : ℝ) * Complex.I)) (ρ'.prod ρ) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => by rw [Complex.norm_exp_ofReal_mul_I])
    rw [integral_integral_swap i]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only [real_inner_smul_right, real_inner_comm]
  apply Measure.ext_of_charFun
  funext t
  have e (μ : Measure E) (hμ : Ex.Rot μ) : charFun μ t = charFun μ (‖t‖ • w) := rot_char hμ (by rw [norm_smul, hw, mul_one, norm_norm])
  rw [e ρ hr, e ρ' hr', ← key h'.prob hr h'.nm, ← key h.prob hr' h.nm, sw]

/-- **The direction is uniform given the length.** -/
theorem polar [Nontrivial E] {I : Set ℝ} (hI : MeasurableSet I) {f : E → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ x in {x : E | ‖x‖ ∈ I}, f (‖x‖⁻¹ • x) ∂(stdGaussian E) = stdGaussian E {x : E | ‖x‖ ∈ I} * ∫⁻ v, f v ∂(sphU E) := by
  set A : Set E := {x : E | ‖x‖ ∈ I} with hA
  have mA : MeasurableSet A := measurable_norm hI
  have m : Measurable fun x : E => ‖x‖⁻¹ • x := by fun_prop
  by_cases h0 : stdGaussian E A = 0
  · rw [h0, zero_mul, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  have ht : stdGaussian E A ≠ ⊤ := measure_ne_top _ _
  set μ := (stdGaussian E A)⁻¹ • (stdGaussian E).restrict A with hμ
  have pμ : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]⟩
  have hs : Sph (μ.map fun x : E => ‖x‖⁻¹ • x) := by
    refine ⟨Measure.isProbabilityMeasure_map m.aemeasurable, ?_⟩
    have h1 := (sphU_sph (E := E)).nm
    rw [sphU] at h1
    refine Measure.AbsolutelyContinuous.ae_le ?_ h1
    refine Measure.AbsolutelyContinuous.map ?_ m
    exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
  have hr : Ex.Rot (μ.map fun x : E => ‖x‖⁻¹ • x) := fun R => by
    have mR := R.continuous.measurable
    have e1 : (μ.map fun x : E => ‖x‖⁻¹ • x).map R = (μ.map R).map fun x : E => ‖x‖⁻¹ • x := by
      rw [Measure.map_map mR m, Measure.map_map m mR]
      congr 1
      funext x
      simp only [Function.comp, map_smul, R.norm_map]
    have e2 : R ⁻¹' A = A := by ext x; simp only [hA, mem_preimage, mem_ofPred_eq, R.norm_map]
    have e3 : μ.map R = μ := by
      rw [hμ, Measure.map_smul]
      congr 1
      conv_lhs => rw [← e2]
      rw [← Measure.restrict_map mR mA, stdGaussian_map]
    rw [e1, e3]
  have e := rot_unique hs hr sphU_sph sphU_rot
  rw [← e, lintegral_map mf m, hμ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- Variance of the square of a standard Gaussian variable. -/
def v4 : ℝ := Var[fun x : ℝ => x ^ 2; g1]

theorem v4_nn : 0 ≤ v4 := variance_nonneg _ _

theorem norm_var : Integrable (fun x : E => (‖x‖ ^ 2 - Module.finrank ℝ E) ^ 2) (stdGaussian E) ∧
    ∫ x : E, (‖x‖ ^ 2 - Module.finrank ℝ E) ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E * v4 := by
  set b := stdOrthonormalBasis ℝ E with hb
  set T : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x => ∑ i, x i • b i with hT
  have mT : Measurable T := by fun_prop
  have h0 : stdGaussian E = (Measure.pi fun _ : Fin (Module.finrank ℝ E) => g1).map T := stdGaussian_eq_map_pi_orthonormalBasis b
  have nT (x : Fin (Module.finrank ℝ E) → ℝ) : ‖T x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hT, inner_sum, real_inner_smul_right, b.inner_eq_ite]; simp
  have L2 : MemLp (fun x : ℝ => x ^ 2) 2 g1 := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact m4_int.congr (Eventually.of_forall fun x => by simp only; ring)
  have h1 := variance_sum_pi (μ := fun _ : Fin (Module.finrank ℝ E) => g1) (X := fun _ x => x ^ 2) fun _ => L2
  set P := Measure.pi fun _ : Fin (Module.finrank ℝ E) => g1 with hP
  set Y : (Fin (Module.finrank ℝ E) → ℝ) → ℝ := ∑ i, fun ω => ω i ^ 2 with hY
  have eY (x : Fin (Module.finrank ℝ E) → ℝ) : Y x = ‖T x‖ ^ 2 := by rw [nT, hY, Finset.sum_apply]
  have lY : MemLp Y 2 P := memLp_finsetSum' _ fun i _ => L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) => g1) i)
  have mn : ∫ x, Y x ∂P = Module.finrank ℝ E := by
    simp_rw [eY]
    rw [← norm_sq_mean (E := E), h0, integral_map mT.aemeasurable (by fun_prop)]
  have mS : AEStronglyMeasurable (fun x : E => (‖x‖ ^ 2 - Module.finrank ℝ E) ^ 2) (P.map T) := by fun_prop
  have i1 : Integrable (fun x => (Y x - Module.finrank ℝ E) ^ 2) P := (lY.sub (memLp_const _)).integrable_sq
  rw [variance_eq_integral lY.aemeasurable, mn] at h1
  rw [h0]
  refine ⟨(integrable_map_measure mS mT.aemeasurable).mpr (i1.congr (Eventually.of_forall fun x => by simp only [Function.comp, eY])), ?_⟩
  rw [integral_map mT.aemeasurable mS]
  simp_rw [← eY]
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, v4]

/-- The squared length is close to the dimension. -/
theorem shell_prob {δ : ℝ} (hδ : 0 < δ) (hd : 2 * v4 ≤ δ ^ 2 * Module.finrank ℝ E) (hE : 0 < Module.finrank ℝ E) :
    1 / 2 ≤ (stdGaussian E {x : E | |‖x‖ ^ 2 - Module.finrank ℝ E| ≤ δ * Module.finrank ℝ E}).toReal := by
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast hE
  obtain ⟨i, e⟩ := norm_var (E := E)
  have mA : MeasurableSet {x : E | |‖x‖ ^ 2 - d| ≤ δ * d} := measurableSet_le (by fun_prop) measurable_const
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x : E => sq_nonneg (‖x‖ ^ 2 - d)) i ((δ * d) ^ 2)
  rw [e] at h1
  have h2 : (stdGaussian E).real {x : E | |‖x‖ ^ 2 - d| ≤ δ * d}ᶜ ≤ (stdGaussian E).real {x : E | (δ * d) ^ 2 ≤ (‖x‖ ^ 2 - d) ^ 2} := by
    refine measureReal_mono fun x hx => ?_
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
    rw [← sq_abs (‖x‖ ^ 2 - d)]
    exact pow_le_pow_left₀ (by positivity) hx.le 2
  have h3 := probReal_compl_eq_one_sub (μ := stdGaussian E) mA
  have h4 : (stdGaussian E).real {x : E | (δ * d) ^ 2 ≤ (‖x‖ ^ 2 - d) ^ 2} ≤ 1 / 2 := by
    have : (δ * d) ^ 2 * (stdGaussian E).real {x : E | (δ * d) ^ 2 ≤ (‖x‖ ^ 2 - d) ^ 2} ≤ (δ * d) ^ 2 * (1 / 2) := h1.trans (by nlinarith)
    exact le_of_mul_le_mul_left this (by positivity)
  change 1 / 2 ≤ (stdGaussian E).real _
  linarith

end Full
