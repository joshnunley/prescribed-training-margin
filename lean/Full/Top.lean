import Full.Rem
/-! **The top eigenspace of the posterior second moment.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The operator `v vᵀ`. -/
def vv (v : E) : E →L[ℝ] E := (innerSL ℝ v).smulRight v
theorem vv_apply (v x : E) : vv v x = ⟪v, x⟫ • v := rfl
theorem vv_cont : Continuous (vv : E → E →L[ℝ] E) := by unfold vv; fun_prop
theorem vv_norm (v : E) : ‖vv v‖ ≤ ‖v‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [vv_apply, norm_smul]
  have := norm_inner_le_norm (𝕜 := ℝ) v x
  have := mul_le_mul_of_nonneg_right this (norm_nonneg v)
  linarith

/-- The second moment `E[v vᵀ]`. -/
def Am (σ : Measure E) : E →L[ℝ] E := ∫ v, vv v ∂σ

variable {σ : Measure E}
theorem vv_int (hσ : Sph σ) : Integrable (vv : E → E →L[ℝ] E) σ := by
  have := hσ.prob
  exact Integrable.of_bound vv_cont.aestronglyMeasurable 1 (hσ.nm.mono fun v hv => (vv_norm v).trans (by rw [hv, mul_one]))

theorem Am_inner (hσ : Sph σ) (x y : E) : ⟪Am σ x, y⟫ = ∫ v, ⟪v, x⟫ * ⟪v, y⟫ ∂σ := by
  have i := vv_int hσ
  have i2 : Integrable (fun v => vv v x) σ := i.apply_continuousLinearMap x
  rw [Am, ContinuousLinearMap.integral_apply i, real_inner_comm, ← integral_inner i2]
  exact integral_congr_ae (Eventually.of_forall fun v => by simp only [vv_apply, real_inner_smul_right, real_inner_comm y v])

theorem Am_symm (hσ : Sph σ) : (Am σ : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
  change ⟪Am σ x, y⟫ = ⟪x, Am σ y⟫
  rw [real_inner_comm (Am σ y) x, Am_inner hσ, Am_inner hσ]
  exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)

theorem Am_nn (hσ : Sph σ) (x : E) : 0 ≤ ⟪Am σ x, x⟫ := by
  rw [Am_inner hσ]; exact integral_nonneg fun v => mul_self_nonneg _

theorem Am_meas {Ω : Type} [MeasurableSpace Ω] (κ : Kernel Ω E) [IsMarkovKernel κ] : Measurable fun ω => Am (κ ω) := by
  have h : StronglyMeasurable fun q : Ω × E => vv q.2 := (vv_cont.measurable.comp measurable_snd).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := κ)).measurable

/-- The top eigenspace. -/
def Vt' (A : E →L[ℝ] E) : Submodule ℝ E := Module.End.eigenspace (A : E →ₗ[ℝ] E) ‖A‖
/-- Orthogonal projection on the top eigenspace. -/
def Pt (A : E →L[ℝ] E) : E →L[ℝ] E := (Vt' A).starProjection

theorem Vt'_mem {A : E →L[ℝ] E} {x : E} : x ∈ Vt' A ↔ A x = ‖A‖ • x := Module.End.mem_eigenspace_iff

section
variable {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (h0 : ∀ x, 0 ≤ ⟪A x, x⟫)
include hA h0

theorem ev_mem (i : Fin (Module.finrank ℝ E)) : hA.eigenvalues rfl i ∈ Icc 0 ‖A‖ := by
  have hb := (hA.eigenvectorBasis rfl).orthonormal.1 i
  have e : A (hA.eigenvectorBasis rfl i) = hA.eigenvalues rfl i • hA.eigenvectorBasis rfl i := hA.apply_eigenvectorBasis rfl i
  have a := h0 (hA.eigenvectorBasis rfl i)
  have b := A.le_opNorm (hA.eigenvectorBasis rfl i)
  rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, hb] at a
  rw [e, norm_smul, hb, Real.norm_eq_abs, mul_one, mul_one] at b
  exact ⟨by linarith, (le_abs_self _).trans b⟩

/-- Powers of the normalized operator converge to the projection on the top eigenspace. -/
theorem pow_lim (hne : A ≠ 0) (x : E) : Tendsto (fun k : ℕ => ((‖A‖⁻¹ • A) ^ k) x) atTop (𝓝 (Pt A x)) := by
  have L0 : 0 < ‖A‖ := norm_pos_iff.mpr hne
  set b := hA.eigenvectorBasis rfl with hb
  set a := hA.eigenvalues rfl with ha
  have ab (i) : A (b i) = a i • b i := hA.apply_eigenvectorBasis rfl i
  have pw (k : ℕ) (i) : ((‖A‖⁻¹ • A) ^ k) (b i) = (‖A‖⁻¹ * a i) ^ k • b i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, smul_apply, ab, smul_smul, smul_smul]; congr 1; ring
  have ex (k : ℕ) : ((‖A‖⁻¹ • A) ^ k) x = ∑ i, (⟪b i, x⟫ * (‖A‖⁻¹ * a i) ^ k) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, pw, smul_smul]
  set y := ∑ i, (⟪b i, x⟫ * if a i = ‖A‖ then 1 else 0) • b i with hy
  have yP : Pt A x = y := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Vt'_mem.mpr ?_) fun w hw => ?_
    · rw [hy, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ab, smul_smul, smul_smul]
      split_ifs with hi
      · rw [hi]; congr 1; ring
      · simp
    · have hw' := Vt'_mem.mp hw
      have e : x - y = ∑ i, (⟪b i, x⟫ * if a i = ‖A‖ then 0 else 1) • b i := by
        conv_lhs => rw [← b.sum_repr' x]
        rw [hy, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [e, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_left]
      split_ifs with hi
      · simp
      · have s : ⟪A (b i), w⟫ = ⟪b i, A w⟫ := hA (b i) w
        rw [ab, hw', real_inner_smul_left, real_inner_smul_right] at s
        have : (a i - ‖A‖) * ⟪b i, w⟫ = 0 := by linarith
        rw [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hi), mul_zero]
  rw [yP]
  simp_rw [ex]
  refine tendsto_finsetSum _ fun i _ => Tendsto.smul_const (Tendsto.const_mul _ ?_) _
  have m := ev_mem hA h0 i
  split_ifs with hi
  · have : ‖A‖⁻¹ * a i = 1 := by rw [hi, inv_mul_cancel₀ L0.ne']
    exact tendsto_const_nhds.congr fun k => by rw [this, one_pow]
  · refine tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (inv_nonneg.mpr L0.le) m.1) ?_
    rw [inv_mul_lt_iff₀ L0, mul_one]
    exact m.2.lt_of_ne hi

/-- The norm is an eigenvalue. -/
theorem top_vec (hne : A ≠ 0) : ∃ u ∈ Vt' A, ‖u‖ = 1 := by
  have L0 : 0 < ‖A‖ := norm_pos_iff.mpr hne
  by_contra hc
  push Not at hc
  have z (x : E) : Pt A x = 0 := by
    by_contra hx
    have m : Pt A x ∈ Vt' A := Submodule.starProjection_apply_mem _ _
    exact hc _ (Submodule.smul_mem _ ‖Pt A x‖⁻¹ m) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
  -- then a power of the normalized operator is small, but its norm is one
  have cl : Tendsto (fun k : ℕ => (‖A‖⁻¹ • A) ^ k) atTop (𝓝 0) := by
    set b := hA.eigenvectorBasis rfl with hb
    refine squeeze_zero_norm (a := fun k => ∑ i, ‖((‖A‖⁻¹ • A) ^ k) (b i)‖) (fun k => ?_) ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul, mul_comm]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])) (norm_nonneg _)
    · have := tendsto_finsetSum (Finset.univ) fun i (_ : i ∈ Finset.univ) => (pow_lim hA h0 hne (b i)).norm
      simpa [z] using this
  have n1 : ‖‖A‖⁻¹ • A‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ L0.ne']
  have sa : IsSelfAdjoint (‖A‖⁻¹ • A) := by
    refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr hA
  have n2 (k : ℕ) : ‖(‖A‖⁻¹ • A) ^ 2 ^ k‖ = 1 := by
    have := IsSelfAdjoint.nnnorm_pow_two_pow (E := E →L[ℝ] E) sa k
    have h := congrArg NNReal.toReal this
    simpa [n1] using h
  have c2 := (cl.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2))).norm
  simp only [Function.comp_def, n2, norm_zero] at c2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds c2)
end

theorem Am_ne (hσ : Sph σ) : Am σ ≠ 0 := by
  have := hσ.prob
  intro h
  have a (x : E) : ∫ v, ⟪v, x⟫ * ⟪v, x⟫ ∂σ = 0 := by rw [← Am_inner hσ, h]; simp
  set b := stdOrthonormalBasis ℝ E
  have i (j) : Integrable (fun v => ⟪v, b j⟫ * ⟪v, b j⟫) σ := by
    refine Integrable.of_bound (by fun_prop) (1 * 1) (hσ.nm.mono fun v hv => ?_)
    have : ‖⟪v, b j⟫‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hv, b.orthonormal.1 j, one_mul])
    rw [norm_mul]; exact mul_le_mul this this (norm_nonneg _) zero_le_one
  have s : ∫ v, ∑ j, ⟪v, b j⟫ * ⟪v, b j⟫ ∂σ = 0 := by rw [integral_finsetSum _ fun j _ => i j]; simp [a]
  have e : ∫ v, ∑ j, ⟪v, b j⟫ * ⟪v, b j⟫ ∂σ = ∫ _v : E, (1:ℝ) ∂σ := integral_congr_ae (hσ.nm.mono fun v hv => by
    have := b.sum_inner_mul_inner v v
    rw [real_inner_self_eq_norm_sq, hv, one_pow] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm v (b j)])
  rw [e] at s
  simp at s

/-- **Measurability of the projected vector.** -/
theorem Pt_meas {Ω : Type} [MeasurableSpace Ω] (κ : Kernel Ω E) [IsMarkovKernel κ] (hκ : ∀ ω, Sph (κ ω)) {f : Ω → E} (mf : Measurable f) : Measurable fun ω => Pt (Am (κ ω)) (f ω) := by
  have mA := Am_meas κ
  refine measurable_of_tendsto_metrizable (f := fun k ω => ((‖Am (κ ω)‖⁻¹ • Am (κ ω)) ^ k) (f ω)) (fun k => ?_) (tendsto_pi_nhds.mpr fun ω => pow_lim (Am_symm (hκ ω)) (Am_nn (hκ ω)) (Am_ne (hκ ω)) (f ω))
  have c : Continuous fun q : ((E →L[ℝ] E) × E) => (q.1 ^ k) q.2 := by fun_prop
  exact c.measurable.comp ((mA.norm.inv.smul mA).prodMk mf)

/-- A Gaussian vector is almost surely not orthogonal to a fixed one. -/
theorem gauss_ne {b : E} (hb : b ≠ 0) : ∀ᵐ g ∂(stdGaussian E), ⟪g, b⟫ ≠ 0 := by
  have h := inner_any b (F := ({0} : Set ℝ).indicator 1) (measurable_one.indicator (measurableSet_singleton 0))
  have mS : MeasurableSet {g : E | ⟪g, b⟫ = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
  have l : ∫ x, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) ⟪x, b⟫ ∂(stdGaussian E) = (stdGaussian E).real {g : E | ⟪g, b⟫ = 0} := by
    rw [← integral_indicator_one mS]; rfl
  have r : ∫ x, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (‖b‖ * x) ∂g1 = 0 := by
    have : ∀ᵐ x ∂g1, x ≠ 0 := by
      have : NullSingletonClass g1 := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := g1) 0)
    rw [integral_congr_ae (g := fun _ => 0) (this.mono fun x hx => by simp [hb, hx])]; simp
  rw [l, r] at h
  have := (measureReal_eq_zero_iff).mp h
  exact measure_eq_zero_iff_ae_notMem.mp this
end Full
