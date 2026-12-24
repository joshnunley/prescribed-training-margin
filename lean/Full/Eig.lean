import Full.Tan5
import Mathlib.Analysis.InnerProductSpace.Spectrum
/-! Gaussian vectors with a covariance that is diagonal in an orthonormal basis. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Density of a scaled standard Gaussian variable. -/
def wd (b x : ℝ) : ℝ := Real.exp (-Real.log b + x ^ 2 / 2 - x ^ 2 / (2 * b ^ 2))

theorem wd_meas (b : ℝ) : Measurable (wd b) := by unfold wd; fun_prop

theorem scale_law {b : ℝ} (hb : 0 < b) : g1.map (fun x => b * x) = g1.withDensity fun x => ENNReal.ofReal (wd b x) := by
  have v0 : (b ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (pow_pos hb 2)).ne'
  have h1 : g1.map (fun x => b * x) = gaussianReal 0 (b ^ 2).toNNReal := by
    refine (gaussianReal_map_const_mul (μ := 0) (v := 1) b).trans ?_
    rw [mul_zero, mul_one]
    congr 1
    exact (Real.toNNReal_of_nonneg (sq_nonneg b)).symm
  rw [h1, gaussianReal_of_var_ne_zero _ v0, show g1 = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (wd_meas b).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have e : b⁻¹ = Real.exp (-Real.log b) := by rw [Real.exp_neg, Real.exp_log hb]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, wd, Real.coe_toNNReal _ (sq_nonneg b)]
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hb.le, mul_inv, mul_assoc, mul_assoc, e, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Products of laws with densities. -/
theorem pi_dens' {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (h1 : ∀ i, IsProbabilityMeasure (μ.withDensity (f i))) :
    (Measure.pi fun _ : ι => μ).withDensity (fun ω => ∏ i, f i (ω i)) = Measure.pi fun i : ι => μ.withDensity (f i) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hi (i : ι) : Measurable ((s i).indicator (f i)) := (hf i).indicator (hs i)
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : ι => μ) Finset.univ (fun i ω => (s i).indicator (f i) (ω i))
    (iIndepFun_pi fun i => (hi i).aemeasurable) (fun i => (hi i).comp (measurable_pi_apply i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine Eq.trans (lintegral_congr fun ω => ?_) (h2.trans (Finset.prod_congr rfl fun i _ => ?_))
  · by_cases h : ω ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) (f i)).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, ω i ∉ s i := by simpa [mem_univ_pi] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi (f i))).symm
  · rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
    exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hi i)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)

/-- The operator with eigenvalues `b` in the basis `e`. -/
def dg (b : ι → ℝ) (v : E) : E := ∑ k, (b k * ⟪e k, v⟫) • e k

theorem dg_cont (b : ι → ℝ) : Continuous (dg e b) := by unfold dg; fun_prop

theorem dg_inner (b : ι → ℝ) (v w : E) : ⟪dg e b v, w⟫ = ∑ k, b k * (⟪e k, v⟫ * ⟪e k, w⟫) := by
  rw [dg, sum_inner]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]; ring

theorem dg_symm (b : ι → ℝ) (v w : E) : ⟪dg e b v, w⟫ = ⟪v, dg e b w⟫ := by
  rw [dg_inner, real_inner_comm, dg_inner]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dg_coord (b : ι → ℝ) (v : E) (k : ι) : ⟪e k, dg e b v⟫ = b k * ⟪e k, v⟫ := by
  classical
  rw [dg, inner_sum]
  simp_rw [real_inner_smul_right, e.inner_eq_ite]
  simp

theorem dg_sq (b : ι → ℝ) (v : E) : ‖dg e b v‖ ^ 2 = ∑ k, b k ^ 2 * ⟪e k, v⟫ ^ 2 := by
  rw [← e.sum_sq_inner_right]
  exact Finset.sum_congr rfl fun k _ => by rw [dg_coord]; ring

theorem dg_dg (b b' : ι → ℝ) (v : E) : dg e b (dg e b' v) = dg e (fun k => b k * b' k) v := by
  conv_lhs => rw [dg]
  simp_rw [dg_coord, ← mul_assoc]
  rfl

theorem dg_le {b : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ k, |b k| ≤ B) (v : E) : ‖dg e b v‖ ≤ B * ‖v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [dg_sq, mul_pow, ← e.sum_sq_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2

/-- Logarithm of the density. -/
def ld (b : ι → ℝ) (x : E) : ℝ := ∑ k, (-Real.log (b k) + ⟪e k, x⟫ ^ 2 / 2 - ⟪e k, x⟫ ^ 2 / (2 * b k ^ 2))

/-- **Law of a Gaussian vector after a diagonal map.** -/
theorem dg_law {b : ι → ℝ} (hb : ∀ k, 0 < b k) : (stdGaussian E).map (dg e b) = (stdGaussian E).withDensity fun x => ENNReal.ofReal (Real.exp (ld e b x)) := by
  have h0 := stdGaussian_eq_map_pi_orthonormalBasis e
  set T : (ι → ℝ) → E := fun x => ∑ i, x i • e i with hT
  have mT : Measurable T := by fun_prop
  have h0' : stdGaussian E = (Measure.pi fun _ : ι => g1).map T := h0
  have coord (x : ι → ℝ) (k : ι) : ⟪e k, T x⟫ = x k := by
    classical
    simp only [hT, inner_sum, real_inner_smul_right, e.inner_eq_ite]; simp
  have mD : Measurable fun x : ι → ℝ => fun k => b k * x k := by fun_prop
  have h1 : (stdGaussian E).map (dg e b) = ((Measure.pi fun _ : ι => g1).map fun x => fun k => b k * x k).map T := by
    rw [h0', Measure.map_map (dg_cont e b).measurable mT, Measure.map_map mT mD]
    congr 1
    funext x
    simp only [Function.comp, dg, coord]
    rfl
  have h2 : (Measure.pi fun _ : ι => g1).map (fun x => fun k => b k * x k) = Measure.pi fun k => g1.withDensity fun x => ENNReal.ofReal (wd (b k) x) := by
    have : ∀ k, SigmaFinite (g1.map fun x => b k * x) := fun k => by
      have := Measure.isProbabilityMeasure_map (μ := g1) (by fun_prop : Measurable fun x : ℝ => b k * x).aemeasurable
      infer_instance
    rw [Measure.pi_map_pi fun k => (by fun_prop : Measurable fun x : ℝ => b k * x).aemeasurable]
    congr 1
    funext k
    exact scale_law (hb k)
  have pr (k : ι) : IsProbabilityMeasure (g1.withDensity fun x => ENNReal.ofReal (wd (b k) x)) := by
    rw [← scale_law (hb k)]
    exact Measure.isProbabilityMeasure_map (by fun_prop : Measurable fun x : ℝ => b k * x).aemeasurable
  have ml : Measurable (ld e b) := by unfold ld; fun_prop
  rw [h1, h2, ← pi_dens' g1 (fun k => (wd_meas (b k)).ennreal_ofReal) pr, h0']
  ext s hs
  rw [Measure.map_apply mT hs, withDensity_apply _ (mT hs), withDensity_apply _ hs, setLIntegral_map hs ml.exp.ennreal_ofReal mT]
  refine lintegral_congr fun x => ?_
  refine (ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun k => wd (b k) (x k)) fun k _ => (Real.exp_pos _).le).symm.trans ?_
  simp only [wd, ld, coord, ← Real.exp_sum]

/-- Every symmetric operator is diagonal in some orthonormal basis. -/
theorem spec (A : E →L[ℝ] E) (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) : ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (a : Fin (Module.finrank ℝ E) → ℝ), ∀ v, A v = dg e a v := by
  have hs : (A : E →ₗ[ℝ] E).IsSymmetric := fun v w => hA v w
  refine ⟨hs.eigenvectorBasis rfl, hs.eigenvalues rfl, fun v => ?_⟩
  have h1 := (hs.eigenvectorBasis rfl).sum_repr v
  conv_lhs => rw [← h1, map_sum]
  rw [dg]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := hs.apply_eigenvectorBasis rfl k
  rw [map_smul, show A (hs.eigenvectorBasis rfl k) = (A : E →ₗ[ℝ] E) (hs.eigenvectorBasis rfl k) from rfl, h2, OrthonormalBasis.repr_apply_apply, smul_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [mul_comm]

/-- Quadratic form of `A ^ 2 + c ^ 2`. -/
def qf (c : ℝ) (A : E →L[ℝ] E) (x : E) : ℝ := ‖A x‖ ^ 2 + c ^ 2 * ‖x‖ ^ 2

/-- Integral of the Gaussian density with that quadratic form. -/
def Zf (c : ℝ) (A : E →L[ℝ] E) : ℝ := ∫ x, Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2) ∂(stdGaussian E)

/-- Half the logarithm of the determinant of `A ^ 2 + c ^ 2`. -/
def Ph (c : ℝ) (A : E →L[ℝ] E) : ℝ := -Real.log (Zf c A)

/-- The operator `(A ^ 2 + c ^ 2) ^ (-1/2)`. -/
def bi (c : ℝ) (a : ι → ℝ) (k : ι) : ℝ := (√(a k ^ 2 + c ^ 2))⁻¹

theorem bi_pos {c : ℝ} (hc : 0 < c) (a : ι → ℝ) (k : ι) : 0 < bi c a k := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem bi_sq {c : ℝ} (hc : 0 < c) (a : ι → ℝ) (k : ι) : bi c a k ^ 2 = (a k ^ 2 + c ^ 2)⁻¹ := by
  rw [bi, inv_pow, Real.sq_sqrt (by positivity)]

theorem ld_bi {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E} {a : ι → ℝ} (h : ∀ v, A v = dg e a v) (x : E) :
    ld e (bi c a) x = ∑ k, Real.log (a k ^ 2 + c ^ 2) / 2 + (‖x‖ ^ 2 / 2 - qf c A x / 2) := by
  have e1 : ‖x‖ ^ 2 = ∑ k, ⟪e k, x⟫ ^ 2 := (e.sum_sq_inner_right x).symm
  rw [ld, qf, h, dg_sq, e1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have p0 : 0 < a k ^ 2 + c ^ 2 := by positivity
  rw [bi_sq hc, bi, Real.log_inv, Real.log_sqrt p0.le]
  field_simp
  ring

variable {e}

/-- The Gaussian law with that quadratic form. -/
theorem gibbs_law {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E} {a : ι → ℝ} (h : ∀ v, A v = dg e a v) :
    (stdGaussian E).map (dg e (bi c a)) = (stdGaussian E).withDensity fun x => ENNReal.ofReal (Real.exp (∑ k, Real.log (a k ^ 2 + c ^ 2) / 2) * Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2)) := by
  rw [dg_law e (bi_pos hc a)]
  simp_rw [ld_bi e hc h, Real.exp_add]

theorem Zf_int {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E} {a : ι → ℝ} (h : ∀ v, A v = dg e a v) :
    Integrable (fun x => Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2)) (stdGaussian E) ∧ Zf c A = Real.exp (-∑ k, Real.log (a k ^ 2 + c ^ 2) / 2) := by
  have m1 : Measurable fun x : E => Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2) := by unfold qf; fun_prop
  have p1 : IsProbabilityMeasure ((stdGaussian E).map (dg e (bi c a))) := Measure.isProbabilityMeasure_map (dg_cont e _).measurable.aemeasurable
  have h2 := p1.measure_univ
  rw [gibbs_law hc h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  set K := Real.exp (∑ k, Real.log (a k ^ 2 + c ^ 2) / 2) with hK
  have K0 : 0 < K := Real.exp_pos _
  have i1 : Integrable (fun x => K * Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2)) (stdGaussian E) :=
    ⟨(m1.const_mul K).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity), h2]; exact ENNReal.one_lt_top⟩
  have h3 : ∫ x, K * Real.exp (‖x‖ ^ 2 / 2 - qf c A x / 2) ∂(stdGaussian E) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) i1.aestronglyMeasurable, h2, ENNReal.toReal_one]
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr K0.ne') _).mp i1, ?_⟩
  rw [integral_const_mul] at h3
  rw [Real.exp_neg, ← hK, Zf]
  exact eq_inv_of_mul_eq_one_right h3

theorem Ph_eq {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E} {a : ι → ℝ} (h : ∀ v, A v = dg e a v) : Ph c A = ∑ k, Real.log (a k ^ 2 + c ^ 2) / 2 := by
  rw [Ph, (Zf_int hc h).2, Real.log_exp, neg_neg]

end Full
