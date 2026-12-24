import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.Tilted
/-! Shifts, sums and moments of a standard Gaussian vector. The first four statements are taken
from the public repository `gaussian-projection-pursuit` (`Shift.lean`). -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Full
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem int_sub {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α} {f g : α → F}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

/-- Exponential moment with a real and an imaginary direction. -/
theorem std_exp (h t : E) : ∫ x, Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian E) =
    Complex.exp (((‖h‖ ^ 2 - ‖t‖ ^ 2) / 2 : ℝ) + ((⟪h, t⟫ : ℝ) : ℂ) * Complex.I) := by
  let b := stdOrthonormalBasis ℝ E
  have hc : Continuous fun x : E => Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop)) hc.aestronglyMeasurable]
  have e (x : Fin (Module.finrank ℝ E) → ℝ) :
      Complex.exp (((⟪∑ i, x i • b i, h⟫ : ℝ) : ℂ) + ((⟪∑ i, x i • b i, t⟫ : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((⟪b i, h⟫ : ℝ) + (⟪b i, t⟫ : ℝ) * Complex.I) * (x i : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [sum_inner, real_inner_smul_left, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [show stdOrthonormalBasis ℝ E = b from rfl, e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ => gaussianReal 0 1)
    (f := fun i (y : ℝ) => Complex.exp (((⟪b i, h⟫ : ℝ) + (⟪b i, t⟫ : ℝ) * Complex.I) * (y : ℂ)))]
  have g (z : ℂ) : ∫ y : ℝ, Complex.exp (z * (y : ℂ)) ∂(gaussianReal 0 1) = Complex.exp (z ^ 2 / 2) := by
    have := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
    simpa [complexMGF] using this
  simp_rw [g]
  rw [← Complex.exp_sum]
  congr 1
  have h1 : ‖h‖ ^ 2 = ∑ i, ⟪b i, h⟫ ^ 2 := (b.sum_sq_inner_right h).symm
  have h2 : ‖t‖ ^ 2 = ∑ i, ⟪b i, t⟫ ^ 2 := (b.sum_sq_inner_right t).symm
  have h3 : ⟪h, t⟫ = ∑ i, ⟪b i, h⟫ * ⟪b i, t⟫ := by
    rw [← b.sum_inner_mul_inner h t]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [h1, h2, h3]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Complex.I_sq
  linear_combination (((⟪b i, t⟫ : ℝ) : ℂ) ^ 2 / 2) * this

theorem std_exp_real (h : E) : ∫ x, Real.exp ⟪x, h⟫ ∂(stdGaussian E) = Real.exp (‖h‖ ^ 2 / 2) := by
  have := std_exp h 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at this
  rw [← Complex.ofReal_inj, Complex.ofReal_exp, ← this, ← integral_complex_ofReal]
  simp

theorem std_exp_int (h : E) : Integrable (fun x => Real.exp ⟪x, h⟫) (stdGaussian E) := by
  by_contra hh
  have := std_exp_real h
  rw [integral_undef hh] at this
  exact (Real.exp_pos _).ne this

/-- The exponential tilt of a standard Gaussian is a shift. -/
theorem std_tilt (h : E) : (stdGaussian E).tilted (fun x => ⟪x, h⟫) = (stdGaussian E).map (fun x => x + h) := by
  have := isProbabilityMeasure_tilted (std_exp_int h)
  have : IsProbabilityMeasure ((stdGaussian E).map (fun x => x + h)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_apply, integral_tilted, integral_map (by fun_prop) (by fun_prop)]
  have e1 (x : E) : (Real.exp ⟪x, h⟫ / ∫ y, Real.exp ⟪y, h⟫ ∂(stdGaussian E)) • Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [std_exp_real, ← Real.exp_sub, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 (x : E) : Complex.exp (⟪x + h, t⟫ * Complex.I) =
      Complex.exp (((⟪h, t⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪x, 0⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, inner_add_left]
    congr 1; push_cast; simp; ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, std_exp, std_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [norm_zero, inner_zero_left]
  push_cast; ring


theorem shift_lintegral (h : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x + h) ∂(stdGaussian E) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (⟪x, h⟫ - ‖h‖ ^ 2 / 2)) * f x ∂(stdGaussian E) := by
  rw [← lintegral_map (f := f) (g := fun x => x + h) hf (by fun_prop), ← std_tilt, lintegral_tilted, std_exp_real]
  simp_rw [Real.exp_sub]

theorem shift_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E) {f : E → F}
    (hf : StronglyMeasurable f) :
    ∫ x, f (x + h) ∂(stdGaussian E) =
      ∫ x, Real.exp (⟪x, h⟫ - ‖h‖ ^ 2 / 2) • f x ∂(stdGaussian E) := by
  rw [← integral_map (f := f) (φ := fun x => x + h) (by fun_prop) hf.aestronglyMeasurable, ← std_tilt,
    integral_tilted, std_exp_real]
  simp_rw [Real.exp_sub]

/-- Sums of independent Gaussian vectors. -/
theorem std_sum {a b c : ℝ} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => a • p.1 + b • p.2) =
      (stdGaussian E).map (fun x => c • x) := by
  have : IsProbabilityMeasure (((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E => a • p.1 + b • p.2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure ((stdGaussian E).map (fun x => c • x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have key (s : ℝ) (t : E) : ∫ x, Complex.exp ((⟪s • x, t⟫ : ℝ) * Complex.I) ∂(stdGaussian E) =
      Complex.exp (-(s ^ 2 * ‖t‖ ^ 2 / 2 : ℝ)) := by
    have := charFun_stdGaussian (E := E) (s • t)
    rw [charFun_apply] at this
    simp_rw [real_inner_smul_left, ← real_inner_smul_right]
    rw [this, ← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1; push_cast; ring
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop), key]
  have e (p : E × E) : Complex.exp ((⟪a • p.1 + b • p.2, t⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪a • p.1, t⟫ : ℝ) * Complex.I) * Complex.exp ((⟪b • p.2, t⟫ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, inner_add_left]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_prod_mul (fun x : E => Complex.exp ((⟪a • x, t⟫ : ℝ) * Complex.I))
    (fun x : E => Complex.exp ((⟪b • x, t⟫ : ℝ) * Complex.I)), key, key, ← Complex.exp_add, ← h]
  congr 1; push_cast; ring

theorem sum_lintegral {a b c : ℝ} (h : a ^ 2 + b ^ 2 = c ^ 2) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (c • x) ∂(stdGaussian E) = ∫⁻ x, ∫⁻ y, f (a • x + b • y) ∂(stdGaussian E) ∂(stdGaussian E) := by
  rw [← lintegral_map (f := f) (g := fun x => c • x) hf (by fun_prop), ← std_sum h, lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]

theorem sum_integral {a b c : ℝ} (h : a ^ 2 + b ^ 2 = c ^ 2) {f : E → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (c • x)) (stdGaussian E)) :
    ∫ x, f (c • x) ∂(stdGaussian E) = ∫ x, ∫ y, f (a • x + b • y) ∂(stdGaussian E) ∂(stdGaussian E) := by
  have hi' : Integrable f ((stdGaussian E).map (fun x => c • x)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).2 hi
  rw [← integral_map (f := f) (φ := fun x => c • x) (by fun_prop) hf.aestronglyMeasurable, ← std_sum h] at *
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod]
  exact (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).1 hi'

theorem inner_int (v : E) : Integrable (fun x : E => ⟪x, v⟫) (stdGaussian E) :=
  (IsGaussian.integrable_id (μ := stdGaussian E)).inner_const v

theorem inner_mean (v : E) : ∫ x : E, ⟪x, v⟫ ∂(stdGaussian E) = 0 := by
  have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian E)) v
  simp only [id, integral_id_stdGaussian, inner_zero_right] at h
  simp_rw [real_inner_comm v]; exact h

theorem norm_sq_int : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (by norm_num)

theorem inner_sq (v : E) : ∫ x : E, ⟪x, v⟫ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  have h := variance_dual_stdGaussian (E := E) (innerSL ℝ v)
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _)] at h
  simpa [real_inner_comm] using h

theorem inner_sq_int (u v : E) : Integrable (fun x : E => ⟪x, u⟫ * ⟪x, v⟫) (stdGaussian E) := by
  refine ((norm_sq_int (E := E)).mul_const (‖u‖ * ‖v‖)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_real_inner_le_norm x u
  have h2 := abs_real_inner_le_norm x v
  calc |⟪x, u⟫| * |⟪x, v⟫| ≤ (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * (‖u‖ * ‖v‖) := by ring

theorem inner_cov (u v : E) : ∫ x : E, ⟪x, u⟫ * ⟪x, v⟫ ∂(stdGaussian E) = ⟪u, v⟫ := by
  have h1 := inner_sq (u + v)
  have h2 := inner_sq (u - v)
  have h3 : ∫ x : E, (⟪x, u + v⟫ ^ 2 - ⟪x, u - v⟫ ^ 2) ∂(stdGaussian E) = 4 * ∫ x : E, ⟪x, u⟫ * ⟪x, v⟫ ∂(stdGaussian E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [inner_add_right, inner_sub_right]; ring
  have i (w : E) : Integrable (fun x : E => ⟪x, w⟫ ^ 2) (stdGaussian E) := by
    simpa [sq] using inner_sq_int w w
  rw [integral_sub (i _) (i _), h1, h2, @norm_add_sq_real, @norm_sub_sq_real] at h3
  linarith

theorem norm_sq_mean : ∫ x : E, ‖x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have h (x : E) : ‖x‖ ^ 2 = ∑ i, ⟪x, b i⟫ ^ 2 := by
    rw [← b.sum_sq_inner_right x]; simp_rw [real_inner_comm]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => by simpa [sq] using inner_sq_int (b i) (b i))]
  simp_rw [inner_sq, b.norm_eq_one]
  simp

/-- Every exponential of the norm is integrable. -/
theorem exp_norm_int (c : ℝ) : Integrable (fun x : E => Real.exp (c * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (h.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have : c ^ 2 / (4 * C) + C * ‖x‖ ^ 2 - c * ‖x‖ = (c - 2 * C * ‖x‖) ^ 2 / (4 * C) := by field_simp; ring
  have h2 : 0 ≤ (c - 2 * C * ‖x‖) ^ 2 / (4 * C) := by positivity
  linarith

/-- Integrability of a function with exponential growth. -/
theorem tame_int {F : Type*} [NormedAddCommGroup F] {f : E → F} (hf : AEStronglyMeasurable f (stdGaussian E)) {C c : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖)) : Integrable f (stdGaussian E) :=
  ((exp_norm_int c).const_mul C).mono' hf (Eventually.of_forall h)

end Full
