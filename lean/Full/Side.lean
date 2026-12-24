import Full.Gauss
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
/-! A hidden vector `v` of law `ρ` on the unit ball is observed through `t • v + √t • g` with a
standard Gaussian vector `g`. Likelihood ratio, posterior law and change of measure. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability law on the unit ball. -/
structure Ball (ρ : Measure E) : Prop where
  prob : IsProbabilityMeasure ρ
  bd : ∀ᵐ v ∂ρ, ‖v‖ ≤ 1

/-- Log likelihood of the observation `w` at strength `t`. -/
def en (t : ℝ) (w v : E) : ℝ := ⟪w, v⟫ - t * ‖v‖ ^ 2 / 2
/-- Likelihood ratio of the observation. -/
def Zs (ρ : Measure E) (t : ℝ) (w : E) : ℝ := ∫ v, Real.exp (en t w v) ∂ρ
/-- Posterior law. -/
def tl (ρ : Measure E) (t : ℝ) (w : E) : Measure E := ρ.tilted (en t w)
/-- Mean vector. -/
def mn (ρ : Measure E) : E := ∫ v, v ∂ρ

theorem en_add (t s : ℝ) (w w' v : E) : en (t + s) (w + w') v = en t w v + en s w' v := by
  simp only [en, inner_add_left]; ring

theorem en_abs {t : ℝ} {w v : E} (hv : ‖v‖ ≤ 1) : |en t w v| ≤ ‖w‖ + |t| / 2 := by
  have h1 := abs_real_inner_le_norm w v
  have h2 : ‖w‖ * ‖v‖ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg _) hv
  have h3 : |t * ‖v‖ ^ 2 / 2| ≤ |t| / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), abs_two]
    have : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    have := mul_le_mul_of_nonneg_left this (abs_nonneg t)
    linarith
  exact (abs_sub _ _).trans (by linarith)

theorem en_meas : Measurable fun p : (ℝ × E) × E => en p.1.1 p.1.2 p.2 := by
  unfold en
  fun_prop

@[fun_prop]
theorem en_meas' {α : Type*} [MeasurableSpace α] {a : α → ℝ} {b c : α → E} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) : Measurable fun x => en (a x) (b x) (c x) :=
  en_meas.comp ((ha.prodMk hb).prodMk hc)

variable {ρ : Measure E}

theorem Ball.exp_int (hρ : Ball ρ) (t : ℝ) (w : E) : Integrable (fun v => Real.exp (en t w v)) ρ := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) (Real.exp (‖w‖ + |t| / 2)) (hρ.bd.mono fun v hv => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (le_abs_self _).trans (en_abs hv)

theorem Ball.Zs_pos (hρ : Ball ρ) (t : ℝ) (w : E) : 0 < Zs ρ t w := by
  have := hρ.prob
  exact integral_exp_pos (hρ.exp_int t w)

theorem Ball.Zs_le (hρ : Ball ρ) (t : ℝ) (w : E) : Zs ρ t w ≤ Real.exp (‖w‖ + |t| / 2) := by
  have := hρ.prob
  have h : ∫ v, Real.exp (en t w v) ∂ρ ≤ ∫ _, Real.exp (‖w‖ + |t| / 2) ∂ρ :=
    integral_mono_ae (hρ.exp_int t w) (integrable_const _) (hρ.bd.mono fun v hv =>
      Real.exp_le_exp.mpr ((le_abs_self _).trans (en_abs hv)))
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

theorem Ball.le_Zs (hρ : Ball ρ) (t : ℝ) (w : E) : Real.exp (-(‖w‖ + |t| / 2)) ≤ Zs ρ t w := by
  have := hρ.prob
  have h : ∫ _, Real.exp (-(‖w‖ + |t| / 2)) ∂ρ ≤ ∫ v, Real.exp (en t w v) ∂ρ :=
    integral_mono_ae (integrable_const _) (hρ.exp_int t w) (hρ.bd.mono fun v hv =>
      Real.exp_le_exp.mpr ((neg_le_neg (en_abs hv)).trans (neg_abs_le _)))
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

theorem Ball.tl (hρ : Ball ρ) (t : ℝ) (w : E) : Ball (tl ρ t w) := by
  have := hρ.prob
  exact ⟨isProbabilityMeasure_tilted (hρ.exp_int t w), (tilted_absolutelyContinuous ρ _).ae_le hρ.bd⟩

theorem Ball.Zs_mul (hρ : Ball ρ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (t : ℝ) (w : E) (f : E → F) :
    Zs ρ t w • ∫ v, f v ∂(Full.tl ρ t w) = ∫ v, Real.exp (en t w v) • f v ∂ρ := by
  rw [Full.tl, integral_tilted, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h := (hρ.Zs_pos t w).ne'
  rw [Zs] at h ⊢
  simp only
  rw [smul_smul, mul_div_cancel₀ _ h]

theorem Ball.Zs_add (hρ : Ball ρ) (t s : ℝ) (w w' : E) :
    Zs ρ (t + s) (w + w') = Zs ρ t w * Zs (Full.tl ρ t w) s w' := by
  have := hρ.Zs_mul t w (fun v => Real.exp (en s w' v))
  simp only [smul_eq_mul] at this
  rw [show Zs (Full.tl ρ t w) s w' = ∫ v, Real.exp (en s w' v) ∂(Full.tl ρ t w) from rfl, this, Zs]
  simp_rw [en_add, Real.exp_add]

theorem Ball.tl_add (hρ : Ball ρ) (t s : ℝ) (w w' : E) :
    Full.tl (Full.tl ρ t w) s w' = Full.tl ρ (t + s) (w + w') := by
  rw [Full.tl, Full.tl, tilted_tilted (hρ.exp_int t w), Full.tl]
  congr 1; funext v; exact (en_add t s w w' v).symm

theorem Zs_meas (ρ : Measure E) [SFinite ρ] : Measurable fun p : ℝ × E => Zs ρ p.1 p.2 := by
  have h : StronglyMeasurable fun p : (ℝ × E) × E => Real.exp (en p.1.1 p.1.2 p.2) :=
    (Real.measurable_exp.comp en_meas).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem mn_norm (hρ : Ball ρ) : ‖mn ρ‖ ≤ 1 := by
  have := hρ.prob
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) hρ.bd).trans (by simp)

theorem Ball.id_int (hρ : Ball ρ) : Integrable (fun v : E => v) ρ := by
  have := hρ.prob
  exact Integrable.of_bound (by fun_prop) 1 hρ.bd

theorem mn_inner (hρ : Ball ρ) (x : E) : ∫ v, ⟪x, v⟫ ∂ρ = ⟪x, mn ρ⟫ := integral_inner (𝕜 := ℝ) hρ.id_int x

/-- Averages over the posterior law, weighted with the likelihood ratio, are averages over the
hidden vector and its observation. -/
theorem Ball.post_id (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) {F : E → E → ℝ} (hF : Measurable (Function.uncurry F))
    {C c : ℝ} (hC : ∀ v w, ‖v‖ ≤ 1 → |F v w| ≤ C * Real.exp (c * ‖w‖)) :
    ∫ g, Zs ρ t (√t • g) * ∫ v, F v (√t • g) ∂(Full.tl ρ t (√t • g)) ∂(stdGaussian E) =
      ∫ v, ∫ g, F v (√t • g + t • v) ∂(stdGaussian E) ∂ρ := by
  have := hρ.prob
  have e1 (g : E) : Zs ρ t (√t • g) * ∫ v, F v (√t • g) ∂(Full.tl ρ t (√t • g)) =
      ∫ v, Real.exp (en t (√t • g) v) * F v (√t • g) ∂ρ := by
    simpa using hρ.Zs_mul t (√t • g) (fun v => F v (√t • g))
  simp_rw [e1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hm : StronglyMeasurable fun g : E => F v (√t • g) :=
      (hF.comp (measurable_const.prodMk (measurable_id.const_smul _))).stronglyMeasurable
    have h2 := shift_integral (√t • v) hm
    have hs : √t * √t = t := Real.mul_self_sqrt ht
    simp only [smul_eq_mul] at h2 ⊢
    convert h2.symm using 3 with g g
    · rw [en, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht, real_inner_smul_left, real_inner_smul_right]
    · rw [smul_add, smul_smul, hs]
  · have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0 0 (by simp))
      simpa using this
    have hm : Measurable (Function.uncurry fun (g v : E) => Real.exp (en t (√t • g) v) * F v (√t • g)) := by
      have h1 : Measurable fun p : E × E => Real.exp (en t (√t • p.1) p.2) := by fun_prop
      exact h1.mul (hF.comp (measurable_snd.prodMk (measurable_fst.const_smul _)))
    refine (((exp_norm_int (E := E) ((1 + c) * √t)).const_mul (C * Real.exp (|t| / 2))).comp_fst ρ).mono' hm.aestronglyMeasurable ?_
    have hb : ∀ᵐ p ∂((stdGaussian E).prod ρ), ‖p.2‖ ≤ 1 :=
      Measure.quasiMeasurePreserving_snd.ae hρ.bd
    filter_upwards [hb] with p hp
    simp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have k1 : Real.exp (en t (√t • p.1) p.2) ≤ Real.exp (√t * ‖p.1‖ + |t| / 2) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ((en_abs hp).trans (le_of_eq ?_)))
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have k2 := hC p.2 (√t • p.1) hp
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at k2
    refine (mul_le_mul k1 k2 (abs_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [show (1 + c) * √t * ‖p.1‖ = √t * ‖p.1‖ + c * (√t * ‖p.1‖) by ring, Real.exp_add, Real.exp_add]; ring

theorem Ball.plant (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) {f : E → ℝ} (hf : Measurable f)
    {C c : ℝ} (hC : ∀ w, |f w| ≤ C * Real.exp (c * ‖w‖)) :
    ∫ g, Zs ρ t (√t • g) * f (√t • g) ∂(stdGaussian E) = ∫ v, ∫ g, f (√t • g + t • v) ∂(stdGaussian E) ∂ρ := by
  rw [← hρ.post_id ht (F := fun _ w => f w) (hf.comp measurable_snd) (fun _ w _ => hC w)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have := (hρ.tl t (√t • g)).prob
  simp

theorem Ball.Zs_one (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) : ∫ g, Zs ρ t (√t • g) ∂(stdGaussian E) = 1 := by
  have := hρ.prob
  have h := hρ.plant ht (f := fun _ => 1) measurable_const (C := 1) (c := 0) (by simp)
  simpa using h

end Full
