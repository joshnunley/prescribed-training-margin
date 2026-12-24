import Full.Fh1
/-! **Smoothing of a log-concave density ratio**: a comparison of the Fisher information of `h` and of its smoothed version without a derivative in the level. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {h ℓ F : ℝ → ℝ} {K L t y : ℝ}

/-- A bounded positive log-concave function `h` with `ℓ = (log h)'` and `E G² = 1`. -/
structure Lcv (h ℓ : ℝ → ℝ) (K : ℝ) : Prop where
  pos : ∀ x, 0 < h x
  bd : ∀ x, h x ≤ K
  lb : ∀ x, |ℓ x| ≤ K
  der : ∀ x, HasDerivAt h (h x * ℓ x) x
  an : Antitone ℓ
  sq : ∫ x, x ^ 2 * h x ∂g1 = ∫ x, h x ∂g1

/-- Rotation of the pair `(y, z)`. -/
theorem rot_yz (t0 : 0 ≤ t) (t1 : t ≤ 1) {G : ℝ × ℝ → ℝ} (mG : Measurable G) :
    (Integrable (fun p : ℝ × ℝ => G (√t * p.1 + √(1 - t) * p.2, p.1)) (g1.prod g1) ↔ Integrable (fun p : ℝ × ℝ => G (p.1, √t * p.1 - √(1 - t) * p.2)) (g1.prod g1)) ∧
      ∫ p : ℝ × ℝ, G (√t * p.1 + √(1 - t) * p.2, p.1) ∂(g1.prod g1) = ∫ p : ℝ × ℝ, G (p.1, √t * p.1 - √(1 - t) * p.2) ∂(g1.prod g1) := by
  have r := rot_mp (Real.arccos √t)
  have s1 : √t ≤ 1 := Real.sqrt_le_one.mpr t1
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg t]) s1, Real.sin_arccos, Real.sq_sqrt t0] at r
  have a := mpint r (F := fun p : ℝ × ℝ => G (p.1, √t * p.1 - √(1 - t) * p.2)) (by fun_prop)
  have q1 := Real.sq_sqrt t0
  have q2 := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
  have e (p : ℝ × ℝ) : √t * (√t * p.1 + √(1 - t) * p.2) - √(1 - t) * (-√(1 - t) * p.1 + √t * p.2) = p.1 := by
    have : √t * (√t * p.1 + √(1 - t) * p.2) - √(1 - t) * (-√(1 - t) * p.1 + √t * p.2) = (√t ^ 2 + √(1 - t) ^ 2) * p.1 := by ring
    rw [this, q1, q2]; ring
  simp only [e] at a
  exact ⟨a.1.symm, a.2⟩

/-- Smoothing keeps the integral. -/
theorem hsd_int (t0 : 0 ≤ t) (t1 : t ≤ 1) (mF : Measurable F) (iF : Integrable F g1) : Integrable (hsd F t) g1 ∧ ∫ y, hsd F t y ∂g1 = ∫ x, F x ∂g1 := by
  have a : MeasurePreserving (fun p : ℝ × ℝ => √t * p.1 + √(1 - t) * p.2) (g1.prod g1) g1 := ⟨by fun_prop, g1_mix t0 t1⟩
  have b := mpint a mF
  have i := b.1.mp iF
  exact ⟨i.integral_prod_left, by rw [← b.2, integral_prod _ i]; rfl⟩

/-- Smoothing and the first moment. -/
theorem hsd_yint (t0 : 0 ≤ t) (t1 : t ≤ 1) (mF : Measurable F) (iF : Integrable F g1) (iy : Integrable (fun x => x * F x) g1) :
    Integrable (fun y => y * hsd F t y) g1 ∧ ∫ y, y * hsd F t y ∂g1 = √t * ∫ x, x * F x ∂g1 := by
  have r := rot_yz t0 t1 (G := fun q => q.2 * F q.1) (by fun_prop)
  have j1 : Integrable (fun p : ℝ × ℝ => p.1 * F p.1 * 1) (g1.prod g1) := iy.mul_prod (integrable_const 1)
  have j2 : Integrable (fun p : ℝ × ℝ => F p.1 * p.2) (g1.prod g1) := iF.mul_prod g1_id_int
  have e (p : ℝ × ℝ) : √t * (p.1 * F p.1 * 1) - √(1 - t) * (F p.1 * p.2) = (√t * p.1 - √(1 - t) * p.2) * F p.1 := by ring
  have j3 := ((j1.const_mul √t).sub (j2.const_mul √(1 - t))).congr (Eventually.of_forall e)
  have i := r.1.mpr j3
  have e2 : (fun y => y * hsd F t y) = fun y => ∫ z, y * F (√t * y + √(1 - t) * z) ∂g1 := by funext y; exact (integral_const_mul _ _).symm
  rw [e2]
  refine ⟨i.integral_prod_left, ?_⟩
  have h1 := integral_prod_mul (μ := g1) (ν := g1) (fun x => x * F x) fun _ => (1:ℝ)
  have h2 := integral_prod_mul (μ := g1) (ν := g1) F fun x => x
  rw [← integral_prod _ i, r.2, ← integral_congr_ae (Eventually.of_forall e), integral_sub (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul, h1, h2, g1_lin]
  simp

theorem ln_ib (mF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) (u v : ℝ) : Integrable (fun z => F (u + v * z)) g1 :=
  Integrable.of_bound (mF.comp (by fun_prop)).aestronglyMeasurable B (Eventually.of_forall fun z => hB _)
theorem ln_ibx (mF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) (u v : ℝ) : Integrable (fun z => (u + v * z) * F (u + v * z)) g1 := by
  have a : Integrable (fun z : ℝ => u + v * z) g1 := (integrable_const u).add (g1_id_int.const_mul v)
  exact a.mul_bdd (c := B) (mF.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => hB _)

namespace Lcv
variable (V : Lcv h ℓ K)
include V

theorem cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (V.der x).continuousAt
theorem ml : Measurable ℓ := V.an.measurable
theorem K0 : 0 < K := (V.pos 0).trans_le (V.bd 0)
theorem abd (x : ℝ) : |h x| ≤ K := by rw [abs_of_pos (V.pos x)]; exact V.bd x
theorem dbd (x : ℝ) : |h x * ℓ x| ≤ K * K := by
  rw [abs_mul, abs_of_pos (V.pos x)]
  exact mul_le_mul (V.bd x) (V.lb x) (abs_nonneg _) V.K0.le

/-- The derivative of the smoothed function. -/
theorem hder (t b : ℝ) : HasDerivAt (hsd h t) (√t * hsd (fun x => h x * ℓ x) t b) b := by
  have mh := V.cont.measurable
  have ml := V.ml
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (F := fun b z => h (√t * b + √(1 - t) * z)) (F' := fun b z => √t * (h (√t * b + √(1 - t) * z) * ℓ (√t * b + √(1 - t) * z))) (x₀ := b)
    (bound := fun _ => √t * (K * K)) (s := univ) univ_mem (Eventually.of_forall fun b => (mh.comp (by fun_prop)).aestronglyMeasurable) (ln_ib mh V.abd _ _) (((mh.comp (by fun_prop)).mul (ml.comp (by fun_prop))).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun z b _ => ?_) (integrable_const _) (Eventually.of_forall fun z b _ => ?_)
  · rw [integral_const_mul] at this; exact this.2
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (V.dbd _) (Real.sqrt_nonneg _)
  · have d := (V.der (√t * b + √(1 - t) * z)).comp b (((hasDerivAt_id' b).const_mul √t).add_const (√(1 - t) * z))
    convert! d using 1
    ring

theorem hpos (t b : ℝ) : 0 < hsd h t b := by
  have i := ln_ib V.cont.measurable V.abd (√t * b) √(1 - t)
  refine (integral_pos_iff_support_of_nonneg (fun z => (V.pos _).le) i).mpr ?_
  have : Function.support (fun z => h (√t * b + √(1 - t) * z)) = univ := eq_univ_of_forall fun z => (V.pos _).ne'
  rw [this]; simp

theorem hfsd (t b : ℝ) : fsd h t b = √t * hsd (fun x => h x * ℓ x) t b / hsd h t b := ((V.hder t b).log (V.hpos t b).ne').deriv
end Lcv
end Full
