import Full.Qd1
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
/-! **The multiplier** of the scalar problem is unique and differentiable in the threshold and the slope. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin.Cost
variable {ν : Measure (ℝ × ℝ)} {κ t : ℝ} {y : ℝ × ℝ}

/-- `a = E F²`. -/
def af (ν : Measure (ℝ × ℝ)) : ℝ := ∫ q, q.2 ^ 2 ∂ν
/-- Minus half the derivative of the Lagrange function in the multiplier. -/
def Hr (ν : Measure (ℝ × ℝ)) (x : (ℝ × ℝ) × ℝ) : ℝ := Iw ν (fun q => q.2) x + x.2 * af ν
/-- The strict mean condition, for the threshold `m = κ √(1 + t²)` and the slope `t`. -/
def Rgn (ν : Measure (ℝ × ℝ)) : Set (ℝ × ℝ) := {y | y.1 * (∫ q, q.2 ∂ν) < y.2 * ∫ q, q.2 * q.1 ∂ν}
/-- **The multiplier.** -/
def lam (ν : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := Classical.epsilon fun l => Hr ν (y, l) = 0

theorem Rgn_open (ν : Measure (ℝ × ℝ)) : IsOpen (Rgn ν) :=
  isOpen_lt (f := fun y : ℝ × ℝ => y.1 * (∫ q, q.2 ∂ν)) (g := fun y : ℝ × ℝ => y.2 * ∫ q, q.2 * q.1 ∂ν) (by fun_prop) (by fun_prop)

theorem smul_inv {c : ℝ} (hc : c ≠ 0) : (c • ContinuousLinearMap.id ℝ ℝ).IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc), by ext; simp⟩

namespace Sc
variable (h : Sc ν)
include h

theorem fub (W : ℝ × ℝ → ℝ) (Q : ℝ → ℝ) (x : (ℝ × ℝ) × ℝ) (hi : Integrable (fun ω : (ℝ × ℝ) × ℝ => W ω.1 * Q (Lq ω.1 x - ω.2)) (ν.prod g1)) :
    ∫ ω : (ℝ × ℝ) × ℝ, W ω.1 * Q (Lq ω.1 x - ω.2) ∂(ν.prod g1) = ∫ q, W q * ∫ y, Q (Lq q x - y) ∂g1 ∂ν := by
  have := h.prob
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul]

theorem mx2 (x : (ℝ × ℝ) × ℝ) : MemLp (fun ω : (ℝ × ℝ) × ℝ => max 0 (Lq ω.1 x - ω.2)) 2 (ν.prod g1) := by
  have := h.p2
  have a : MemLp (fun ω : (ℝ × ℝ) × ℝ => x.1.1 - x.1.2 * ω.1.1 - x.2 * Fo ω - ω.2) 2 (ν.prod g1) := (((memLp_const _).sub (h.zml.const_mul x.1.2)).sub (h.fml.const_mul x.2)).sub h.nml
  have e : (fun ω : (ℝ × ℝ) × ℝ => Lq ω.1 x - ω.2) = fun ω => x.1.1 - x.1.2 * ω.1.1 - x.2 * Fo ω - ω.2 := by funext ω; rw [Lq_ap]; unfold Fo; ring
  rw [← e] at a
  exact (MemLp.zero (ε := ℝ)).sup a

theorem af_eq : ∫ ω, Fo ω ^ 2 ∂(ν.prod g1) = af ν := by
  have := integral_map (μ := ν.prod g1) (φ := Prod.fst) measurable_fst.aemeasurable (f := fun q : ℝ × ℝ => q.2 ^ 2) (Continuous.aestronglyMeasurable (by fun_prop))
  rw [h.fst_mp.map_eq] at this
  exact this.symm

/-- The Lagrange function in terms of the smooth integrals. -/
theorem dual_eq (κ t l : ℝ) : dualValue (ν.prod g1) (hur κ t) Fo l = Jv ν ((κ * √(1 + t ^ 2), t), l) - l ^ 2 * af ν := by
  unfold dualValue
  have a := h.af_eq
  rw [a]
  congr 1
  have e (ω : (ℝ × ℝ) × ℝ) : max 0 (hur κ t ω - l * Fo ω) ^ 2 = 1 * (fun s => max 0 s ^ 2) (Lq ω.1 ((κ * √(1 + t ^ 2), t), l) - ω.2) := by
    simp only [Lq_ap, hur, Fo, one_mul]; congr 2; ring
  simp_rw [e]
  rw [h.fub (fun _ => 1) (fun s => max 0 s ^ 2) _ ?_]
  · simp only [one_mul]; rfl
  · simp only [one_mul]; exact ml_sq (h.mx2 _)

/-- The root equation in terms of the smooth integrals. -/
theorem root_eq (κ t l : ℝ) : ∫ ω, Fo ω * clipped (hur κ t) Fo l ω ∂(ν.prod g1) = Hr ν ((κ * √(1 + t ^ 2), t), l) := by
  have a := h.af_eq
  have e (ω : (ℝ × ℝ) × ℝ) : Fo ω * clipped (hur κ t) Fo l ω = (fun q : ℝ × ℝ => q.2) ω.1 * (fun s => max 0 s) (Lq ω.1 ((κ * √(1 + t ^ 2), t), l) - ω.2) + l * Fo ω ^ 2 := by
    have : clipped (hur κ t) Fo l ω = max 0 (hur κ t ω - l * Fo ω) + l * Fo ω := by unfold clipped; rw [← max_add_add_right, zero_add, sub_add_cancel, max_comm]
    have e2 : hur κ t ω - l * Fo ω = Lq ω.1 ((κ * √(1 + t ^ 2), t), l) - ω.2 := by simp only [Lq_ap, hur, Fo]; ring
    rw [this, e2]; simp only [Fo]; ring
  have i : Integrable (fun ω : (ℝ × ℝ) × ℝ => (fun q : ℝ × ℝ => q.2) ω.1 * (fun s => max 0 s) (Lq ω.1 ((κ * √(1 + t ^ 2), t), l) - ω.2)) (ν.prod g1) := ml_mul h.fml (h.mx2 _)
  simp_rw [e]
  rw [integral_add i ((ml_sq h.fml).const_mul l), integral_const_mul, a, h.fub (fun q => q.2) (fun s => max 0 s) _ i]
  rfl

/-- The derivative of the root equation. -/
theorem Hr_der (x : (ℝ × ℝ) × ℝ) : HasStrictFDerivAt (Hr ν) ((∫ q, (q.2 * pP (Lq q x)) • Lq q ∂ν) + af ν • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) x :=
  (h.Iw_der measurable_snd h.f2 x).add ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasStrictFDerivAt.mul_const (af ν))

theorem Hr_ap (x v : (ℝ × ℝ) × ℝ) : ((∫ q, (q.2 * pP (Lq q x)) • Lq q ∂ν) + af ν • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) v = (∫ q, q.2 * pP (Lq q x) * Lq q v ∂ν) + af ν * v.2 := by
  rw [add_apply, h.Iw_int measurable_snd h.f2]; rfl

theorem pP_m (x : (ℝ × ℝ) × ℝ) : AEStronglyMeasurable (fun q => pP (Lq q x)) ν := (pP_cont.comp (by simp only [Lq_ap]; fun_prop : Continuous fun q => Lq q x)).aestronglyMeasurable
theorem bdi {f : ℝ × ℝ → ℝ} (hf : Integrable f ν) (x : (ℝ × ℝ) × ℝ) : Integrable (fun q => f q * pP (Lq q x)) ν :=
  hf.mul_bdd (c := 1) (h.pP_m x) (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (pP_nn _)]; exact pP_le _)

/-- `E[F² P(b - N' < λ F)] > 0`. -/
theorem slope_pos (x : (ℝ × ℝ) × ℝ) : 0 < af ν - ∫ q, q.2 ^ 2 * pP (Lq q x) ∂ν := by
  have := h.prob
  have i := h.f2.integrable_sq
  have := int_lt (h.bdi i x) i (h.pos.mono fun q hq => mul_le_of_le_one_right (sq_nonneg _) (pP_le _)) ?_
  · unfold af; linarith
  · intro h0
    have : ∀ᵐ q ∂ν, False := by
      have a : ∀ᵐ q ∂ν, ¬ q.2 ^ 2 * pP (Lq q x) < q.2 ^ 2 := by rw [ae_iff]; simpa using h0
      filter_upwards [a, h.pos] with q a b
      exact a (mul_lt_of_lt_one_right (by positivity) (pP_lt _))
    exact this.exists.elim fun _ h => h

theorem Hr_l (x : (ℝ × ℝ) × ℝ) (v : ℝ) : ((∫ q, (q.2 * pP (Lq q x)) • Lq q ∂ν) + af ν • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (0, v) = (af ν - ∫ q, q.2 ^ 2 * pP (Lq q x) ∂ν) * v := by
  rw [h.Hr_ap]
  have e (q : ℝ × ℝ) : q.2 * pP (Lq q x) * Lq q ((0 : ℝ × ℝ), v) = -v * (q.2 ^ 2 * pP (Lq q x)) := by rw [Lq_ap q (0, v)]; simp only [Prod.fst_zero, Prod.snd_zero]; ring
  simp_rw [e]
  rw [integral_const_mul]; ring

theorem Hr_mono (y : ℝ × ℝ) : StrictMono fun l => Hr ν (y, l) := by
  have d (l : ℝ) : HasDerivAt (fun l => Hr ν (y, l)) ((af ν - ∫ q, q.2 ^ 2 * pP (Lq q (y, l)) ∂ν) * 1) l := by
    rw [← h.Hr_l]
    exact (h.Hr_der (y, l)).hasFDerivAt.comp_hasDerivAt l ((hasDerivAt_const l y).prodMk (hasDerivAt_id l))
  exact strictMono_of_hasDerivAt_pos d fun l => by rw [mul_one]; exact h.slope_pos _

theorem lam_ex (hy : y ∈ Rgn ν) : Hr ν (y, lam ν y) = 0 := by
  refine Classical.epsilon_spec (p := fun l => Hr ν (y, l) = 0) ?_
  have s := s_pos y.2
  have e : y.1 / √(1 + y.2 ^ 2) * √(1 + y.2 ^ 2) = y.1 := div_mul_cancel₀ _ s.ne'
  have hy : y.1 * (∫ q, q.2 ∂ν) < y.2 * ∫ q, q.2 * q.1 ∂ν := hy
  obtain ⟨l, hl⟩ := root_ex h.fml (h.hml (y.1 / √(1 + y.2 ^ 2)) y.2) h.fpos (by rw [h.fh, e]; linarith)
  rw [h.root_eq, e] at hl
  exact ⟨l, hl⟩
theorem lam_uniq (hy : y ∈ Rgn ν) {l : ℝ} (hl : Hr ν (y, l) = 0) : l = lam ν y := (h.Hr_mono y).injective (hl.trans (h.lam_ex hy).symm)

/-- **The multiplier is differentiable.** -/
theorem lam_der (hy : y ∈ Rgn ν) : ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasStrictFDerivAt (lam ν) L y ∧ ∀ v, (∫ q, q.2 * pP (Lq q (y, lam ν y)) * Lq q (v, L v) ∂ν) + af ν * L v = 0 := by
  set u : (ℝ × ℝ) × ℝ := (y, lam ν y)
  have d := h.Hr_der u
  set D := (∫ q, (q.2 * pP (Lq q u)) • Lq q ∂ν) + af ν • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have inv : (D ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have : D ∘L .inr ℝ (ℝ × ℝ) ℝ = (af ν - ∫ q, q.2 ^ 2 * pP (Lq q u) ∂ν) • ContinuousLinearMap.id ℝ ℝ := by
      ext; exact h.Hr_l u 1
    rw [this]
    exact smul_inv (h.slope_pos u).ne'
  have a1 := d.eventually_apply_implicitFunctionOfProdDomain inv
  have a2 := d.hasStrictFDerivAt_implicitFunctionOfProdDomain inv
  set ψ := d.implicitFunctionOfProdDomain inv
  have e : ψ =ᶠ[𝓝 y] lam ν := by
    filter_upwards [a1, (Rgn_open ν).mem_nhds hy] with x b c
    exact h.lam_uniq c (b.trans (h.lam_ex hy))
  have a3 := a2.congr_of_eventuallyEq e
  refine ⟨_, a3, fun v => ?_⟩
  rw [← h.Hr_ap u]
  have z : HasFDerivAt (fun x => Hr ν (x, lam ν x)) (0 : ℝ × ℝ →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq (by filter_upwards [(Rgn_open ν).mem_nhds hy] with x c using h.lam_ex c)
  have z2 := d.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk a3.hasFDerivAt)
  exact congrArg (fun M => M v) (z2.unique z)
end Sc
end Full
