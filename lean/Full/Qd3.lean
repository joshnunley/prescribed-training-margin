import Full.Qd2
import Full.End2
import Mathlib.Analysis.Calculus.LHopital
/-! **The cost is twice differentiable** on the region of the strict mean condition, with the Lagrange formula (18) and positive curvature. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin.Cost
variable {ν : Measure (ℝ × ℝ)} {κ t : ℝ} {y : ℝ × ℝ}

/-- `E L` for `L = (b - N' - λF)₊` at the multiplier. -/
def Ml (ν : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := Iw ν (fun _ => 1) (y, lam ν y)
/-- `E[ζ L]`. -/
def Mzl (ν : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := Iw ν (fun q => q.1) (y, lam ν y)
/-- The cost as a function of threshold and slope. -/
def Ev (ν : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := Jv ν (y, lam ν y) - lam ν y ^ 2 * af ν

theorem ell_der (t : ℝ) : HasDerivAt ell ((√(1 + t ^ 2))⁻¹ ^ 3) t := by
  have s := s_pos t
  have a : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (t / √(1 + t ^ 2)) t := by
    have := (((hasDerivAt_id t).pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply, id]; positivity)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, id]
    field_simp
    simp
  refine ((hasDerivAt_id t).div a s.ne').congr_deriv ?_
  have e := s_sq t
  simp only [id]
  generalize √(1 + t ^ 2) = w at s e
  field_simp
  linear_combination e

theorem s_der' (t : ℝ) : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (ell t) t := by
  have a : HasDerivAt (fun h : ℝ => √(1 + (t + h) ^ 2)) (ell t) (t - t) := by rw [sub_self]; exact s_der t
  have := a.comp_sub_const t t
  simpa using this

theorem crv (κ t : ℝ) : HasDerivAt (fun t : ℝ => (κ * √(1 + t ^ 2), t)) (κ * ell t, (1:ℝ)) t := ((s_der' t).const_mul κ).prodMk (hasDerivAt_id t)

namespace Sc
variable (h : Sc ν)
include h

theorem Ml_pos (y : ℝ × ℝ) : 0 < Ml ν y := by
  have := h.prob
  unfold Ml Iw
  simp only [one_mul]
  have i : Integrable (fun q => pK (Lq q (y, lam ν y))) ν := (h.pK_ml _).integrable (by norm_num)
  refine (integral_pos_iff_support_of_nonneg (fun _ => pK_nn _) i).mpr ?_
  have : Function.support (fun q => pK (Lq q (y, lam ν y))) = univ := eq_univ_of_forall fun q => (pK_pos _).ne'
  rw [this, measure_univ]; exact one_pos

/-- The cost equals the Lagrange function at the multiplier. -/
theorem Dk_ev (hy : (κ * √(1 + t ^ 2), t) ∈ Rgn ν) : Dk ν κ t = ENNReal.ofReal (Ev ν (κ * √(1 + t ^ 2), t)) ∧ 0 ≤ Ev ν (κ * √(1 + t ^ 2), t) := by
  set l := lam ν (κ * √(1 + t ^ 2), t)
  have hr : ∫ ω, Fo ω * clipped (hur κ t) Fo l ω ∂(ν.prod g1) = 0 := (h.root_eq κ t l).trans (h.lam_ex hy)
  have a := attained h.fml (h.hml κ t) hr
  have e : Ev ν (κ * √(1 + t ^ 2), t) = dualValue (ν.prod g1) (hur κ t) Fo l := (h.dual_eq κ t l).symm
  rw [e]
  refine ⟨le_antisymm ?_ (cost_ge h.fml (h.hml κ t) l), ?_⟩
  · rw [a.1]; exact cost_le_of (root h.fml (h.hml κ t) hr)
  · rw [a.1]; exact integral_nonneg fun _ => sq_nonneg _

/-- **Equation (18).** Under the strict mean condition, `D_κ(t)` is the maximum over `λ` of `E (b - N' - λF)₊² - λ² E F²`, attained at a unique `λ`. -/
theorem lagrange (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) :
    IsGreatest (range fun l : ℝ => (∫ ω, max 0 (hur κ t ω - l * Fo ω) ^ 2 ∂(ν.prod g1)) - l ^ 2 * ∫ q, q.2 ^ 2 ∂ν) (Dk ν κ t).toReal := by
  have hy : (κ * √(1 + t ^ 2), t) ∈ Rgn ν := hs
  obtain ⟨a, b⟩ := h.Dk_ev hy
  rw [a, ENNReal.toReal_ofReal b]
  have e (l : ℝ) : (∫ ω, max 0 (hur κ t ω - l * Fo ω) ^ 2 ∂(ν.prod g1)) - l ^ 2 * ∫ q, q.2 ^ 2 ∂ν = Jv ν ((κ * √(1 + t ^ 2), t), l) - l ^ 2 * af ν := by
    rw [← h.dual_eq, dualValue, h.af_eq]; rfl
  refine ⟨⟨lam ν (κ * √(1 + t ^ 2), t), e _⟩, ?_⟩
  rintro _ ⟨l, rfl⟩
  have := (cost_ge h.fml (h.hml κ t) l).trans_eq a
  simp only
  rw [e, ← h.dual_eq]
  exact (ENNReal.ofReal_le_ofReal_iff b).mp this

/-- The first derivative of the cost. -/
theorem Ev_der (hy : y ∈ Rgn ν) : HasFDerivAt (Ev ν) ((2 * Ml ν y) • ContinuousLinearMap.fst ℝ ℝ ℝ - (2 * Mzl ν y) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  obtain ⟨L, a, -⟩ := h.lam_der hy
  have a := a.hasFDerivAt
  have b := (h.Jv_der (y, lam ν y)).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk a)
  have c := b.sub ((a.pow 2).mul_const (af ν))
  refine c.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e := h.Jv_int (y, lam ν y) (v, L v)
  have z := h.lam_ex hy
  unfold Hr at z
  have l : (∫ q, (1 * (2 * pK (Lq q (y, lam ν y)))) • Lq q ∂ν) (v, L v) - af ν * (2 * lam ν y * L v) = 2 * Ml ν y * v.1 - 2 * Mzl ν y * v.2 := by
    rw [e]; unfold Ml Mzl; linear_combination -2 * L v * z
  refine Eq.trans ?_ l
  simp [mul_assoc]

/-- The derivative in the margin. -/
theorem Dk_kap (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) : HasDerivAt (fun κ => (Dk ν κ t).toReal) (2 * √(1 + t ^ 2) * Ml ν (κ * √(1 + t ^ 2), t)) κ := by
  have hy : (κ * √(1 + t ^ 2), t) ∈ Rgn ν := hs
  have c : HasDerivAt (fun κ : ℝ => (κ * √(1 + t ^ 2), t)) (1 * √(1 + t ^ 2), (0:ℝ)) κ := ((hasDerivAt_id κ).mul_const _).prodMk (hasDerivAt_const κ t)
  have d := (h.Ev_der hy).comp_hasDerivAt κ c
  have e : (fun κ => (Dk ν κ t).toReal) =ᶠ[𝓝 κ] Ev ν ∘ fun κ : ℝ => (κ * √(1 + t ^ 2), t) := by
    filter_upwards [c.continuousAt.eventually ((Rgn_open ν).mem_nhds hy)] with κ' hκ'
    obtain ⟨a, b⟩ := h.Dk_ev hκ'
    rw [a, ENNReal.toReal_ofReal b]; rfl
  refine (d.congr_of_eventuallyEq e).congr_deriv ?_
  simp
  ring

/-- The derivative in `t`. -/
def Dt (ν : Measure (ℝ × ℝ)) (κ t : ℝ) : ℝ := 2 * (κ * ell t * Ml ν (κ * √(1 + t ^ 2), t) - Mzl ν (κ * √(1 + t ^ 2), t))

theorem Dk_t (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) : HasDerivAt (fun t => (Dk ν κ t).toReal) (Dt ν κ t) t := by
  have hy : (κ * √(1 + t ^ 2), t) ∈ Rgn ν := hs
  have c := crv κ t
  have d := (h.Ev_der hy).comp_hasDerivAt (f := fun t : ℝ => (κ * √(1 + t ^ 2), t)) t c
  have e : (fun t => (Dk ν κ t).toReal) =ᶠ[𝓝 t] Ev ν ∘ fun t : ℝ => (κ * √(1 + t ^ 2), t) := by
    filter_upwards [c.continuousAt.eventually ((Rgn_open ν).mem_nhds hy)] with t' ht'
    obtain ⟨a, b⟩ := h.Dk_ev ht'
    rw [a, ENNReal.toReal_ofReal b]; rfl
  refine (d.congr_of_eventuallyEq e).congr_deriv ?_
  unfold Dt
  simp
  ring

/-- **The second derivative in `t`** exists and is at least `2 E[1_{L>0} (∂_t b)²] + 2κ(1+t²)^{-3/2} E L`. -/
theorem Dk_tt (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) : ∃ B, HasDerivAt (Dt ν κ) B t ∧
    2 * (∫ q, (κ * ell t - q.1) ^ 2 * pP (Lq q ((κ * √(1 + t ^ 2), t), lam ν (κ * √(1 + t ^ 2), t))) ∂ν) + 2 * κ * (√(1 + t ^ 2))⁻¹ ^ 3 * Ml ν (κ * √(1 + t ^ 2), t) ≤ B := by
  have := h.prob
  set y : ℝ × ℝ := (κ * √(1 + t ^ 2), t)
  have hy : y ∈ Rgn ν := hs
  obtain ⟨L, a, b⟩ := h.lam_der hy
  have c := crv κ t
  set m := L (κ * ell t, 1)
  have x : HasDerivAt (fun t : ℝ => (((κ * √(1 + t ^ 2), t) : ℝ × ℝ), lam ν (κ * √(1 + t ^ 2), t))) (((κ * ell t, 1) : ℝ × ℝ), m) t := c.prodMk (a.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (κ * √(1 + t ^ 2), t)) t c)
  have d1 := (h.Iw_der (w := fun _ => 1) measurable_const (memLp_const _) (y, lam ν y)).hasFDerivAt.comp_hasDerivAt t x
  have d2 := (h.Iw_der (w := fun q => q.1) measurable_fst h.z2 (y, lam ν y)).hasFDerivAt.comp_hasDerivAt t x
  rw [h.Iw_int measurable_const (memLp_const _)] at d1
  rw [h.Iw_int measurable_fst h.z2] at d2
  have d := ((((ell_der t).const_mul κ).mul d1).sub d2).const_mul 2
  refine ⟨_, d, ?_⟩
  have b := b (κ * ell t, 1)
  set P : ℝ × ℝ → ℝ := fun q => pP (Lq q (y, lam ν y))
  have lin (q : ℝ × ℝ) : Lq q (((κ * ell t, 1) : ℝ × ℝ), m) = (κ * ell t - q.1) - q.2 * m := by rw [Lq_ap]; ring
  have mb : MemLp (fun q : ℝ × ℝ => κ * ell t - q.1) 2 ν := (memLp_const _).sub h.z2
  have i1 : Integrable (fun q : ℝ × ℝ => (κ * ell t - q.1) ^ 2 * P q) ν := h.bdi mb.integrable_sq _
  have i2 : Integrable (fun q : ℝ × ℝ => q.2 * (κ * ell t - q.1) * P q) ν := h.bdi (h.f2.integrable_mul mb) _
  have i3 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2 * P q) ν := h.bdi h.f2.integrable_sq _
  have i4 : Integrable (fun q : ℝ × ℝ => (κ * ell t - q.1) * P q) ν := h.bdi (mb.integrable (by norm_num)) _
  have i5 : Integrable (fun q : ℝ × ℝ => q.2 * P q) ν := h.bdi (h.f2.integrable (by norm_num)) _
  have i6 : Integrable (fun q : ℝ × ℝ => q.1 * (κ * ell t - q.1) * P q) ν := h.bdi (h.z2.integrable_mul mb) _
  have i7 : Integrable (fun q : ℝ × ℝ => q.1 * q.2 * P q) ν := h.bdi (h.z2.integrable_mul h.f2) _
  have e1 : ∫ q, 1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) ∂ν = (∫ q, (κ * ell t - q.1) * P q ∂ν) - m * ∫ q, q.2 * P q ∂ν := by
    have (q : ℝ × ℝ) : 1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) = (κ * ell t - q.1) * P q - m * (q.2 * P q) := by rw [lin]; ring
    simp_rw [this]
    rw [integral_sub i4 (i5.const_mul m), integral_const_mul]
  have e2 : ∫ q, q.1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) ∂ν = (∫ q, q.1 * (κ * ell t - q.1) * P q ∂ν) - m * ∫ q, q.1 * q.2 * P q ∂ν := by
    have (q : ℝ × ℝ) : q.1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) = q.1 * (κ * ell t - q.1) * P q - m * (q.1 * q.2 * P q) := by rw [lin]; ring
    simp_rw [this]
    rw [integral_sub i6 (i7.const_mul m), integral_const_mul]
  have e3 : ∫ q, q.2 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) ∂ν = (∫ q, q.2 * (κ * ell t - q.1) * P q ∂ν) - m * ∫ q, q.2 ^ 2 * P q ∂ν := by
    have (q : ℝ × ℝ) : q.2 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) = q.2 * (κ * ell t - q.1) * P q - m * (q.2 ^ 2 * P q) := by rw [lin]; ring
    simp_rw [this]
    rw [integral_sub i2 (i3.const_mul m), integral_const_mul]
  have e4 : ∫ q, (κ * ell t - q.1) ^ 2 * P q ∂ν = κ * ell t * (∫ q, (κ * ell t - q.1) * P q ∂ν) - ∫ q, q.1 * (κ * ell t - q.1) * P q ∂ν := by
    rw [← integral_const_mul, ← integral_sub (i4.const_mul _) i6]
    congr 1; funext q; ring
  have e5 : ∫ q, q.2 * (κ * ell t - q.1) * P q ∂ν = κ * ell t * (∫ q, q.2 * P q ∂ν) - ∫ q, q.1 * q.2 * P q ∂ν := by
    rw [← integral_const_mul, ← integral_sub (i5.const_mul _) i7]
    congr 1; funext q; ring
  rw [e3] at b
  have sp := h.slope_pos (y, lam ν y)
  change 2 * (∫ q, (κ * ell t - q.1) ^ 2 * P q ∂ν) + 2 * κ * (√(1 + t ^ 2))⁻¹ ^ 3 * Ml ν y ≤ 2 * (κ * (√(1 + t ^ 2))⁻¹ ^ 3 * Ml ν y + κ * ell t * (∫ q, 1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) ∂ν) - ∫ q, q.1 * P q * Lq q (((κ * ell t, 1) : ℝ × ℝ), m) ∂ν)
  rw [e1, e2, e4]
  have q := mul_nonneg (sq_nonneg m) sp.le
  change 0 ≤ m ^ 2 * (af ν - ∫ q, q.2 ^ 2 * P q ∂ν) at q
  rw [e5] at b
  have b2 := congrArg (fun z => m * z) b
  simp only [mul_zero] at b2
  change m * (_ + af ν * m) = 0 at b2
  linarith
end Sc
end Full
