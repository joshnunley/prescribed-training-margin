import Full.End1
import Full.Mo1
/-! **A minimizer cannot satisfy the mean condition with equality**: moving inward lowers the cost. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin.Cost
variable {ν : Measure (ℝ × ℝ)} {r v κ κ' c t t' : ℝ}

/-- A negative derivative gives smaller values to the right. -/
theorem neg_der {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h : f' < 0) : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < f 0 := by
  have := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx)
  filter_upwards [this.eventually (gt_mem_nhds h), self_mem_nhdsWithin] with x a b
  have b : 0 < x := b
  rw [slope_def_field, sub_zero, div_lt_iff₀ b, zero_mul] at a
  linarith

theorem s_der (t : ℝ) : HasDerivAt (fun h : ℝ => √(1 + (t + h) ^ 2)) (ell t) 0 := by
  have a : HasDerivAt (fun h : ℝ => 1 + (t + h) ^ 2) (2 * t) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_add t).pow 2).const_add 1
    simpa using this
  have b := a.sqrt (by positivity)
  convert b using 1
  simp only [ell, add_zero]
  have := (s_pos t).ne'
  field_simp

namespace Sc
variable (h : Sc ν)
include h

/-- The set on which the clipped displacement of the paper exceeds the hurdle. -/
theorem slack_pos (H : (ℝ × ℝ) × ℝ → ℝ) (hH : H = hur κ t) (K : ℝ) : 0 < ∫ ω in {ω | H ω < -K * Fo ω}, Fo ω ∂(ν.prod g1) := by
  have := h.p2
  have := h.prob
  have mA : MeasurableSet {ω : (ℝ × ℝ) × ℝ | H ω < -K * Fo ω} := by
    subst hH; unfold hur Fo; exact measurableSet_lt (by fun_prop) (by fun_prop)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae (h.fpos.mono fun _ hx => hx.le)) (h.fml.integrable (by norm_num)).integrableOn).mpr ?_
  have full : (ν.prod g1) (Function.support Fo ∩ {ω | H ω < -K * Fo ω}) = (ν.prod g1) {ω | H ω < -K * Fo ω} := by
    refine measure_congr (h.fpos.mono fun ω hω => ?_)
    have : ω ∈ Function.support Fo := hω.ne'
    exact propext ⟨fun hh => hh.2, fun hh => ⟨this, hh⟩⟩
  rw [full, pos_iff_ne_zero]
  intro h0
  rw [Measure.prod_apply mA, lintegral_eq_zero_iff (measurable_measure_prodMk_left mA)] at h0
  obtain ⟨q, hq⟩ := h0.exists
  have e : Prod.mk q ⁻¹' {ω : (ℝ × ℝ) × ℝ | H ω < -K * Fo ω} = Ioi (κ * √(1 + t ^ 2) - t * q.1 + K * q.2) := by
    ext y
    subst hH
    change κ * √(1 + t ^ 2) - t * q.1 - y < -K * q.2 ↔ κ * √(1 + t ^ 2) - t * q.1 + K * q.2 < y
    constructor <;> intro hh <;> linarith
  simp only [e, Pi.zero_apply] at hq
  exact (g1_Ioi _).ne' hq

/-- **Moving inward from the boundary of the mean condition lowers the cost.** -/
theorem inward (hv : 0 < v) (hb : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) = t * ∫ q, q.2 * q.1 ∂ν) (hD : Dk ν κ t ≤ ENNReal.ofReal v) : ∃ t', Dk ν κ t' < ENNReal.ofReal v := by
  have := h.p2
  have zf := h.zf
  have sp := s_pos t
  set μ := ν.prod g1
  set H := hur κ t with hH
  have mH : MemLp H 2 μ := h.hml κ t
  have F0 : ∫ ω, Fo ω * H ω ∂μ = 0 := by rw [h.fh, hb, sub_self]
  -- the cost at the boundary
  have c0 : ∫ ω, H ω ^ 2 ∂μ ≤ v := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    obtain ⟨D, d, hd⟩ := cost_lt.mp (hD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (show v < v + δ by linarith)))
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hd
    have := boundary h.fml mH h.fpos F0 d
    rwa [integral_congr_ae (this.mono fun ω hω => show D ω ^ 2 = H ω ^ 2 by rw [hω])] at hd
  -- constants
  set eF := ∫ q, q.2 ∂ν
  set eZ := ∫ q, q.2 * q.1 ∂ν
  set a : ℝ → ℝ := fun x => κ * √(1 + (t + x) ^ 2) - κ * √(1 + t ^ 2)
  set cc : ℝ → ℝ := fun x => κ * √(1 + (t + x) ^ 2) * eF - (t + x) * eZ
  have da : HasDerivAt a (κ * ell t) 0 := ((s_der t).const_mul κ).sub_const _
  have dc : HasDerivAt cc (κ * ell t * eF - eZ) 0 := by
    have a1 := ((s_der t).const_mul κ).mul_const eF
    have a2 := ((hasDerivAt_id (0:ℝ)).const_add t).mul_const eZ
    exact (a1.sub a2).congr_deriv (by simp)
  have nc : κ * ell t * eF - eZ < 0 := by
    have e : (κ * ell t * eF - eZ) * (1 + t ^ 2) = -eZ := by
      have b2 := s_sq t
      have : κ * ell t * eF * (1 + t ^ 2) = t * (κ * √(1 + t ^ 2) * eF) := by
        have e : κ * ell t * eF * √(1 + t ^ 2) ^ 2 = t * (κ * √(1 + t ^ 2) * eF) := by
          unfold ell
          generalize √(1 + t ^ 2) = s at sp
          field_simp
        rwa [b2] at e
      rw [sub_mul, this, hb]; ring
    have : 0 < 1 + t ^ 2 := by positivity
    nlinarith
  set q1 := 2 * (κ * ell t) * (∫ ω, H ω ∂μ) - 2 * ∫ ω, H ω * ω.1.1 ∂μ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, q1 + 2 * K * (κ * ell t * eF - eZ) < 0 := by
    refine ⟨(q1 + 1) / (2 * -(κ * ell t * eF - eZ)), ?_⟩
    have : κ * ell t * eF - eZ ≠ 0 := nc.ne
    field_simp
    linarith
  set A := {ω : (ℝ × ℝ) × ℝ | H ω < -K * Fo ω} with hA
  have mA : MeasurableSet A := by rw [hA, hH]; unfold hur Fo; exact measurableSet_lt (by fun_prop) (by fun_prop)
  set m := ∫ ω in A, Fo ω ∂μ
  have m0 : 0 < m := h.slack_pos H hH K
  set P := μ.real A
  set zA := ∫ ω in A, ω.1.1 ∂μ
  set hAi := ∫ ω in A, H ω ∂μ
  have iH : Integrable H μ := mH.integrable (by norm_num)
  have iF : Integrable Fo μ := h.fml.integrable (by norm_num)
  have iZ : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) μ := h.zml.integrable (by norm_num)
  have hAle : hAi ≤ -K * m := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on iH.integrableOn (iF.const_mul _).integrableOn mA fun ω hω => le_of_lt hω
  -- the displaced hurdle
  have e1 (x : ℝ) (ω : (ℝ × ℝ) × ℝ) : hur κ (t + x) ω = H ω + a x - x * ω.1.1 := by rw [hH]; simp only [hur, a]; ring
  set q : ℝ → ℝ := fun x => (∫ ω, H ω ^ 2 ∂μ) + a x ^ 2 + x ^ 2 * (∫ ω, ω.1.1 ^ 2 ∂μ) + 2 * a x * (∫ ω, H ω ∂μ) - 2 * x * (∫ ω, H ω * ω.1.1 ∂μ) - 2 * a x * x * ∫ ω, ω.1.1 ∂μ
  have eq (x : ℝ) : ∫ ω, hur κ (t + x) ω ^ 2 ∂μ = q x := by
    have i1 := ml_sq mH
    have i2 : Integrable (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) μ := ml_sq h.zml
    have i3 : Integrable (fun ω : (ℝ × ℝ) × ℝ => H ω * ω.1.1) μ := ml_mul mH h.zml
    have e (ω : (ℝ × ℝ) × ℝ) : hur κ (t + x) ω ^ 2 = H ω ^ 2 + a x ^ 2 + x ^ 2 * ω.1.1 ^ 2 + 2 * a x * H ω - 2 * x * (H ω * ω.1.1) - 2 * a x * x * ω.1.1 := by rw [e1]; ring
    simp_rw [e]
    have j1 : Integrable (fun ω => H ω ^ 2 + a x ^ 2) μ := i1.add (integrable_const _)
    have j2 : Integrable (fun ω => H ω ^ 2 + a x ^ 2 + x ^ 2 * ω.1.1 ^ 2) μ := j1.add (i2.const_mul _)
    have j3 : Integrable (fun ω => H ω ^ 2 + a x ^ 2 + x ^ 2 * ω.1.1 ^ 2 + 2 * a x * H ω) μ := j2.add (iH.const_mul _)
    have j4 : Integrable (fun ω => H ω ^ 2 + a x ^ 2 + x ^ 2 * ω.1.1 ^ 2 + 2 * a x * H ω - 2 * x * (H ω * ω.1.1)) μ := j3.sub (i3.const_mul _)
    rw [integral_sub j4 (iZ.const_mul _), integral_sub j3 (i3.const_mul _), integral_add j2 (iH.const_mul _), integral_add j1 (i2.const_mul _), integral_add i1 (integrable_const _)]
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  -- the bound
  set B : ℝ → ℝ := fun x => q x + 2 * (-(cc x) / m) * (-K * m + a x * P - x * zA) + (-(cc x) / m) ^ 2 * P
  have a0 : a 0 = 0 := by simp [a]
  have cc0 : cc 0 = 0 := by simp only [cc, add_zero]; rw [hb, sub_self]
  have B0 : B 0 = ∫ ω, H ω ^ 2 ∂μ := by simp [B, q, a0, cc0]
  have dq : HasDerivAt q q1 0 := by
    have x1 := hasDerivAt_id (0:ℝ)
    have t1 := da.pow 2
    have t2 := (x1.pow 2).mul_const (∫ ω, ω.1.1 ^ 2 ∂μ)
    have t3 := (da.const_mul 2).mul_const (∫ ω, H ω ∂μ)
    have t4 := (x1.const_mul 2).mul_const (∫ ω, H ω * ω.1.1 ∂μ)
    have t5 := ((da.const_mul 2).mul x1).mul_const (∫ ω, ω.1.1 ∂μ)
    have := ((((t1.const_add (∫ ω, H ω ^ 2 ∂μ)).add t2).add t3).sub t4).sub t5
    exact this.congr_deriv (by simp only [a0, q1, id]; ring)
  have dB : HasDerivAt B (q1 + 2 * K * (κ * ell t * eF - eZ)) 0 := by
    have x1 := hasDerivAt_id (0:ℝ)
    have d1 := (dc.neg.div_const m)
    have t1 := (d1.const_mul 2).mul (((da.mul_const P).const_add (-K * m)).sub (x1.mul_const zA))
    have t2 := (d1.pow 2).mul_const P
    have := (dq.add t1).add t2
    exact this.congr_deriv (by
      simp only [Pi.sub_apply, Pi.neg_apply, a0, cc0, id]
      field_simp
      ring)
  obtain ⟨x, hx1, hx2, hx3⟩ := ((neg_der dB hK).and ((neg_der dc nc).and self_mem_nhdsWithin)).exists
  rw [B0] at hx1
  rw [cc0] at hx2
  set δ := -(cc x) / m
  have δ0 : 0 < δ := div_pos (by linarith) m0
  refine ⟨t + x, ?_⟩
  -- the displacement
  have mI : MemLp (A.indicator fun _ => δ) 2 μ := memLp_indicator_const 2 mA δ (Or.inr (measure_ne_top _ _))
  have mHx := h.hml κ (t + x)
  have al : Allowed μ Fo (hur κ (t + x)) fun ω => hur κ (t + x) ω + A.indicator (fun _ => δ) ω := by
    refine ⟨mHx.add mI, Eventually.of_forall fun ω => ?_, ?_⟩
    · exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => δ0.le) _)
    · have e (ω : (ℝ × ℝ) × ℝ) : Fo ω * (hur κ (t + x) ω + A.indicator (fun _ => δ) ω) = Fo ω * hur κ (t + x) ω + δ * A.indicator Fo ω := by
        by_cases hω : ω ∈ A
        · simp only [indicator_of_mem hω]; ring
        · simp only [indicator_of_notMem hω]; ring
      simp_rw [e]
      rw [integral_add (ml_mul h.fml mHx) ((iF.indicator mA).const_mul δ), integral_const_mul, integral_indicator mA, h.fh]
      change cc x + -(cc x) / m * m = 0
      rw [div_mul_cancel₀ _ m0.ne']; ring
  refine (cost_le_of al).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hv).mpr (lt_of_le_of_lt ?_ (hx1.trans_le c0)))
  have e (ω : (ℝ × ℝ) × ℝ) : (hur κ (t + x) ω + A.indicator (fun _ => δ) ω) ^ 2 = hur κ (t + x) ω ^ 2 + (A.indicator (fun ω => 2 * δ * (H ω + a x - x * ω.1.1) + δ ^ 2) ω) := by
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]; rw [← e1]; ring
    · simp only [indicator_of_notMem hω]; ring
  have i1 : Integrable (fun ω => H ω + a x - x * ω.1.1) μ := (iH.add (integrable_const _)).sub (iZ.const_mul _)
  have i2 : Integrable (fun ω => 2 * δ * (H ω + a x - x * ω.1.1) + δ ^ 2) μ := (i1.const_mul _).add (integrable_const _)
  have i3 : IntegrableOn (fun ω => H ω + a x) A μ := (iH.add (integrable_const _)).integrableOn
  simp_rw [e]
  rw [integral_add (ml_sq mHx) (i2.indicator mA), eq, integral_indicator mA, integral_add (i1.const_mul _).integrableOn (integrable_const _).integrableOn, integral_const_mul,
    integral_sub i3 (iZ.const_mul _).integrableOn, integral_add iH.integrableOn (integrable_const _).integrableOn, integral_const_mul]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  change q x + (2 * δ * (hAi + P * a x - x * zA) + P * δ ^ 2) ≤ q x + 2 * δ * (-K * m + a x * P - x * zA) + δ ^ 2 * P
  have := mul_le_mul_of_nonneg_left hAle (show 0 ≤ 2 * δ by linarith)
  linarith
end Sc
end Full
