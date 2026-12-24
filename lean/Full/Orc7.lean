import Full.Orc4
import Full.Orc5
import Full.Orc6
import Full.Qd2
/-! **The oracle gap**: the scalar comparison of the two problems. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r κ t T : ℝ}

/-- Sum of two independent Gaussian variables. -/
theorem g1_add (a b : ℝ) : (g1.prod g1).map (fun q => a * q.1 + b * q.2) = g1.map fun x => √(a ^ 2 + b ^ 2) * x := by
  have e (c : ℝ) : g1.map (fun x => c * x) = gaussianReal 0 ⟨c ^ 2, sq_nonneg c⟩ := by
    have := gaussianReal_map_const_mul (μ := 0) (v := 1) c
    rw [mul_zero, mul_one] at this; exact this
  have h := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := ⟨a ^ 2, sq_nonneg a⟩) (v₂ := ⟨b ^ 2, sq_nonneg b⟩)
  rw [← e, ← e, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), add_zero] at h
  rw [e]
  refine h.trans ?_
  congr 1
  exact NNReal.eq (Real.sq_sqrt (by positivity)).symm

theorem s_tan (t T : ℝ) : √(1 + T ^ 2) + ell T * (t - T) ≤ √(1 + t ^ 2) := by
  have p1 := s_pos T; have p2 := s_pos t
  have q1 := s_sq T; have q2 := s_sq t
  have e : √(1 + T ^ 2) + ell T * (t - T) = (1 + T * t) / √(1 + T ^ 2) := by
    unfold ell; field_simp; linarith
  rw [e, div_le_iff₀ p1]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, q1, q2]; nlinarith [sq_nonneg (t - T)]

namespace Cls
variable (C : Cls f)
include C

/-- The scalars of the two problems. -/
theorem two_mp (b : ℝ) : ((scl dU (U1 f)).prod g1).map (fun ω => (ω.1.1.2, b * ω.1.2 + 1 * ω.2)) = ((mlw f).prod g1).map fun q => (q.1, √(b ^ 2 + 1 ^ 2) * q.2) := by
  have := mark_prob C.marg.chan
  have := C.mlw_prob
  have a1 := measurePreserving_prodAssoc (markLaw dU (U1 f)) g1 g1
  have a2 : MeasurePreserving (Prod.snd : Unit × ℝ → ℝ) (markLaw dU (U1 f)) (mlw f) := ⟨measurable_snd, C.mark_mlw⟩
  have a3 : MeasurePreserving (fun q : ℝ × ℝ => b * q.1 + 1 * q.2) (g1.prod g1) (g1.map fun x => √(b ^ 2 + 1 ^ 2) * x) := ⟨by fun_prop, g1_add b 1⟩
  have : IsProbabilityMeasure (g1.map fun x => √(b ^ 2 + 1 ^ 2) * x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have a4 := ((a2.prod a3).comp a1).map_eq
  have a5 : MeasurePreserving (fun x : ℝ => √(b ^ 2 + 1 ^ 2) * x) g1 (g1.map fun x => √(b ^ 2 + 1 ^ 2) * x) := ⟨by fun_prop, rfl⟩
  exact a4.trans ((MeasurePreserving.id (mlw f)).prod a5).map_eq.symm

/-- **The function `J_κ` at the alignment `√p l(t)`** in terms of the observation `B`. -/
theorem orj_B (h0 : 0 ≤ p) (h1 : p ≤ 1) (r κ t : ℝ) : (1 + t ^ 2) * orj (mlw f) r κ (√p * ell t) = (∫ ω, pV (κ * √(1 + t ^ 2) - t * Bs p ω) ∂(scl dU (U1 f))) - r * (1 + t ^ 2 * (1 - p)) := by
  have ps := scl_prob C.marg.chan
  have sp := s_pos t
  have ss := s_sq t
  have e1 : (√p * ell t) ^ 2 * (1 + t ^ 2) = p * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0, ell, div_pow, ss]; field_simp
  have e2 : (1 + t ^ 2) * (1 - (√p * ell t) ^ 2) = 1 + t ^ 2 * (1 - p) := by linear_combination (-1) * e1
  have e3 : √(1 + t ^ 2) * √(1 - (√p * ell t) ^ 2) = √((t * √(1 - p)) ^ 2 + 1 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), e2, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h1)]; congr 1; ring
  have e4 (q : ℝ × ℝ) : (1 + t ^ 2) * max 0 (odf κ (√p * ell t) q) ^ 2 = max 0 (κ * √(1 + t ^ 2) - t * √p * q.1 - √((t * √(1 - p)) ^ 2 + 1 ^ 2) * q.2) ^ 2 := by
    have a : κ * √(1 + t ^ 2) - t * √p * q.1 - √((t * √(1 - p)) ^ 2 + 1 ^ 2) * q.2 = √(1 + t ^ 2) * odf κ (√p * ell t) q := by
      rw [← e3]; unfold odf ell; field_simp
    have b : max 0 (√(1 + t ^ 2) * odf κ (√p * ell t) q) = √(1 + t ^ 2) * max 0 (odf κ (√p * ell t) q) := by rw [mul_max_of_nonneg _ _ sp.le, mul_zero]
    rw [a, b, mul_pow, ss]
  have m : Measurable fun q : ℝ × ℝ => max 0 (κ * √(1 + t ^ 2) - t * √p * q.1 - q.2) ^ 2 := by fun_prop
  have e5 : ∫ q, max 0 (κ * √(1 + t ^ 2) - t * √p * q.1 - √((t * √(1 - p)) ^ 2 + 1 ^ 2) * q.2) ^ 2 ∂((mlw f).prod g1) =
      ∫ ω, max 0 (κ * √(1 + t ^ 2) - t * √p * ω.1.1.2 - (t * √(1 - p) * ω.1.2 + 1 * ω.2)) ^ 2 ∂((scl dU (U1 f)).prod g1) := by
    have a := integral_map (μ := (mlw f).prod g1) (φ := fun q : ℝ × ℝ => (q.1, √((t * √(1 - p)) ^ 2 + 1 ^ 2) * q.2)) (by fun_prop) m.aestronglyMeasurable
    have b := integral_map (μ := (scl dU (U1 f)).prod g1) (φ := fun ω => (ω.1.1.2, t * √(1 - p) * ω.1.2 + 1 * ω.2)) (by fun_prop) m.aestronglyMeasurable
    rw [C.two_mp] at b
    exact a.symm.trans b
  have e6 (ω : ((Unit × ℝ) × ℝ) × ℝ) : κ * √(1 + t ^ 2) - t * √p * ω.1.1.2 - (t * √(1 - p) * ω.1.2 + 1 * ω.2) = κ * √(1 + t ^ 2) - t * Bs p ω.1 - ω.2 := by unfold Bs; ring
  have bm : MemLp (Bs p) 2 (scl dU (U1 f)) := C.B_ml
  have m0 : MemLp (fun _ : ((Unit × ℝ) × ℝ) × ℝ => κ * √(1 + t ^ 2)) 2 ((scl dU (U1 f)).prod g1) := memLp_const _
  have m1 : MemLp (fun ω : ((Unit × ℝ) × ℝ) × ℝ => t * Bs p ω.1) 2 ((scl dU (U1 f)).prod g1) := (bm.comp_fst g1).const_mul t
  have m2 : MemLp (fun ω : ((Unit × ℝ) × ℝ) × ℝ => ω.2) 2 ((scl dU (U1 f)).prod g1) := g1_ml2.comp_snd (scl dU (U1 f))
  have m3 : MemLp (fun ω : ((Unit × ℝ) × ℝ) × ℝ => max 0 (κ * √(1 + t ^ 2) - t * Bs p ω.1 - ω.2)) 2 ((scl dU (U1 f)).prod g1) := (MemLp.zero (ε := ℝ)).sup ((m0.sub m1).sub m2)
  have e7 : ∫ ω, max 0 (κ * √(1 + t ^ 2) - t * Bs p ω.1 - ω.2) ^ 2 ∂((scl dU (U1 f)).prod g1) = ∫ ω, pV (κ * √(1 + t ^ 2) - t * Bs p ω) ∂(scl dU (U1 f)) := integral_prod _ (ml_sq m3)
  have e8 : (1 + t ^ 2) * (r * (1 - (√p * ell t) ^ 2)) = r * (1 + t ^ 2 * (1 - p)) := by linear_combination r * e2
  rw [orj, mul_sub, e8, ← integral_const_mul]
  congr 1
  simp only [e4]
  rw [e5]
  simp only [e6]
  exact e7

/-- Integrals over the law of `(ζ, F)`. -/
theorem nu_int {φ : ℝ × ℝ → ℝ} (mφ : Measurable φ) : ∫ q, φ q ∂(zfl dU (U1 f) p) = ∫ ω, φ (zet dU (U1 f) p ω, Fs f p ω) ∂(scl dU (U1 f)) := by
  have mp := C.zf_mp (p := p)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mφ.aestronglyMeasurable]; rfl

omit C in
theorem lq_B (hp : 0 < p) (h1 : p < 1) (a t : ℝ) (ω : (Unit × ℝ) × ℝ) : Lq (zet dU (U1 f) p ω, Fs f p ω) ((a, t), -(t * ((1 - p) / p))) = a - t * Bs p ω := by
  have : 1 - p ≠ 0 := by linarith
  rw [Lq_ap]; unfold Fs; field_simp; ring

theorem J_B (hp : 0 < p) (h1 : p < 1) (a t : ℝ) : Jv (zfl dU (U1 f) p) ((a, t), -(t * ((1 - p) / p))) = ∫ ω, pV (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
  rw [Jv, C.nu_int (φ := fun q => pV (Lq q ((a, t), -(t * ((1 - p) / p))))) (pV_cont.measurable.comp (by simp only [Lq_ap]; fun_prop))]
  simp only [lq_B hp h1]

theorem I_B (hp : 0 < p) (h1 : p < 1) {w : ℝ × ℝ → ℝ} (mw : Measurable w) (a t : ℝ) : Iw (zfl dU (U1 f) p) w ((a, t), -(t * ((1 - p) / p))) = ∫ ω, w (zet dU (U1 f) p ω, Fs f p ω) * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
  rw [Iw, C.nu_int (φ := fun q => w q * pK (Lq q ((a, t), -(t * ((1 - p) / p))))) (mw.mul (pK_cont.measurable.comp (by simp only [Lq_ap]; fun_prop)))]
  simp only [lq_B hp h1]

/-- **The best alignment of a rule is feasible for the oracle.** -/
theorem gap_le (H : Mx dU (U1 f) r p) (hT : Dk (zfl dU (U1 f) p) κ T ≤ ENNReal.ofReal r) : orj (mlw f) r κ (√p * ell T) ≤ 0 := by
  have hp := H.p0; have h1 := H.uni.mem.2
  have h := C.sc hp h1
  have q0 : 0 < 1 - p := by linarith
  have a := (h.Dk_le H.r0.le).mp hT (-(T * ((1 - p) / p)))
  rw [h.dual_eq, C.J_B hp h1, af, C.f_two H.r0 H.uni] at a
  have e : (-(T * ((1 - p) / p))) ^ 2 * (r * p ^ 2 / (1 - p)) = T ^ 2 * r * (1 - p) := by field_simp
  rw [e] at a
  by_contra hc
  have := mul_pos (show 0 < 1 + T ^ 2 by positivity) (not_le.mp hc)
  rw [C.orj_B hp.le h1.le] at this
  linarith
end Cls
end Full
