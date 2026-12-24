import Full.Orc7
/-! **The oracle gap**: strict inequality. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {f : ℝ → ℝ} {p r κ t T l : ℝ}

namespace Sc
variable (h : Sc ν)
include h

theorem jv_int (x : (ℝ × ℝ) × ℝ) : Integrable (fun q => pV (Lq q x)) ν := by
  have := h.prob
  exact (ml_sq (h.mx2 x)).integral_prod_left

theorem wk_int {w : ℝ × ℝ → ℝ} (hw : MemLp w 2 ν) (x : (ℝ × ℝ) × ℝ) : Integrable (fun q => w q * pK (Lq q x)) ν := ml_mul hw (h.pK_ml x)

/-- Stationarity of the multiplier. -/
theorem stat {y : ℝ × ℝ} (hm : ∀ l', Jv ν (y, l') - l' ^ 2 * af ν ≤ Jv ν (y, l) - l ^ 2 * af ν) : Iw ν (fun q => q.2) (y, l) + l * af ν = 0 := by
  have a0 : 0 < af ν := h.f2_pos
  have tan (δ : ℝ) : Jv ν (y, l) - 2 * δ * Iw ν (fun q => q.2) (y, l) ≤ Jv ν (y, l + δ) := by
    have i1 := h.jv_int (y, l)
    have i2 := (h.wk_int h.f2 (y, l)).const_mul (2 * δ)
    unfold Jv Iw
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_mono (i1.sub i2) (h.jv_int _) fun q => ?_
    have := pV_tan (Lq q (y, l)) (-(δ * q.2))
    have e : Lq q (y, l) + -(δ * q.2) = Lq q (y, l + δ) := by simp only [Lq_ap]; ring
    rw [e] at this
    simp only
    linarith
  set c := Iw ν (fun q => q.2) (y, l) + l * af ν with hc
  have a1 := (sub_le_sub_right (tan (-(c / af ν))) ((l + -(c / af ν)) ^ 2 * af ν)).trans (hm _)
  have e : (l + -(c / af ν)) ^ 2 * af ν = l ^ 2 * af ν - 2 * (c / af ν) * (l * af ν) + c ^ 2 / af ν := by field_simp; ring
  rw [e] at a1
  have e2 : 2 * (c / af ν) * Iw ν (fun q => q.2) (y, l) + 2 * (c / af ν) * (l * af ν) = 2 * (c ^ 2 / af ν) := by rw [← mul_add, ← hc]; ring
  have a2 : c ^ 2 / af ν ≤ 0 := by linarith
  have a3 : c ^ 2 ≤ 0 := by rwa [div_le_iff₀ a0, zero_mul] at a2
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm a3 (sq_nonneg _))

/-- Tangent line of the cost in `t` at a fixed multiplier. -/
theorem tan_t (hκ : 0 ≤ κ) (t T l : ℝ) : Jv ν ((κ * √(1 + T ^ 2), T), l) + 2 * (t - T) * (κ * ell T * Iw ν (fun _ => 1) ((κ * √(1 + T ^ 2), T), l) - Iw ν (fun q => q.1) ((κ * √(1 + T ^ 2), T), l)) ≤
    Jv ν ((κ * √(1 + t ^ 2), t), l) := by
  have := h.prob
  set x := ((κ * √(1 + T ^ 2), T), l)
  have i1 := h.jv_int x
  have i2 := (h.wk_int (memLp_const (1:ℝ)) x).const_mul (κ * ell T)
  have i3 := h.wk_int h.z2 x
  have i4 : Integrable (fun q => κ * ell T * (1 * pK (Lq q x)) - q.1 * pK (Lq q x)) ν := i2.sub i3
  unfold Jv Iw
  rw [← integral_const_mul, ← integral_sub i2 i3, ← integral_const_mul, ← integral_add i1 (i4.const_mul _)]
  refine integral_mono (i1.add (i4.const_mul _)) (h.jv_int _) fun q => ?_
  have a := pV_tan (Lq q x) ((t - T) * (κ * ell T - q.1))
  have b : Lq q x + (t - T) * (κ * ell T - q.1) ≤ Lq q ((κ * √(1 + t ^ 2), t), l) := by
    have := mul_le_mul_of_nonneg_left (s_tan t T) hκ
    simp only [Lq_ap, x]; linarith
  have c := a.trans (pV_mono b)
  simp only
  linarith
end Sc

namespace Cls
variable (C : Cls f)
include C

/-- **The oracle gap.** At a point `T > 0` with `D_κ(T) ≤ u²` the value of `J_κ` is strictly negative as soon as `D_κ` has values below `u²`. -/
theorem gap_lt (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hT0 : 0 < T) (hT : Dk (zfl dU (U1 f) p) κ T ≤ ENNReal.ofReal r) (ht : Dk (zfl dU (U1 f) p) κ t < ENNReal.ofReal r) :
    orj (mlw f) r κ (√p * ell T) < 0 := by
  have hp := H.p0; have h1 := H.uni.mem.2; have r0 := H.r0
  have h := C.sc hp h1
  have q0 : 0 < 1 - p := by linarith
  have sp := s_pos T; have ss := s_sq T
  refine lt_of_le_of_ne (C.gap_le H hT) fun h0 => ?_
  have ha : af (zfl dU (U1 f) p) = r * p ^ 2 / (1 - p) := C.f_two r0 H.uni
  have eq := C.orj_B hp.le h1.le r κ T
  rw [h0, mul_zero] at eq
  set l := -(T * ((1 - p) / p)) with hl
  set a := κ * √(1 + T ^ 2) with hak
  have e : l ^ 2 * af (zfl dU (U1 f) p) = T ^ 2 * r * (1 - p) := by rw [ha, hl]; field_simp
  have jB : Jv (zfl dU (U1 f) p) ((a, T), l) = ∫ ω, pV (a - T * Bs p ω) ∂(scl dU (U1 f)) := C.J_B hp h1 a T
  have E1 : Jv (zfl dU (U1 f) p) ((a, T), l) - l ^ 2 * af (zfl dU (U1 f) p) = r := by rw [e, jB]; linarith
  -- the multiplier is stationary
  have st := h.stat (y := (a, T)) (l := l) fun l' => by
    have := (h.Dk_le r0.le).mp hT l'
    rw [h.dual_eq] at this; rw [E1]; exact this
  -- the derivative in `t` vanishes
  have ps := scl_prob C.marg.chan
  have b1 : Iw (zfl dU (U1 f) p) (fun q => q.2) ((a, T), l) = ∫ ω, Fs f p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f)) := C.I_B hp h1 measurable_snd a T
  have b2 : Iw (zfl dU (U1 f) p) (fun q => q.1) ((a, T), l) = ∫ ω, zet dU (U1 f) p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f)) := C.I_B hp h1 measurable_fst a T
  have b3 : Iw (zfl dU (U1 f) p) (fun _ => 1) ((a, T), l) = ∫ ω, 1 * pK (a - T * Bs p ω) ∂(scl dU (U1 f)) := C.I_B hp h1 measurable_const a T
  simp only [one_mul] at b3
  have km := C.pK_ml2 (p := p) a T
  have iB : Integrable (fun ω => Bs p ω * pK (a - T * Bs p ω)) (scl dU (U1 f)) := ml_mul (C.B_ml (p := p)) km
  have iF : Integrable (fun ω => Fs f p ω * pK (a - T * Bs p ω)) (scl dU (U1 f)) := ml_mul (C.F_ml (p := p)) km
  have iK := km.integrable one_le_two
  have c1 := C.st_F hp h1 a T
  have c2 : ∫ ω, zet dU (U1 f) p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f)) = (∫ ω, Bs p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f))) + (1 - p) / p * ∫ ω, Fs f p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f)) := by
    rw [← integral_const_mul, ← integral_add iB (iF.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    unfold Fs; field_simp; ring
  have c3 : ∫ ω, pV (a - T * Bs p ω) ∂(scl dU (U1 f)) = a * (∫ ω, pK (a - T * Bs p ω) ∂(scl dU (U1 f))) - T * (∫ ω, Bs p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f))) + ∫ ω, pP (a - T * Bs p ω) ∂(scl dU (U1 f)) := by
    have i1 : Integrable (fun ω => a * pK (a - T * Bs p ω) - T * (Bs p ω * pK (a - T * Bs p ω))) (scl dU (U1 f)) := (iK.const_mul a).sub (iB.const_mul T)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (iK.const_mul a) (iB.const_mul T), ← integral_add i1 (C.pP_i a T)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [pV_eq]; ring
  rw [ha, b1] at st
  set m := ∫ ω, pK (a - T * Bs p ω) ∂(scl dU (U1 f))
  set BK := ∫ ω, Bs p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f))
  set FK := ∫ ω, Fs f p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f))
  set ZK := ∫ ω, zet dU (U1 f) p ω * pK (a - T * Bs p ω) ∂(scl dU (U1 f))
  set P := ∫ ω, pP (a - T * Bs p ω) ∂(scl dU (U1 f))
  have f1 : FK = T * r * p := by
    have : l * (r * p ^ 2 / (1 - p)) = -(T * r * p) := by rw [hl]; field_simp
    linarith
  have f2 : ZK = BK + T * r * (1 - p) := by rw [c2, f1]; field_simp
  have f3 : T * (a * m) = (1 + T ^ 2) * ZK := by
    have : a * m - T * BK + P = r * (1 + T ^ 2 * (1 - p)) := by linarith
    rw [f2]; linear_combination T * this + c1 - f1
  have f4 : κ * ell T * m = ZK := by
    have : κ * ell T * m * (1 + T ^ 2) = T * (a * m) := by rw [← ss, hak]; unfold ell; field_simp
    rw [f3] at this
    exact mul_right_cancel₀ (show 1 + T ^ 2 ≠ 0 by positivity) (by linarith)
  -- contradiction at a strictly feasible point
  have tn := h.tan_t hκ t T l
  rw [b3, b2, f4, sub_self, mul_zero, add_zero] at tn
  have fin : Dk (zfl dU (U1 f) p) κ t ≠ ⊤ := (ht.trans ENNReal.ofReal_lt_top).ne
  have v0 : 0 ≤ (Dk (zfl dU (U1 f) p) κ t).toReal := ENNReal.toReal_nonneg
  have v1 : (Dk (zfl dU (U1 f) p) κ t).toReal < r := by
    rw [← ENNReal.ofReal_toReal fin] at ht
    exact (ENNReal.ofReal_lt_ofReal_iff r0).mp ht
  have := (h.Dk_le v0).mp (ENNReal.ofReal_toReal fin).symm.le l
  rw [h.dual_eq] at this
  linarith
end Cls
end Full
