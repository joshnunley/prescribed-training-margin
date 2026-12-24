import Full.Rk2
import Full.Mo3
/-! **Gaussian integrals** of positive parts, and integration by parts for the score `F`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p : ℝ}

theorem gph_eq : gph = fun x => ph x := by
  funext x; simp [gph, gaussianPDFReal_def, ph]

theorem gph_der (x : ℝ) : HasDerivAt gph (-(x * gph x)) x := by
  have := ph_deriv x
  rw [gph_eq]; convert this using 1; ring

theorem gph_int {φ : ℝ → ℝ} : Integrable φ g1 ↔ Integrable fun x => gph x * φ x := by rw [gph_eq]; exact g1_intble
theorem gph_vol (φ : ℝ → ℝ) : ∫ x, φ x ∂g1 = ∫ x, gph x * φ x := by rw [gph_eq]; exact g1_vol

/-- Integrals of functions that vanish above `x`. -/
theorem gph_set (φ : ℝ → ℝ) (x : ℝ) : ∫ y, (Iic x).indicator φ y ∂g1 = ∫ y in Iic x, gph y * φ y := by
  rw [gph_vol, ← integral_indicator measurableSet_Iic]
  congr 1; funext y
  by_cases h : y ∈ Iic x
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem mx_ind (x y : ℝ) : max 0 (x - y) = (Iic x).indicator (fun y => x - y) y := by
  by_cases h : y ∈ Iic x
  · rw [indicator_of_mem h, max_eq_right (sub_nonneg.mpr h)]
  · rw [indicator_of_notMem h, max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]

/-- Fundamental theorem of calculus on a half line for functions with a Gaussian factor. -/
theorem gph_ftc {φ φ' : ℝ → ℝ} (hd : ∀ y, HasDerivAt φ (φ' y) y) (i : Integrable φ g1) (i' : Integrable φ' g1) (ix : Integrable (fun y => y * φ y) g1) (x : ℝ) :
    ∫ y, (Iic x).indicator (fun y => φ' y - y * φ y) y ∂g1 = gph x * φ x := by
  have d (y : ℝ) : HasDerivAt (fun y => gph y * φ y) (gph y * (φ' y - y * φ y)) y := by
    convert! (gph_der y).mul (hd y) using 1; ring
  have I : Integrable fun y => gph y * (φ' y - y * φ y) := gph_int.mp (i'.sub ix)
  have T := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun y _ => d y) I.integrableOn (gph_int.mp i).integrableOn
  rw [gph_set, integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => d y) I.integrableOn T, sub_zero]

/-- **`E (x - N)₊ = x Φ(x) + φ(x)`.** -/
theorem pK_eq (x : ℝ) : pK x = x * pP x + gph x := by
  have i1 : Integrable (fun y : ℝ => y) g1 := g1_ml2.integrable one_le_two
  have a := gph_ftc (φ := fun _ => 1) (φ' := fun _ => 0) (fun y => hasDerivAt_const y 1) (integrable_const _) (integrable_const _) (by simpa using i1) x
  have e (y : ℝ) : max 0 (x - y) = x * (Iic x).indicator (fun _ => (1:ℝ)) y + (Iic x).indicator (fun y => 0 - y * 1) y := by
    rw [mx_ind]
    by_cases h : y ∈ Iic x
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h]; ring
  have j1 : Integrable ((Iic x).indicator fun _ => (1:ℝ)) g1 := (integrable_const _).indicator measurableSet_Iic
  have j2 : Integrable ((Iic x).indicator fun y => 0 - y * 1) g1 := ((integrable_const (0:ℝ)).sub (i1.mul_const 1)).indicator measurableSet_Iic
  rw [pK, integral_congr_ae (Eventually.of_forall e), integral_add (j1.const_mul x) j2, integral_const_mul, a, ← pP_int, mul_one]

/-- **`E (x - N)₊² = x E (x - N)₊ + Φ(x)`.** -/
theorem pV_eq (x : ℝ) : pV x = x * pK x + pP x := by
  have i1 : Integrable (fun y : ℝ => y) g1 := g1_ml2.integrable one_le_two
  have i2 : Integrable (fun y : ℝ => y * (x - y)) g1 := by
    have := (i1.const_mul x).sub (ml_sq g1_ml2)
    exact this.congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have a := gph_ftc (φ := fun y => x - y) (φ' := fun _ => -1) (fun y => (hasDerivAt_id y).const_sub x) ((integrable_const x).sub i1) (integrable_const _) i2 x
  rw [sub_self, mul_zero] at a
  have e (y : ℝ) : max 0 (x - y) ^ 2 = x * max 0 (x - y) + (Iic x).indicator (fun _ => (1:ℝ)) y + (Iic x).indicator (fun y => -1 - y * (x - y)) y := by
    rw [mx_ind]
    by_cases h : y ∈ Iic x
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h]; ring
  have j1 : Integrable ((Iic x).indicator fun _ => (1:ℝ)) g1 := (integrable_const _).indicator measurableSet_Iic
  have j2 : Integrable ((Iic x).indicator fun y => -1 - y * (x - y)) g1 := ((integrable_const (-1:ℝ)).sub i2).indicator measurableSet_Iic
  have j3 : Integrable (fun y => x * max 0 (x - y)) g1 := (mx_int x).const_mul x
  have j4 : Integrable (fun y => x * max 0 (x - y) + (Iic x).indicator (fun _ => (1:ℝ)) y) g1 := j3.add j1
  rw [pV, integral_congr_ae (Eventually.of_forall e), integral_add j4 j2, integral_add j3 j1, a, integral_const_mul, ← pP_int, add_zero]; rfl

/-- Tangent line of the convex function `E (x - N)₊²`. -/
theorem pV_tan (x δ : ℝ) : pV x + 2 * δ * pK x ≤ pV (x + δ) := by
  have i1 := ml_sq (mx_ml x)
  have i2 := (mx_int x).const_mul (2 * δ)
  rw [pV, pV, pK, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono (i1.add i2) (ml_sq (mx_ml (x + δ))) fun y => ?_
  simp only
  have a1 := le_max_left 0 (x + δ - y)
  have a2 := le_max_right 0 (x + δ - y)
  rcases le_total 0 (x - y) with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (x + δ - y) with h' | h'
    · rw [max_eq_right h']; nlinarith [sq_nonneg δ]
    · rw [max_eq_left h']; nlinarith [mul_nonneg h (neg_nonneg.mpr h')]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 (x + δ - y))]

theorem pV_mono : Monotone pV := fun x y hxy => by
  have := pV_tan x (y - x)
  rw [add_sub_cancel] at this
  have := mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hxy)) (pK_nn x)
  linarith

/-- The scalar observation `B`. -/
def Bs (p : ℝ) (ω : (Unit × ℝ) × ℝ) : ℝ := √p * ω.1.2 + √(1 - p) * ω.2
/-- The score `F`. -/
def Fs (f : ℝ → ℝ) (p : ℝ) (ω : (Unit × ℝ) × ℝ) : ℝ := p / (1 - p) * (zet dU (U1 f) p ω - Bs p ω)

theorem pK_ln (a t p : ℝ) (q : Unit × ℝ) : MemLp (fun y => pK (a - t * Bs p (q, y))) 2 g1 := by
  have m0 : MemLp (fun _ : ℝ => |a| + pK 0 + |t| * |√p * q.2|) 2 g1 := memLp_const _
  have m1 : MemLp (fun y : ℝ => |t * √(1 - p)| * |y|) 2 g1 := g1_ml2.norm.const_mul _
  have bm : MemLp (fun y : ℝ => |a| + pK 0 + |t| * |√p * q.2| + |t * √(1 - p)| * |y|) 2 g1 := m0.add m1
  refine bm.mono' (pK_cont.comp_aestronglyMeasurable (by unfold Bs; fun_prop)) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (pK_nn _)]
  have b1 := pK_le (a - t * Bs p (q, y))
  have b2 : |a - t * Bs p (q, y)| ≤ |a| + |t| * |√p * q.2| + |t * √(1 - p)| * |y| := by
    have : a - t * Bs p (q, y) = a - (t * (√p * q.2) + t * √(1 - p) * y) := by unfold Bs; ring
    rw [this, ← abs_mul, ← abs_mul, add_assoc]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  linarith

namespace Cls
variable (C : Cls f)
include C

theorem pK_ml2 (a t : ℝ) : MemLp (fun ω => pK (a - t * Bs p ω)) 2 (scl dU (U1 f)) := by
  have := scl_prob C.marg.chan
  have b : MemLp (Bs p) 2 (scl dU (U1 f)) := C.B_ml
  have m0 : MemLp (fun _ : (Unit × ℝ) × ℝ => |a| + pK 0) 2 (scl dU (U1 f)) := memLp_const _
  have m1 : MemLp (fun ω => |t| * |Bs p ω|) 2 (scl dU (U1 f)) := b.norm.const_mul _
  have m2 : MemLp (fun ω => |a| + pK 0 + |t| * |Bs p ω|) 2 (scl dU (U1 f)) := m0.add m1
  refine m2.mono' (pK_cont.comp_aestronglyMeasurable (by unfold Bs; fun_prop)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (pK_nn _)]
  have := pK_le (a - t * Bs p ω)
  have := abs_sub a (t * Bs p ω)
  rw [abs_mul] at this
  linarith

theorem pP_i (a t : ℝ) : Integrable (fun ω => pP (a - t * Bs p ω)) (scl dU (U1 f)) := by
  have := scl_prob C.marg.chan
  refine (integrable_const (1:ℝ)).mono' (pP_cont.comp_aestronglyMeasurable (by unfold Bs; fun_prop)) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (pP_nn _)]; exact pP_le _

/-- Integration by parts in the Gaussian variable. -/
theorem st_Z (a t : ℝ) : ∫ ω, ω.2 * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) = -(t * √(1 - p)) * ∫ ω, pP (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
  have := mark_prob C.marg.chan
  have i1 := ml_mul C.N_ml (C.pK_ml2 (p := p) a t)
  have i2 := C.pP_i (p := p) a t
  rw [scl] at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  rw [← integral_const_mul]
  have k (y : ℝ) : HasDerivAt (fun y => pK (a - t * Bs p (q, y))) (-(t * √(1 - p)) * pP (a - t * Bs p (q, y))) y := by
    have d : HasDerivAt (fun y : ℝ => a - t * Bs p (q, y)) (-(t * √(1 - p))) y := by
      unfold Bs
      have := ((((hasDerivAt_id y).const_mul √(1 - p)).const_add (√p * q.2)).const_mul t).const_sub a
      simpa using this
    have := (pK_der (a - t * Bs p (q, y))).comp y d
    rw [mul_comm] at this; exact this
  have km : MemLp (fun y => pK (a - t * Bs p (q, y))) 2 g1 := pK_ln a t p q
  have ip : Integrable (fun y => pP (a - t * Bs p (q, y))) g1 := by
    refine (integrable_const (1:ℝ)).mono' (pP_cont.comp_aestronglyMeasurable (by unfold Bs; fun_prop)) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (pP_nn _)]; exact pP_le _
  exact stein k (km.integrable one_le_two) (ip.const_mul _) (ml_mul g1_ml2 km)

/-- The fitted value as a conditional expectation. -/
theorem st_z (hp : 0 < p) (a t : ℝ) : √p * ∫ ω, zet dU (U1 f) p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) = ∫ ω, ω.1.2 * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
  have ps := scl_prob C.marg.chan
  have sp := Real.sqrt_pos.mpr hp
  have hm : MeasurableSpace.comap (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ) inferInstance ≤ (inferInstance : MeasurableSpace ((Unit × ℝ) × ℝ)) := (mbo_meas p).comap_le
  have sB : StronglyMeasurable[MeasurableSpace.comap (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ) inferInstance] (fun ω : (Unit × ℝ) × ℝ => pK (a - t * Bs p ω)) :=
    ((pK_cont.measurable.comp (by fun_prop : Measurable fun q : Unit × ℝ => a - t * q.2)).comp (comap_measurable (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ))).stronglyMeasurable
  have km := C.pK_ml2 (p := p) a t
  have c := condExp_mul_of_stronglyMeasurable_left (μ := scl dU (U1 f)) (g := fun ω : (Unit × ℝ) × ℝ => ω.1.2) sB (ml_mul km C.G_ml) (scl_G C.marg.chan)
  have e1 := integral_condExp (μ := scl dU (U1 f)) hm (f := (fun ω : (Unit × ℝ) × ℝ => pK (a - t * Bs p ω)) * fun ω => ω.1.2)
  rw [integral_congr_ae c] at e1
  rw [← integral_const_mul]
  have e2 (ω : (Unit × ℝ) × ℝ) : √p * (zet dU (U1 f) p ω * pK (a - t * Bs p ω)) = pK (a - t * Bs p ω) * ((scl dU (U1 f))[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance]) ω := by
    unfold zet; field_simp
  simp only [e2]
  refine e1.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  simp only [Pi.mul_apply]; ring

/-- **The relative score of `B` is `F`**: `E F φ(B) = E B φ(B) - E φ'(B)` for `φ(B) = E[(a - t B - N)₊ | B]`. -/
theorem st_F (hp : 0 < p) (h1 : p < 1) (a t : ℝ) : ∫ ω, Fs f p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) =
    (∫ ω, Bs p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f))) + t * ∫ ω, pP (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
  have q0 : 0 < 1 - p := by linarith
  have km := C.pK_ml2 (p := p) a t
  have i1 := ml_mul (C.zet_ml (p := p)) km
  have i2 : Integrable (fun ω => Bs p ω * pK (a - t * Bs p ω)) (scl dU (U1 f)) := ml_mul (C.B_ml (p := p)) km
  have i3 := ml_mul C.G_ml km
  have i4 := ml_mul C.N_ml km
  have e1 (ω : (Unit × ℝ) × ℝ) : Fs f p ω * pK (a - t * Bs p ω) = p / (1 - p) * (zet dU (U1 f) p ω * pK (a - t * Bs p ω) - Bs p ω * pK (a - t * Bs p ω)) := by unfold Fs; ring
  have e2 (ω : (Unit × ℝ) × ℝ) : Bs p ω * pK (a - t * Bs p ω) = √p * (ω.1.2 * pK (a - t * Bs p ω)) + √(1 - p) * (ω.2 * pK (a - t * Bs p ω)) := by
    rw [show Bs p ω = √p * ω.1.2 + √(1 - p) * ω.2 from rfl]; ring
  have a1 := C.st_z hp a t
  have a2 := C.st_Z (p := p) a t
  have a3 : ∫ ω, Bs p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) = √p * (∫ ω, ω.1.2 * pK (a - t * Bs p ω) ∂(scl dU (U1 f))) + √(1 - p) * ∫ ω, ω.2 * pK (a - t * Bs p ω) ∂(scl dU (U1 f)) := by
    rw [integral_congr_ae (Eventually.of_forall e2), integral_add (i3.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul]
  rw [integral_congr_ae (Eventually.of_forall e1), integral_const_mul, integral_sub i1 i2]
  rw [← a1, a2] at a3
  have s1 := Real.sq_sqrt hp.le
  have s2 := Real.sq_sqrt q0.le
  set X := ∫ ω, zet dU (U1 f) p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f))
  set Y := ∫ ω, Bs p ω * pK (a - t * Bs p ω) ∂(scl dU (U1 f))
  set P := ∫ ω, pP (a - t * Bs p ω) ∂(scl dU (U1 f))
  have a4 : Y = p * X - t * (1 - p) * P := by rw [a3]; linear_combination X * s1 - t * P * s2
  field_simp
  linear_combination (-1) * a4
end Cls
end Full
