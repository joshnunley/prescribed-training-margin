import Full.Mo1
/-! **Law of `(ζ, F)` for monotone density ratios.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p s : ℝ}

/-- The trivial mark. -/
abbrev dU : Measure Unit := Measure.dirac ()
/-- The density ratio with the trivial mark. -/
def U1 (f : ℝ → ℝ) : Unit → ℝ → ℝ := fun _ => f

theorem um : MeasurePreserving (Prod.mk () : ℝ → Unit × ℝ) g1 (dU.prod g1) := ⟨measurable_prodMk_left, (Measure.dirac_prod ()).symm⟩

theorem u_int {F : Unit × ℝ → ℝ} (mF : Measurable F) : ∫ q, F q ∂(dU.prod g1) = ∫ x, F ((), x) ∂g1 := by
  rw [← um.map_eq, integral_map um.measurable.aemeasurable mF.aestronglyMeasurable]

namespace Cls
variable (C : Cls f)
include C

theorem meas : Measurable f := C.mono.measurable

theorem marg : Margin dU (U1 f) where
  prob := inferInstance
  full m := by simp
  meas _ := C.meas
  nn _ := C.nn
  one _ := C.one
  ent _ := C.ent

theorem int0 : Integrable f g1 := by
  by_contra hc
  have := C.one
  rw [integral_undef hc] at this; exact zero_ne_one this
theorem int1 : Integrable (fun x => x * f x) g1 := um.integrable_comp (m1f_meas C.marg.chan.meas).aestronglyMeasurable |>.mpr C.marg.chan.m1_int
theorem int2 : Integrable (fun x => x ^ 2 * f x) g1 := um.integrable_comp (m2f_meas C.marg.chan.meas).aestronglyMeasurable |>.mpr C.marg.chan.m2_int

theorem pos {x : ℝ} (hx : 0 < x) : 0 < f x := by
  refine lt_of_le_of_ne (C.nn x) fun h0 => C.inf x hx ?_
  rw [ae_withDensity_iff C.meas.ennreal_ofReal]
  refine Eventually.of_forall fun y hy => ?_
  by_contra hc
  have := C.mono (not_le.mp hc).le
  rw [← h0] at this
  exact hy (ENNReal.ofReal_of_nonpos this)

/-- The mean of `G` is positive. -/
theorem mean_pos : 0 < ∫ x, x * f x ∂g1 := by
  have := cheb C.mono C.nc one_pos (a := 0) (by simpa using C.int1)
  simpa using this

/-- Good values of the score. -/
theorem good (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ b ∂g1, Gp (U1 f) 0 p ((), b) := um.quasiMeasurePreserving.ae (C.marg.chan.gp 0 h0 h1)

theorem t_pos (h1 : p < 1) {b : ℝ} (g : Gp (U1 f) 0 p ((), b)) : 0 < sm (U1 f) p () b := by
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  refine (integral_pos_iff_support_of_nonneg (fun z => C.nn _) g.i0).mpr (lt_of_lt_of_le (g1_Ioi (-(√p * b) / √(1 - p))) (measure_mono fun z hz => ?_))
  have : -(√p * b) / √(1 - p) < z := hz
  rw [div_lt_iff₀ s0] at this
  exact (C.pos (by linarith)).ne'

/-- The conditional mean in terms of a covariance. -/
theorem n_eq {b : ℝ} (hs : 0 < √(1 - p)) (g : Gp (U1 f) 0 p ((), b)) : Integrable (fun z => z * f (√p * b + √(1 - p) * z)) g1 ∧
    sm (m1f (U1 f)) p () b = √p * b * sm (U1 f) p () b + √(1 - p) * ∫ z, z * f (√p * b + √(1 - p) * z) ∂g1 := by
  have i1 := g.i1
  have i0 : Integrable (fun z => f (√p * b + √(1 - p) * z)) g1 := g.i0
  have e (z : ℝ) : m1f (U1 f) () (√p * b + √(1 - p) * z) = √p * b * f (√p * b + √(1 - p) * z) + √(1 - p) * (z * f (√p * b + √(1 - p) * z)) := by simp only [m1f, U1]; ring
  have i2 : Integrable (fun z => z * f (√p * b + √(1 - p) * z)) g1 := by
    refine ((i1.sub (i0.const_mul (√p * b))).const_mul (√(1 - p))⁻¹).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, e]; field_simp; ring
  refine ⟨i2, ?_⟩
  unfold sm
  simp only [e]
  rw [integral_add (i0.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]; rfl

/-- `ζ` as a function of the score. -/
def _root_.Full.zc (f : ℝ → ℝ) (p b : ℝ) : ℝ := Rc (U1 f) p () b / √p

theorem ae_z (h0 : 0 ≤ p) (h1 : p < 1) {P : ℝ × ℝ → Prop} (mP : MeasurableSet {q | P q}) :
    (∀ᵐ q ∂(zfl dU (U1 f) p), P q) ↔ ∀ᵐ b ∂g1, P (zc f p b, p / (1 - p) * (zc f p b - b)) := by
  have ch := C.marg.chan
  have mV := Vt_meas ch.meas p
  have mS := (sm_meas' ch.meas p).ennreal_ofReal
  rw [zfl, trip_eq ch h0 h1.le, nv, Measure.map_map measurable_snd mV, ae_map_iff (measurable_snd.comp mV).aemeasurable mP, lw, ae_withDensity_iff mS]
  have m2 : MeasurableSet {q : Unit × ℝ | ENNReal.ofReal (sm (U1 f) p q.1 q.2) ≠ 0 → P ((Prod.snd ∘ Vt (U1 f) p) q)} := by
    have : {q : Unit × ℝ | ENNReal.ofReal (sm (U1 f) p q.1 q.2) ≠ 0 → P ((Prod.snd ∘ Vt (U1 f) p) q)} = {q | ENNReal.ofReal (sm (U1 f) p q.1 q.2) = 0} ∪ (Prod.snd ∘ Vt (U1 f) p) ⁻¹' {q | P q} := by
      ext q; simp only [Set.mem_ofPred_eq, mem_union, mem_preimage]; tauto
    rw [this]
    exact (mS (measurableSet_singleton 0)).union ((measurable_snd.comp mV) mP)
  rw [← um.map_eq, ae_map_iff um.measurable.aemeasurable m2]
  constructor
  · intro H
    filter_upwards [H, C.good h0 h1.le] with b h g
    exact h (ENNReal.ofReal_pos.mpr (C.t_pos h1 g)).ne'
  · intro H
    filter_upwards [H] with b h _ using h

theorem zc_eq (hp : 0 < p) (h1 : p < 1) {b : ℝ} (g : Gp (U1 f) 0 p ((), b)) : zc f p b - b = √(1 - p) / √p * (∫ z, z * f (√p * b + √(1 - p) * z) ∂g1) / sm (U1 f) p () b := by
  have t := C.t_pos h1 g
  have sp := Real.sqrt_pos.mpr hp
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  rw [zc, Rc, (C.n_eq s0 g).2]
  field_simp; ring

/-- **The fitted column is positive.** -/
theorem f_pos (hp : 0 < p) (h1 : p < 1) : ∀ᵐ q ∂(zfl dU (U1 f) p), 0 < q.2 := by
  refine (C.ae_z hp.le h1 (measurableSet_lt measurable_const measurable_snd)).mpr ?_
  filter_upwards [C.good hp.le h1.le] with b g
  have t := C.t_pos h1 g
  have sp := Real.sqrt_pos.mpr hp
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  have c := cheb C.mono C.nc s0 (C.n_eq s0 g).1
  rw [C.zc_eq hp h1 g]
  have : 0 < 1 - p := by linarith
  positivity

theorem no_low (hp : 0 < p) (h1 : p < 1) {κ : ℝ} (hm : g1 {z | √(1 - p) * z < κ * √p ∧ 0 < f (√(1 - p) * z)} ≠ 0) : ¬ ∀ᵐ q ∂(zfl dU (U1 f) p), κ ≤ q.1 := by
  intro H
  have sp := Real.sqrt_pos.mpr hp
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  have H := (C.ae_z hp.le h1 (measurableSet_le measurable_const measurable_fst)).mp H
  refine tilt_low C.meas C.nn hp s0 hm ?_
  filter_upwards [H, C.good hp.le h1.le] with b h g
  have t := C.t_pos h1 g
  have i1 := g.i1
  have i0 := g.i0
  have e (z : ℝ) : (√p * b + √(1 - p) * z - κ * √p) * f (√p * b + √(1 - p) * z) = m1f (U1 f) () (√p * b + √(1 - p) * z) - κ * √p * U1 f () (√p * b + √(1 - p) * z) := by simp only [m1f, U1]; ring
  simp only [e]
  refine ⟨i1.sub (i0.const_mul _), ?_⟩
  rw [integral_sub i1 (i0.const_mul _), integral_const_mul]
  have h : κ ≤ sm (m1f (U1 f)) p () b / sm (U1 f) p () b / √p := h
  rw [le_div_iff₀ sp, le_div_iff₀ t] at h
  exact sub_nonneg.mpr h

theorem low (hp : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 < κ) : ¬ ∀ᵐ q ∂(zfl dU (U1 f) p), κ ≤ q.1 := by
  have sp := Real.sqrt_pos.mpr hp
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  refine C.no_low hp h1 fun h0 => ?_
  have h2 : g1 (Ioo 0 (κ * √p / √(1 - p))) = 0 := measure_mono_null (t := {z | √(1 - p) * z < κ * √p ∧ 0 < f (√(1 - p) * z)}) (fun z hz => ⟨by have := hz.2; rw [lt_div_iff₀ s0] at this; linarith, C.pos (mul_pos s0 hz.1)⟩) h0
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h2
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.mpr (by positivity))

theorem zz (hp : 0 < p) (h1 : p < 1) (H : ∀ᵐ q ∂(zfl dU (U1 f) p), 0 ≤ q.1) : ∀ᵐ q ∂(zfl dU (U1 f) p), 0 < q.1 := by
  have sp := Real.sqrt_pos.mpr hp
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  have h0 : g1 {z | √(1 - p) * z < 0 * √p ∧ 0 < f (√(1 - p) * z)} = 0 := by
    by_contra hc; exact C.no_low hp h1 hc H
  -- `f` vanishes on the negative half-line
  have neg (x : ℝ) (hx : x < 0) : f x = 0 := by
    refine le_antisymm (not_lt.mp fun hc => ?_) (C.nn x)
    have h2 : g1 (Ioo (x / √(1 - p)) 0) = 0 := measure_mono_null (t := {z | √(1 - p) * z < 0 * √p ∧ 0 < f (√(1 - p) * z)}) (fun z hz => ⟨by have := mul_neg_of_pos_of_neg s0 hz.2; linarith, hc.trans_le (C.mono (by have := hz.1; rw [div_lt_iff₀ s0] at this; linarith))⟩) h0
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    have := div_neg_of_neg_of_pos hx s0
    linarith
  refine (C.ae_z hp.le h1 (measurableSet_lt measurable_const measurable_fst)).mpr ?_
  filter_upwards [C.good hp.le h1.le] with b g
  have t := C.t_pos h1 g
  have n : 0 < sm (m1f (U1 f)) p () b := by
    have nn (z : ℝ) : 0 ≤ m1f (U1 f) () (√p * b + √(1 - p) * z) := by
      rcases le_or_gt 0 (√p * b + √(1 - p) * z) with h | h
      · exact mul_nonneg h (C.nn _)
      · simp only [m1f, U1, neg _ h, mul_zero, le_refl]
    refine (integral_pos_iff_support_of_nonneg nn g.i1).mpr (lt_of_lt_of_le (g1_Ioi (-(√p * b) / √(1 - p))) (measure_mono fun z hz => ?_))
    have : -(√p * b) / √(1 - p) < z := hz
    rw [div_lt_iff₀ s0] at this
    have x0 : 0 < √p * b + √(1 - p) * z := by linarith
    exact (mul_pos x0 (C.pos x0)).ne'
  exact div_pos (div_pos n t) sp
end Cls
end Full
