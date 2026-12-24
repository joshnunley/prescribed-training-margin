import Full.Fg1
import Full.Orc6
/-! **The scalar score at the maximizer** and the condition for decreasing curves. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {s p u r : ℝ}

/-- The score as a function of the conditional mean. -/
theorem phs_rc (C : Cls f) (p0 : 0 < p) (p1 : p < 1) (b : ℝ) : p / (1 - p) * (Rc (U1 f) p () b / √p - b) = phs (mlw f) √p b := by
  have := C.mlw_prob
  have := Measure.isProbabilityMeasure_map (μ := mlw f) (f := fun x => √p * x) (by fun_prop)
  have q0 : 0 < 1 - p := by linarith
  have sp := Real.sqrt_pos.mpr p0
  have ss := Real.sq_sqrt p0.le
  have K : 0 < kq (1 - p) / kq 1 * Real.exp (b ^ 2 / 2) := mul_pos (div_pos (kq_pos q0) (kq_pos one_pos)) (Real.exp_pos _)
  have z := zm0_pos (M := (mlw f).map fun x => √p * x) q0 b
  have mg := gex_cont (1 - p)
  have h1 : sm (m1f (U1 f)) p () b = kq (1 - p) / kq 1 * Real.exp (b ^ 2 / 2) * ∫ y, y * gex (1 - p) (b - √p * y) ∂(mlw f) := gm_chg C p0.le p1 (F := fun x => x) measurable_id' b
  have h2 : sm (U1 f) p () b = kq (1 - p) / kq 1 * Real.exp (b ^ 2 / 2) * zm0 ((mlw f).map fun x => √p * x) (1 - p) b := hsd_eq C p0.le p1 b
  have i1 : Integrable (fun y => y * gex (1 - p) (b - √p * y)) (mlw f) := by
    refine (C.mlw_L2.integrable one_le_two).mono (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gex_pos _ _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (gex_le q0 _)
  have i0 : Integrable (fun y => gex (1 - p) (b - √p * y)) (mlw f) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (gex_pos _ _).le]; exact gex_le q0 _)
  have h3 : zm1 ((mlw f).map fun x => √p * x) (1 - p) b = -(b / (1 - p)) * zm0 ((mlw f).map fun x => √p * x) (1 - p) b + √p / (1 - p) * ∫ y, y * gex (1 - p) (b - √p * y) ∂(mlw f) := by
    rw [zm_chg, ← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) (i1.const_mul _)]
    refine (integral_map (by fun_prop) (by fun_prop)).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    simp only; ring
  rw [Rc, h1, h2, mul_div_mul_left _ _ K.ne', phs, ss, msc, h3]
  set A := ∫ y, y * gex (1 - p) (b - √p * y) ∂(mlw f)
  set Z := zm0 ((mlw f).map fun x => √p * x) (1 - p) b
  have e : p = √p * √p := (Real.mul_self_sqrt p0.le).symm
  have e2 : p / (1 - p) * (A / Z / √p - b) = (√p * (A / Z) - p * b) / (1 - p) := by
    have : p * (A / Z / √p) = √p * (A / Z) := by rw [mul_div_assoc', div_eq_iff sp.ne']; nth_rewrite 1 [e]; ring
    rw [div_mul_eq_mul_div, mul_sub, this]
  rw [e2]; field_simp; ring

/-- **The second moment of the score** at the level `p`. -/
theorem zfl_two (C : Cls f) (p0 : 0 < p) (p1 : p < 1) : ∫ q, q.2 ^ 2 ∂(zfl dU (U1 f) p) = p * Isd f p := by
  have := C.mlw_prob
  have ch := C.marg.chan
  have := mark_prob ch
  have m1 : Measurable fun q : Unit × ℝ × ℝ => q.2.2 ^ 2 := by fun_prop
  have mr : Measurable fun q : ℝ × ℝ => phs (mlw f) √p (√p * q.1 + √(1 - p) * q.2) ^ 2 := by
    have := Measure.isProbabilityMeasure_map (μ := mlw f) (f := fun x => √p * x) (by fun_prop)
    have h : Measurable (phs (mlw f) √p) := (msc_cont (M := (mlw f).map fun x => √p * x) (by rw [Real.sq_sqrt p0.le]; linarith)).measurable
    exact (h.comp (by fun_prop)).pow_const 2
  have mk : MeasurePreserving (fun ω : (Unit × ℝ) × ℝ => (ω.1.2, ω.2)) (scl dU (U1 f)) ((mlw f).prod g1) :=
    MeasurePreserving.prod (⟨measurable_snd, C.mark_mlw⟩ : MeasurePreserving (Prod.snd : Unit × ℝ → ℝ) (markLaw dU (U1 f)) (mlw f)) (MeasurePreserving.id g1)
  have m2 : Measurable fun q : Unit × ℝ => (Vt (U1 f) p q).2.2 ^ 2 := m1.comp (Vt_meas ch.meas p)
  rw [zfl, trip_eq ch p0.le p1.le, integral_map measurable_snd.aemeasurable (by fun_prop), nv, integral_map (Vt_meas ch.meas p).aemeasurable m1.aestronglyMeasurable, ← mbo_law ch p0.le p1.le,
    integral_map (mbo_meas p).aemeasurable m2.aestronglyMeasurable, Isd_eq C p0 p1, mul_div_cancel₀ _ p0.ne', Ihc, Real.sq_sqrt p0.le]
  simp only [Bsc]
  rw [← mk.map_eq, integral_map mk.measurable.aemeasurable (by rw [mk.map_eq]; exact mr.aestronglyMeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Vt, mbo]
  rw [phs_rc C p0 p1]

/-- **First-order condition** at a unique maximizer: `(1 - p) I(p) / p = u²`. -/
theorem foc (C : Cls f) (hr : 0 < r) (H : Uni (Psi dU (U1 f)) r p) : (1 - p) * Isd f p / p = r := by
  have p0 := C.p_pos hr H
  have p1 := H.mem.2
  have h := C.f_two hr H
  rw [zfl_two C p0 p1] at h
  have : 0 < 1 - p := by linarith
  have h2 : Isd f p = r * p / (1 - p) := by
    have : p * Isd f p = p * (r * p / (1 - p)) := by rw [h]; ring
    exact mul_left_cancel₀ p0.ne' this
  rw [h2]; field_simp

/-- Decrease of `(1 - s) I(s) / s`. -/
def Gdec (f : ℝ → ℝ) : Prop := StrictAntiOn (fun s => (1 - s) * Isd f s / s) (Ioo 0 1)

/-- **Condition (24) from the decrease.** -/
theorem Gdec.easy (C : Cls f) (G : Gdec f) (hu : 0 < u) (hp : Pmax f u p) : Easy f u p := by
  have H := (C.pmx hu hp).uni
  have hr : 0 < u ^ 2 := by positivity
  have p0 := C.p_pos hr H
  have p1 := H.mem.2
  intro s s0 s1
  rcases s0.eq_or_lt with rfl | s0
  · have h : Isd f 0 = (∫ x, x * f x ∂g1) ^ 2 := if_pos rfl
    have m := C.mean_pos
    rw [Tsd, h]; positivity
  · have g := G ⟨s0, s1.trans p1⟩ ⟨p0, p1⟩ s1
    simp only [foc C hr H] at g
    rw [lt_div_iff₀ s0] at g
    have t : 0 < 1 - s := by linarith
    have I0 : 0 < Isd f s := by
      have : 0 < (1 - s) * Isd f s := lt_trans (by positivity) g
      exact pos_of_mul_pos_right this t.le
    rw [Tsd, lt_div_iff₀ (by positivity)]
    linarith
end Full
