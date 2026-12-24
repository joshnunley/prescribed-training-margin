import Full.Stab
import Full.Coarse
/-! Mixtures of two channels, with and without a flag that tells which of the two was used. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {f1 f2 : S → ℝ → ℝ} {θ : ℝ}

/-- Law of the flag: `false` has probability `θ`. -/
def bm (θ : ℝ) : Measure Bool := ENNReal.ofReal (1 - θ) • Measure.dirac true + ENNReal.ofReal θ • Measure.dirac false
/-- Channel with a flag. -/
def fg (f1 f2 : S → ℝ → ℝ) : S × Bool → ℝ → ℝ := fun y x => if y.2 = true then f1 y.1 x else f2 y.1 x
/-- Mixture of two channels. -/
def mx (θ : ℝ) (f1 f2 : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => (1 - θ) * f1 m x + θ * f2 m x

theorem bm_prob (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : IsProbabilityMeasure (bm θ) := ⟨by
  simp only [bm, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]⟩

instance bm_fin : IsFiniteMeasure (bm θ) := ⟨by
  simp only [bm, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩

theorem bm_lint (F : Bool → ℝ≥0∞) : ∫⁻ a, F a ∂(bm θ) = ENNReal.ofReal (1 - θ) * F true + ENNReal.ofReal θ * F false := by
  rw [bm, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; rfl

/-- Integrals over marks, flag and a further variable. -/
theorem fg_lint [IsProbabilityMeasure π] {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F : (S × Bool) × Z → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ q, F q ∂((π.prod (bm θ)).prod μ) = ENNReal.ofReal (1 - θ) * ∫⁻ p : S × Z, F ((p.1, true), p.2) ∂(π.prod μ) + ENNReal.ofReal θ * ∫⁻ p : S × Z, F ((p.1, false), p.2) ∂(π.prod μ) := by
  have mt (a : Bool) : Measurable fun p : S × Z => ((p.1, a), p.2) := by fun_prop
  have m1 (a : Bool) : Measurable fun p : S × Z => F ((p.1, a), p.2) := mF.comp (mt a)
  have m2 : Measurable fun y : S × Bool => ∫⁻ x, F (y, x) ∂μ := mF.lintegral_prod_right'
  have m3 (a : Bool) : Measurable fun m : S => ∫⁻ x, F ((m, a), x) ∂μ := m2.comp (by fun_prop : Measurable fun m : S => (m, a))
  rw [lintegral_prod _ mF.aemeasurable, lintegral_prod _ m2.aemeasurable, lintegral_prod _ (m1 true).aemeasurable, lintegral_prod _ (m1 false).aemeasurable]
  simp_rw [bm_lint]
  rw [lintegral_add_left ((m3 true).const_mul _), lintegral_const_mul _ (m3 true), lintegral_const_mul _ (m3 false)]

/-- The null law of marks, flag and margin. -/
theorem fg_base [IsProbabilityMeasure π] : (π.prod (bm θ)).prod g1 =
    ENNReal.ofReal (1 - θ) • (π.prod g1).map (fun p => ((p.1, true), p.2)) + ENNReal.ofReal θ • (π.prod g1).map (fun p => ((p.1, false), p.2)) := by
  have mt (a : Bool) : Measurable fun p : S × ℝ => ((p.1, a), p.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  rw [fg_lint mF, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map mF (mt true), lintegral_map mF (mt false)]
  rfl

theorem fg_int [IsProbabilityMeasure π] {F : (S × Bool) × ℝ → ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (mF : Measurable F) (i1 : Integrable (fun p : S × ℝ => F ((p.1, true), p.2)) (π.prod g1))
    (i2 : Integrable (fun p : S × ℝ => F ((p.1, false), p.2)) (π.prod g1)) : Integrable F ((π.prod (bm θ)).prod g1) ∧
      ∫ q, F q ∂((π.prod (bm θ)).prod g1) = (1 - θ) * ∫ p : S × ℝ, F ((p.1, true), p.2) ∂(π.prod g1) + θ * ∫ p : S × ℝ, F ((p.1, false), p.2) ∂(π.prod g1) := by
  have mt (a : Bool) : Measurable fun p : S × ℝ => ((p.1, a), p.2) := by fun_prop
  have j1 : Integrable F ((π.prod g1).map fun p => ((p.1, true), p.2)) := (integrable_map_measure mF.aestronglyMeasurable (mt true).aemeasurable).mpr i1
  have j2 : Integrable F ((π.prod g1).map fun p => ((p.1, false), p.2)) := (integrable_map_measure mF.aestronglyMeasurable (mt false).aemeasurable).mpr i2
  have k1 := j1.smul_measure (c := ENNReal.ofReal (1 - θ)) ENNReal.ofReal_ne_top
  have k2 := j2.smul_measure (c := ENNReal.ofReal θ) ENNReal.ofReal_ne_top
  rw [fg_base]
  refine ⟨k1.add_measure k2, ?_⟩
  rw [integral_add_measure k1 k2, integral_smul_measure, integral_smul_measure, integral_map (mt true).aemeasurable mF.aestronglyMeasurable, integral_map (mt false).aemeasurable mF.aestronglyMeasurable,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0]
  rfl

theorem fg_meas (m1 : Measurable (Function.uncurry f1)) (m2 : Measurable (Function.uncurry f2)) : Measurable (Function.uncurry (fg f1 f2)) := by
  have a1 : Measurable fun q : (S × Bool) × ℝ => f1 q.1.1 q.2 := m1.comp (by fun_prop : Measurable fun q : (S × Bool) × ℝ => (q.1.1, q.2))
  have a2 : Measurable fun q : (S × Bool) × ℝ => f2 q.1.1 q.2 := m2.comp (by fun_prop : Measurable fun q : (S × Bool) × ℝ => (q.1.1, q.2))
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop : Measurable fun q : (S × Bool) × ℝ => q.1.2) measurable_const) a1 a2

theorem fg_chan (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Chan (π.prod (bm θ)) (fg f1 f2) := by
  have := c1.prob
  have := bm_prob h0 h1
  have mf := fg_meas c1.meas c2.meas
  have a := fg_int h0 h1 (F := fun q => fg f1 f2 q.1 q.2) mf (by simpa [fg] using c1.int) (by simpa [fg] using c2.int)
  have b := fg_int h0 h1 (F := fun q => klFun (fg f1 f2 q.1 q.2)) (measurable_klFun.comp mf) (by simpa [fg] using c1.ent) (by simpa [fg] using c2.ent)
  refine ⟨inferInstance, mf, fun y x => ?_, ?_, b.1⟩
  · unfold fg; split_ifs
    · exact c1.nn _ _
    · exact c2.nn _ _
  · refine a.2.trans ?_
    have e1 : ∫ p : S × ℝ, f1 p.1 p.2 ∂(π.prod g1) = 1 := c1.one
    have e2 : ∫ p : S × ℝ, f2 p.1 p.2 ∂(π.prod g1) = 1 := c2.one
    simp only [fg, ite_true, Bool.false_eq_true, ite_false, e1, e2]; ring

theorem fg_gm (y : S × Bool) (q u : ℝ) : gm (fg f1 f2 y) q u = if y.2 = true then gm (f1 y.1) q u else gm (f2 y.1) q u := by
  unfold fg; split_ifs <;> rfl

/-- Entropy function of the flagged channel. -/
theorem fg_psi (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    Psi (π.prod (bm θ)) (fg f1 f2) q = (1 - θ) * Psi π f1 q + θ * Psi π f2 q := by
  have := c1.prob
  have := bm_prob h0 h1
  have c := fg_chan c1 c2 h0 h1
  rw [c.psi_eq hq.1 hq.2, c1.psi_eq hq.1 hq.2, c2.psi_eq hq.1 hq.2]
  have mF : Measurable fun y : (S × Bool) × ℝ => klFun (gm (fg f1 f2 y.1) q (√q * y.2)) := measurable_klFun.comp (Tam.gmh_meas c.meas q)
  have b := fg_int h0 h1 mF (by simpa [fg_gm] using c1.psi_int hq.1 hq.2) (by simpa [fg_gm] using c2.psi_int hq.1 hq.2)
  refine b.2.trans ?_
  simp only [fg_gm, ite_true, Bool.false_eq_true, ite_false]

/-- The null channel. -/
theorem one_chan [IsProbabilityMeasure π] : Chan π (fun _ _ => 1) := ⟨inferInstance, measurable_const, fun _ _ => zero_le_one, by simp, by simp⟩
theorem one_psi [IsProbabilityMeasure π] (q : ℝ) : Psi π (fun _ _ => 1) q = 0 := by simp [Psi, gm, klFun_one]

theorem mx_chan (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Chan π (mx θ f1 f2) := by
  have := c1.prob
  have t0 : 0 ≤ 1 - θ := by linarith
  have mf : Measurable (Function.uncurry (mx θ f1 f2)) := (c1.meas.const_mul (1 - θ)).add (c2.meas.const_mul θ)
  have n0 (m x) : 0 ≤ mx θ f1 f2 m x := add_nonneg (mul_nonneg t0 (c1.nn m x)) (mul_nonneg h0 (c2.nn m x))
  refine ⟨inferInstance, mf, n0, ?_, ?_⟩
  · have e1 : ∫ p : S × ℝ, f1 p.1 p.2 ∂(π.prod g1) = 1 := c1.one
    have e2 : ∫ p : S × ℝ, f2 p.1 p.2 ∂(π.prod g1) = 1 := c2.one
    have := integral_add (c1.int.const_mul (1 - θ)) (c2.int.const_mul θ)
    rw [integral_const_mul, integral_const_mul, e1, e2] at this
    refine this.trans (by ring)
  · refine Integrable.mono' ((c1.ent.const_mul (1 - θ)).add (c2.ent.const_mul θ)) (measurable_klFun.comp mf).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (klFun_nonneg (n0 _ _))]
    exact convexOn_klFun.2 (c1.nn _ _) (c2.nn _ _) t0 h0 (sub_add_cancel 1 θ)

theorem mx_gm (c1 : Chan π f1) (c2 : Chan π f2) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ᵐ y ∂(π.prod g1), gm (mx θ f1 f2 y.1) q (√q * y.2) = (1 - θ) * gm (f1 y.1) q (√q * y.2) + θ * gm (f2 y.1) q (√q * y.2) := by
  have := c1.prob
  have mm : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := by fun_prop
  have I {f : S → ℝ → ℝ} (c : Chan π f) : ∀ᵐ y ∂(π.prod g1), Integrable (fun z => f y.1 (√q * y.2 + √(1 - q) * z)) g1 := by
    have i0 := c.int
    rw [← mark_law hq.1 hq.2] at i0
    exact (i0.comp_measurable mm).prod_right_ae
  filter_upwards [I c1, I c2] with y i1 i2
  exact (integral_add (i1.const_mul (1 - θ)) (i2.const_mul θ)).trans (by rw [integral_const_mul, integral_const_mul]; rfl)

/-- The flag carries at most its own entropy. -/
theorem kl_mix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 < θ) (h1 : θ < 1) :
    (1 - θ) * klFun x + θ * klFun y ≤ klFun ((1 - θ) * x + θ * y) + (-(1 - θ) * Real.log (1 - θ) * x - θ * Real.log θ * y) := by
  have t0 : 0 < 1 - θ := by linarith
  set z := (1 - θ) * x + θ * y with hz
  have a1 : x * Real.log x ≤ x * (Real.log z - Real.log (1 - θ)) := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hx
      have h2 : 0 < (1 - θ) * x := by positivity
      have h3 : Real.log ((1 - θ) * x) ≤ Real.log z := Real.log_le_log h2 (by rw [hz]; linarith [mul_nonneg h0.le hy])
      rw [Real.log_mul t0.ne' h.ne'] at h3; linarith
  have a2 : y * Real.log y ≤ y * (Real.log z - Real.log θ) := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hy
      have h2 : 0 < θ * y := by positivity
      have h3 : Real.log (θ * y) ≤ Real.log z := Real.log_le_log h2 (by rw [hz]; linarith [mul_nonneg t0.le hx])
      rw [Real.log_mul h0.ne' h.ne'] at h3; linarith
  have b1 := mul_le_mul_of_nonneg_left a1 t0.le
  have b2 := mul_le_mul_of_nonneg_left a2 h0.le
  have e : z * Real.log z = (1 - θ) * x * Real.log z + θ * y * Real.log z := by rw [hz]; ring
  unfold klFun
  rw [e]; linarith

/-- Entropy of the flag. -/
def hb (θ : ℝ) : ℝ := -(1 - θ) * Real.log (1 - θ) - θ * Real.log θ

theorem gm_int (c1 : Chan π f1) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : Integrable (fun y : S × ℝ => gm (f1 y.1) q (√q * y.2)) (π.prod g1) ∧ ∫ y : S × ℝ, gm (f1 y.1) q (√q * y.2) ∂(π.prod g1) = 1 := by
  have := c1.prob
  have mm : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := by fun_prop
  have i0 := c1.int
  rw [← mark_law hq.1 hq.2] at i0
  have i1 := i0.comp_measurable mm
  refine ⟨i1.integral_prod_left, ?_⟩
  have e := (integral_prod _ i1).symm
  refine e.trans ?_
  have := integral_map (μ := (π.prod g1).prod g1) mm.aemeasurable i0.aestronglyMeasurable
  rw [mark_law hq.1 hq.2] at this
  exact this.symm.trans c1.one

/-- **The flag changes the entropy function by at most the entropy of the flag.** -/
theorem mx_psi (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 < θ) (h1 : θ < 1) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    |Psi (π.prod (bm θ)) (fg f1 f2) q - Psi π (mx θ f1 f2) q| ≤ hb θ := by
  have := c1.prob
  have t0 : 0 < 1 - θ := by linarith
  have c := mx_chan c1 c2 h0.le h1.le
  have k1 := c1.psi_int hq.1 hq.2
  have k2 := c2.psi_int hq.1 hq.2
  have k := c.psi_int hq.1 hq.2
  obtain ⟨j1, j1'⟩ := gm_int c1 hq
  obtain ⟨j2, j2'⟩ := gm_int c2 hq
  have g0 {f : S → ℝ → ℝ} (cf : Chan π f) (m : S) (u : ℝ) : 0 ≤ gm (f m) q u := integral_nonneg fun _ => cf.nn _ _
  rw [fg_psi c1 c2 h0.le h1.le hq, c.psi_eq hq.1 hq.2, c1.psi_eq hq.1 hq.2, c2.psi_eq hq.1 hq.2, ← integral_const_mul, ← integral_const_mul]
  have s1 := (k1.const_mul (1 - θ)).add (k2.const_mul θ)
  have e1 := integral_add (k1.const_mul (1 - θ)) (k2.const_mul θ)
  rw [← e1, abs_le]
  have lo : ∫ y : S × ℝ, klFun (gm (mx θ f1 f2 y.1) q (√q * y.2)) ∂(π.prod g1) ≤ ∫ y : S × ℝ, ((1 - θ) * klFun (gm (f1 y.1) q (√q * y.2)) + θ * klFun (gm (f2 y.1) q (√q * y.2))) ∂(π.prod g1) := by
    refine integral_mono_ae k s1 ((mx_gm (θ := θ) c1 c2 hq).mono fun y hy => ?_)
    simp only
    rw [hy]
    exact convexOn_klFun.2 (g0 c1 _ _) (g0 c2 _ _) t0.le h0.le (sub_add_cancel 1 θ)
  have r := ((j1.const_mul (-(1 - θ) * Real.log (1 - θ))).sub (j2.const_mul (θ * Real.log θ)))
  have hi : ∫ y : S × ℝ, ((1 - θ) * klFun (gm (f1 y.1) q (√q * y.2)) + θ * klFun (gm (f2 y.1) q (√q * y.2))) ∂(π.prod g1) ≤
      ∫ y : S × ℝ, (klFun (gm (mx θ f1 f2 y.1) q (√q * y.2)) + (-(1 - θ) * Real.log (1 - θ) * gm (f1 y.1) q (√q * y.2) - θ * Real.log θ * gm (f2 y.1) q (√q * y.2))) ∂(π.prod g1) := by
    refine integral_mono_ae s1 (k.add r) ((mx_gm (θ := θ) c1 c2 hq).mono fun y hy => ?_)
    simp only
    rw [hy]
    exact kl_mix (g0 c1 _ _) (g0 c2 _ _) h0 h1
  have e2 := integral_add k r
  have e3 := integral_sub (j1.const_mul (-(1 - θ) * Real.log (1 - θ))) (j2.const_mul (θ * Real.log θ))
  simp only [Pi.sub_apply] at e2
  rw [e2, e3, integral_const_mul, integral_const_mul, j1', j2', mul_one, mul_one] at hi
  have h2 : 0 ≤ hb θ := by
    have a := Real.log_nonpos t0.le (by linarith)
    have b := Real.log_nonpos h0.le h1.le
    unfold hb
    nlinarith [mul_nonneg t0.le (neg_nonneg.mpr a), mul_nonneg h0.le (neg_nonneg.mpr b)]
  constructor
  · linarith
  · unfold hb; linarith
end Full
