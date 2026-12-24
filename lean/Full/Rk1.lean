import Full.Mo3
/-! **The test error** as a function of the inner product of classifier and direction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {c c1 c2 x : ℝ}

/-- Law of the signed margin `G`. -/
def mlw (f : ℝ → ℝ) : Measure ℝ := g1.withDensity fun x => ENNReal.ofReal (f x)

/-- **The test error** `R(c) = P(c G + √(1 - c²) N ≤ 0)` with `N` standard normal and independent of `G`. -/
def risk (f : ℝ → ℝ) (c : ℝ) : ℝ := ((mlw f).prod g1).real {q | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0}

/-- Conditional error given `G = x`. -/
def qer (c x : ℝ) : ℝ := g1.real {z | c * x + √(1 - c ^ 2) * z ≤ 0}

theorem neg_mp : MeasurePreserving (fun x : ℝ => -x) g1 g1 := ⟨measurable_neg, by rw [g1, gaussianReal_map_neg, neg_zero]⟩

theorem g1_pt (a : ℝ) : g1 {a} = 0 := by
  have : NullSingletonClass g1 := by unfold g1; exact nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton a

theorem tie_null (hx : x ≠ 0) (hc : c ∈ Icc (-1:ℝ) 1) : g1 {z | c * x + √(1 - c ^ 2) * z = 0} = 0 := by
  have h0 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  rcases h0.eq_or_lt with h | h
  · have c0 : c ≠ 0 := by rintro rfl; norm_num at h
    have : {z : ℝ | c * x + √(1 - c ^ 2) * z = 0} = ∅ := by
      ext z; rw [← h]; simp [c0, hx]
    rw [this, measure_empty]
  · have s0 := Real.sqrt_pos.mpr h
    refine measure_mono_null (t := {-(c * x) / √(1 - c ^ 2)}) (fun z hz => ?_) (g1_pt _)
    have hz : c * x + √(1 - c ^ 2) * z = 0 := hz
    rw [mem_singleton_iff, eq_div_iff s0.ne']; linarith

theorem qer_neg (hx : x ≠ 0) (hc : c ∈ Icc (-1:ℝ) 1) : qer c (-x) = 1 - qer c x := by
  have m : MeasurableSet {z : ℝ | c * x + √(1 - c ^ 2) * z ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have m1 : MeasurableSet {z : ℝ | c * -x + √(1 - c ^ 2) * z ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  unfold qer
  rw [← probReal_compl_eq_one_sub m, measureReal_def, measureReal_def, ← neg_mp.measure_preimage m1.nullMeasurableSet]
  congr 1
  refine measure_congr ?_
  have t := tie_null hx hc
  have t : ∀ᵐ z ∂g1, ¬ (c * x + √(1 - c ^ 2) * z = 0) := by rw [ae_iff]; simpa using t
  filter_upwards [t] with z hz
  refine propext ?_
  change c * -x + √(1 - c ^ 2) * -z ≤ 0 ↔ ¬ (c * x + √(1 - c ^ 2) * z ≤ 0)
  constructor
  · intro a b; exact hz (le_antisymm b (by linarith))
  · intro a; have := not_le.mp a; linarith

theorem qer_lt (hx : 0 < x) (h1 : -1 ≤ c1) (h : c1 < c2) (h2 : c2 ≤ 1) : qer c2 x < qer c1 x := by
  have b2 : 0 ≤ 1 - c2 ^ 2 := by nlinarith
  have b1 : 0 ≤ 1 - c1 ^ 2 := by nlinarith
  have s1 := Real.sqrt_nonneg (1 - c1 ^ 2)
  have s2 := Real.sqrt_nonneg (1 - c2 ^ 2)
  have q1 := Real.sq_sqrt b1
  have q2 := Real.sq_sqrt b2
  -- the thresholds are ordered
  have key (hs : 0 < √(1 - c1 ^ 2) ∨ 0 < √(1 - c2 ^ 2)) : c1 * √(1 - c2 ^ 2) < c2 * √(1 - c1 ^ 2) := by
    by_contra hc
    have hc := not_lt.mp hc
    rcases le_total 0 c1 with p1 | p1
    · have p2 : 0 < c2 := p1.trans_lt h
      have a := pow_le_pow_left₀ (mul_nonneg p2.le s1) hc 2
      rw [mul_pow, mul_pow, q1, q2] at a
      nlinarith
    · rcases le_total 0 c2 with p2 | p2
      · have a1 : c1 * √(1 - c2 ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg p1 s2
        have a2 : 0 ≤ c2 * √(1 - c1 ^ 2) := mul_nonneg p2 s1
        have a3 : c1 * √(1 - c2 ^ 2) = 0 := by linarith
        have a4 : c2 * √(1 - c1 ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp a3 with e | e <;> rcases mul_eq_zero.mp a4 with e' | e'
        · linarith
        · rw [e'] at q1; nlinarith
        · rw [e] at q2; nlinarith
        · rw [e, e'] at hs; simp at hs
      · have a := pow_le_pow_left₀ (mul_nonneg (neg_nonneg.mpr p1) s2) (show -c1 * √(1 - c2 ^ 2) ≤ -c2 * √(1 - c1 ^ 2) by linarith) 2
        rw [mul_pow, mul_pow, q1, q2] at a
        nlinarith
  have m2 : MeasurableSet {z : ℝ | c2 * x + √(1 - c2 ^ 2) * z ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have sub : {z : ℝ | c2 * x + √(1 - c2 ^ 2) * z ≤ 0} ⊆ {z | c1 * x + √(1 - c1 ^ 2) * z ≤ 0} := by
    intro z hz
    have hz : c2 * x + √(1 - c2 ^ 2) * z ≤ 0 := hz
    change c1 * x + √(1 - c1 ^ 2) * z ≤ 0
    rcases s2.eq_or_lt with e | e
    · rw [← e] at hz q2
      have : c2 ≤ 0 := by nlinarith
      nlinarith
    · have a1 := mul_le_mul_of_nonneg_left hz s1
      have a2 := mul_lt_mul_of_pos_right (key (Or.inr e)) hx
      have : √(1 - c2 ^ 2) * (c1 * x + √(1 - c1 ^ 2) * z) ≤ 0 := by nlinarith
      exact nonpos_of_mul_nonpos_right this e
  -- an interval of points in the difference
  have dif : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ {z | c1 * x + √(1 - c1 ^ 2) * z ≤ 0} \ {z : ℝ | c2 * x + √(1 - c2 ^ 2) * z ≤ 0} := by
    rcases s1.eq_or_lt with e | e
    · have c1e : c1 = -1 := by
        rw [← e] at q1
        have : (c1 - 1) * (c1 + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · linarith
      rcases s2.eq_or_lt with e' | e'
      · refine ⟨0, 1, one_pos, fun z _ => ⟨?_, ?_⟩⟩
        · change c1 * x + √(1 - c1 ^ 2) * z ≤ 0; rw [← e, c1e]; linarith
        · change ¬ (c2 * x + √(1 - c2 ^ 2) * z ≤ 0)
          rw [← e'] at q2 ⊢
          have : 0 < c2 := by nlinarith
          have := mul_pos this hx
          rw [zero_mul, add_zero]; exact not_le.mpr this
      · refine ⟨-(c2 * x) / √(1 - c2 ^ 2), -(c2 * x) / √(1 - c2 ^ 2) + 1, by linarith, fun z hz => ⟨?_, ?_⟩⟩
        · change c1 * x + √(1 - c1 ^ 2) * z ≤ 0; rw [← e, c1e]; linarith
        · change ¬ (c2 * x + √(1 - c2 ^ 2) * z ≤ 0)
          have := hz.1
          rw [div_lt_iff₀ e'] at this
          exact not_le.mpr (by linarith)
    · rcases s2.eq_or_lt with e' | e'
      · refine ⟨-(c1 * x) / √(1 - c1 ^ 2) - 1, -(c1 * x) / √(1 - c1 ^ 2), by linarith, fun z hz => ⟨?_, ?_⟩⟩
        · have := hz.2
          rw [lt_div_iff₀ e] at this
          change c1 * x + √(1 - c1 ^ 2) * z ≤ 0; linarith
        · change ¬ (c2 * x + √(1 - c2 ^ 2) * z ≤ 0)
          have key := key (Or.inl e)
          rw [← e'] at key ⊢
          have : 0 < c2 := by
            by_contra hc
            have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) s1
            linarith
          have := mul_pos this hx
          rw [zero_mul, add_zero]; exact not_le.mpr this
      · refine ⟨-(c2 * x) / √(1 - c2 ^ 2), -(c1 * x) / √(1 - c1 ^ 2), ?_, fun z hz => ⟨?_, ?_⟩⟩
        · rw [div_lt_div_iff₀ e' e]
          have := mul_lt_mul_of_pos_right (key (Or.inl e)) hx; linarith
        · have := hz.2
          rw [lt_div_iff₀ e] at this
          change c1 * x + √(1 - c1 ^ 2) * z ≤ 0; linarith
        · have := hz.1
          rw [div_lt_iff₀ e'] at this
          change ¬ (c2 * x + √(1 - c2 ^ 2) * z ≤ 0)
          exact not_le.mpr (by linarith)
  obtain ⟨a, b, hab, hd⟩ := dif
  have pos : 0 < g1.real ({z | c1 * x + √(1 - c1 ^ 2) * z ≤ 0} \ {z : ℝ | c2 * x + √(1 - c2 ^ 2) * z ≤ 0}) := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null hd h0)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  rw [measureReal_sdiff sub m2] at pos
  unfold qer; linarith

/-- For opposite values of the margin the conditional errors change in opposite directions. -/
theorem qer_mono (hx : x ≠ 0) (h1 : -1 ≤ c1) (h : c1 < c2) (h2 : c2 ≤ 1) : 0 < x ∧ qer c2 x < qer c1 x ∨ x < 0 ∧ qer c1 x < qer c2 x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · right
    have a := qer_lt (neg_pos.mpr hx) h1 h h2
    rw [qer_neg hx.ne ⟨h1, by linarith⟩, qer_neg hx.ne ⟨by linarith, h2⟩] at a
    exact ⟨hx, by linarith⟩
  · exact Or.inl ⟨hx, qer_lt hx h1 h h2⟩

theorem qer_meas (c : ℝ) : Measurable (qer c) := by
  have m : MeasurableSet {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  exact (measurable_measure_prodMk_left m).ennreal_toReal

theorem qer_bd (c x : ℝ) : 0 ≤ qer c x ∧ qer c x ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩

namespace Cls
variable (C : Cls f)
include C

theorem mlw_prob : IsProbabilityMeasure (mlw f) := by
  refine ⟨?_⟩
  rw [mlw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal C.int0 (Eventually.of_forall C.nn), C.one, ENNReal.ofReal_one]

theorem mlw_int (F : ℝ → ℝ) : ∫ x, F x ∂(mlw f) = ∫ x, f x * F x ∂g1 := by
  rw [mlw, integral_withDensity_eq_integral_toReal_smul C.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (C.nn _)])

theorem risk_int (c : ℝ) : risk f c = ∫ x, f x * qer c x ∂g1 := by
  have := C.mlw_prob
  have m : MeasurableSet {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  rw [← C.mlw_int, risk, measureReal_def, Measure.prod_apply m, ← integral_toReal (measurable_measure_prodMk_left m).aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

theorem fq_int (c : ℝ) : Integrable (fun x => f x * qer c x) g1 := by
  refine C.int0.mono (C.meas.mul (qer_meas c)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (qer_bd c x).1]; exact (qer_bd c x).2

/-- **The test error is strictly decreasing.** -/
theorem risk_lt (h1 : -1 ≤ c1) (h : c1 < c2) (h2 : c2 ≤ 1) : risk f c2 < risk f c1 := by
  have m1 : ∀ c, ∫ x, f (-x) * qer c (-x) ∂g1 = risk f c := fun c => by
    rw [C.risk_int]
    have := integral_map (μ := g1) neg_mp.measurable.aemeasurable (f := fun x => f x * qer c x) (C.meas.mul (qer_meas c)).aestronglyMeasurable
    rw [neg_mp.map_eq] at this; exact this.symm
  have i1 : ∀ c, Integrable (fun x => f (-x) * qer c (-x)) g1 := fun c => neg_mp.integrable_comp (C.meas.mul (qer_meas c)).aestronglyMeasurable |>.mpr (C.fq_int c)
  have ne0 : ∀ᵐ x ∂g1, x ≠ 0 := by rw [ae_iff]; simpa using g1_pt 0
  let D : ℝ → ℝ := fun x => (f x * qer c1 x + f (-x) * qer c1 (-x)) - (f x * qer c2 x + f (-x) * qer c2 (-x))
  have iD : Integrable D g1 := ((C.fq_int c1).add (i1 c1)).sub ((C.fq_int c2).add (i1 c2))
  have eD : ∫ x, D x ∂g1 = 2 * (risk f c1 - risk f c2) := by
    have a : ∀ c, ∫ x, (f x * qer c x + f (-x) * qer c (-x)) ∂g1 = 2 * risk f c := fun c => by
      rw [integral_add (C.fq_int c) (i1 c), m1, ← C.risk_int]; ring
    have b : ∀ c, Integrable (fun x => f x * qer c x + f (-x) * qer c (-x)) g1 := fun c => (C.fq_int c).add (i1 c)
    rw [show ∫ x, D x ∂g1 = _ from integral_sub (b c1) (b c2), a, a]; ring
  have fD : ∀ᵐ x ∂g1, D x = (f x - f (-x)) * (qer c1 x - qer c2 x) := by
    filter_upwards [ne0] with x hx
    simp only [D]
    rw [qer_neg hx ⟨h1, by linarith⟩, qer_neg hx ⟨by linarith, h2⟩]; ring
  have nn : ∀ᵐ x ∂g1, 0 ≤ D x := by
    filter_upwards [ne0, fD] with x hx e
    rw [e]
    rcases qer_mono hx h1 h h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_nonneg (sub_nonneg.mpr (C.mono (by linarith))) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (C.mono (by linarith))) (by linarith)
  have pos : 0 < ∫ x, D x ∂g1 := by
    refine (integral_pos_iff_support_of_nonneg_ae nn iD).mpr ?_
    obtain ⟨a, b, hab⟩ := C.nc
    wlog hl : a ≤ b generalizing a b
    · exact this b a (Ne.symm hab) (le_of_not_ge hl)
    have fab : f a < f b := lt_of_le_of_ne (C.mono hl) hab
    have sub : ∀ᵐ x ∂g1, x ∈ Ioi (max |a| |b|) → x ∈ Function.support D := by
      filter_upwards [ne0, fD] with x hx e hm
      have hm : max |a| |b| < x := hm
      have h3 : f (-x) ≤ f a := C.mono (by linarith [neg_abs_le a, le_max_left |a| |b|])
      have h4 : f b ≤ f x := C.mono (by linarith [le_abs_self b, le_max_right |a| |b|])
      have x0 : 0 < x := lt_of_le_of_lt (le_max_of_le_left (abs_nonneg _)) hm
      rcases qer_mono hx h1 h h2 with ⟨_, b'⟩ | ⟨a', _⟩
      · rw [Function.mem_support, e]; exact (mul_pos (by linarith) (by linarith)).ne'
      · linarith
    exact lt_of_lt_of_le (g1_Ioi _) (measure_mono_ae sub)
  linarith

theorem tie2 (c : ℝ) : ((mlw f).prod g1) {q | c * q.1 + √(1 - c ^ 2) * q.2 = 0} = 0 := by
  have := C.mlw_prob
  have ac : mlw f ≪ g1 := withDensity_absolutelyContinuous _ _
  have m : MeasurableSet {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 = 0} := measurableSet_eq_fun (by fun_prop) measurable_const
  by_cases c0 : c = 0
  · subst c0
    refine measure_mono_null (t := univ ×ˢ {0}) (fun q hq => ?_) (by rw [Measure.prod_prod, g1_pt, mul_zero])
    have hq : 0 * q.1 + √(1 - 0 ^ 2) * q.2 = 0 := hq
    simp at hq
    exact ⟨mem_univ _, hq⟩
  · rw [Measure.prod_apply_symm m]
    have : ∀ y : ℝ, mlw f ((fun x => (x, y)) ⁻¹' {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 = 0}) = 0 := fun y => by
      refine measure_mono_null (t := {-(√(1 - c ^ 2) * y) / c}) (fun x hx => ?_) (ac (g1_pt _))
      have hx : c * x + √(1 - c ^ 2) * y = 0 := hx
      rw [mem_singleton_iff, eq_div_iff c0]; linarith
    rw [lintegral_congr this, lintegral_zero]

/-- **The test error is continuous**, also at the endpoints. -/
theorem risk_cont : Continuous (risk f) := by
  have := C.mlw_prob
  have m (c : ℝ) : MeasurableSet {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have e : risk f = fun c => ∫ q, {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0}.indicator (fun _ => (1:ℝ)) q ∂((mlw f).prod g1) := by
    funext c; rw [integral_indicator (m c)]; simp [risk]
  rw [e]
  refine continuous_iff_continuousAt.mpr fun c0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => 1) (Eventually.of_forall fun c => ((measurable_const (a := (1:ℝ))).indicator (m c)).aestronglyMeasurable) (Eventually.of_forall fun c => Eventually.of_forall fun q => ?_) (integrable_const _) ?_
  · by_cases h : q ∈ {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0}
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  · have t : ∀ᵐ q ∂((mlw f).prod g1), ¬ (c0 * q.1 + √(1 - c0 ^ 2) * q.2 = 0) := by rw [ae_iff]; simpa using C.tie2 c0
    filter_upwards [t] with q hq
    have cc : Continuous fun c : ℝ => c * q.1 + √(1 - c ^ 2) * q.2 := by fun_prop
    rcases lt_or_gt_of_ne hq with h | h
    · refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [cc.continuousAt.eventually (gt_mem_nhds h)] with c hc
      exact (indicator_of_mem (show q ∈ {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} from hc.le) (fun _ => (1:ℝ))).symm
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [cc.continuousAt.eventually (lt_mem_nhds h)] with c hc
      exact (indicator_of_notMem (show q ∉ {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} from not_le.mpr hc) (fun _ => (1:ℝ))).symm

/-- **The formula of the paper**: `R(c) = E Φ(-c G / √(1 - c²))` for `|c| < 1`, where `Φ(a) = P(N ≤ a)`. -/
theorem risk_phi (h1 : -1 < c) (h2 : c < 1) : risk f c = ∫ x, g1.real (Iic (-(c * x) / √(1 - c ^ 2))) ∂(mlw f) := by
  have s0 : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [C.risk_int, C.mlw_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [qer]
  congr 2
  ext z
  change c * x + √(1 - c ^ 2) * z ≤ 0 ↔ z ≤ -(c * x) / √(1 - c ^ 2)
  rw [le_div_iff₀ s0]
  constructor <;> intro h <;> linarith
end Cls
end Full
