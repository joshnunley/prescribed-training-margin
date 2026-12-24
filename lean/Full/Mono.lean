import Full.Scalar
/-! The increasing map between two laws with positive density on the line, and the transport inequality for the Gaussian law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- A continuous positive probability density on the line. -/
structure Pd (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ x, 0 < p x
  one : ∫ x, p x = 1

/-- Distribution function of a density. -/
def cd (p : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in Iic y, p t
/-- Its inverse. -/
def iv (p : ℝ → ℝ) : ℝ → ℝ := Function.invFun (cd p)
/-- The law. -/
def mp (p : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (p x)
/-- The increasing map from the law of `p` to the law of `q`. -/
def tm (p q : ℝ → ℝ) (x : ℝ) : ℝ := iv q (cd p x)

namespace Pd
variable {p q : ℝ → ℝ} (h : Pd p) (h' : Pd q)
include h

theorem int : Integrable p := by
  by_contra h'
  have := h.one
  rw [integral_undef h'] at this; exact zero_ne_one this

theorem deriv (y : ℝ) : HasDerivAt (cd p) (p y) y := by
  have e : cd p = fun z => cd p y + ∫ t in y..z, p t := by
    funext z
    rw [← intervalIntegral.integral_Iic_sub_Iic h.int.integrableOn h.int.integrableOn]; unfold cd; ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable y y) (h.cont.stronglyMeasurableAtFilter _ _)
    h.cont.continuousAt).const_add (cd p y)

theorem ccont : Continuous (cd p) := continuous_iff_continuousAt.mpr fun y => (h.deriv y).continuousAt

theorem mono : StrictMono (cd p) := strictMono_of_deriv_pos fun x => by rw [(h.deriv x).deriv]; exact h.pos x

theorem top : Tendsto (cd p) atTop (𝓝 1) := by
  have := (aecover_Iic (μ := volume) (tendsto_id (x := (atTop : Filter ℝ)))).integral_tendsto_of_countably_generated h.int
  rwa [h.one] at this

theorem bot : Tendsto (cd p) atBot (𝓝 0) := by
  have h1 := (aecover_Ioi (μ := volume) (tendsto_id (x := (atBot : Filter ℝ)))).integral_tendsto_of_countably_generated h.int
  rw [h.one] at h1
  have e (y : ℝ) : cd p y = 1 - ∫ t in Ioi y, p t := by
    have := integral_add_compl (measurableSet_Iic (a := y)) h.int
    rw [compl_Iic, h.one] at this; unfold cd; linarith
  have h2 := h1.const_sub 1
  rw [sub_self] at h2
  exact h2.congr fun y => (e y).symm

theorem range (y : ℝ) : cd p y ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_lt (integral_nonneg fun t => (h.pos t).le) (h.mono (sub_one_lt y)), (h.mono (lt_add_one y)).trans_le ?_⟩
  rw [← h.one]
  exact setIntegral_le_integral h.int (Eventually.of_forall fun t => (h.pos t).le)

theorem surj {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ∃ y, cd p y = u :=
  mem_range_of_exists_le_of_exists_ge h.ccont ((h.bot.eventually (gt_mem_nhds hu.1)).exists.imp fun _ => le_of_lt)
    ((h.top.eventually (lt_mem_nhds hu.2)).exists.imp fun _ => le_of_lt)

theorem cd_iv {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : cd p (iv p u) = u := Function.invFun_eq (h.surj hu)

theorem iv_cd (y : ℝ) : iv p (cd p y) = y := Function.leftInverse_invFun h.mono.injective y

theorem iv_mono : StrictMonoOn (iv p) (Ioo 0 1) := fun u hu v hv huv => by
  rw [← h.mono.lt_iff_lt, h.cd_iv hu, h.cd_iv hv]; exact huv

theorem iv_cont {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : ContinuousAt (iv p) u := by
  refine h.iv_mono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hu.1 hu.2) ?_
  have : iv p '' Ioo 0 1 = univ := eq_univ_of_forall fun y => ⟨cd p y, h.range y, h.iv_cd y⟩
  rw [this]; exact univ_mem

theorem iv_deriv {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : HasDerivAt (iv p) (p (iv p u))⁻¹ u :=
  HasDerivAt.of_local_left_inverse (h.iv_cont hu) (h.deriv _) (h.pos _).ne'
    (eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun _ hv => h.cd_iv hv)

theorem iv_meas : Measurable (iv p) := by
  refine measurable_of_Iic fun c => ?_
  have e : iv p ⁻¹' Iic c = (Ioo 0 1 ∩ Iic (cd p c)) ∪ ((Ioo 0 1)ᶜ ∩ {_u | Classical.choice (inferInstance : Nonempty ℝ) ≤ c}) := by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · have h1 : iv p u ≤ c ↔ u ≤ cd p c := by rw [← h.mono.le_iff_le, h.cd_iv hu]
      simp only [mem_preimage, mem_Iic, h1, mem_union, mem_inter_iff, hu, true_and, mem_compl_iff, not_true_eq_false, false_and, or_false]
    · have h1 : iv p u = Classical.choice (inferInstance : Nonempty ℝ) :=
        Function.invFun_neg fun ⟨a, ha⟩ => hu (ha ▸ h.range a)
      simp only [mem_preimage, mem_Iic, h1, mem_union, mem_inter_iff, hu, false_and, mem_compl_iff, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
  rw [e]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

theorem mp_Iic (y : ℝ) : mp p (Iic y) = ENNReal.ofReal (cd p y) := by
  rw [mp, withDensity_apply _ measurableSet_Iic, cd, ofReal_integral_eq_lintegral_ofReal h.int.integrableOn (Eventually.of_forall fun t => (h.pos t).le)]

theorem mp_prob : IsProbabilityMeasure (mp p) := ⟨by
  rw [mp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h.int
    (Eventually.of_forall fun t => (h.pos t).le), h.one, ENNReal.ofReal_one]⟩

include h'
theorem tm_inv (x : ℝ) : tm q p (tm p q x) = x := by
  unfold tm; rw [h'.cd_iv (h.range x), h.iv_cd]

theorem tm_mono : StrictMono (tm p q) := fun _ _ hxy => h'.iv_mono (h.range _) (h.range _) (h.mono hxy)

theorem tm_deriv (x : ℝ) : HasDerivAt (tm p q) (p x / q (tm p q x)) x := by
  have := (h'.iv_deriv (h.range x)).comp x (h.deriv x)
  rw [div_eq_inv_mul]; exact this

theorem tm_cont : Continuous (tm p q) := continuous_iff_continuousAt.mpr fun x => (h.tm_deriv h' x).continuousAt

theorem tm_law : (mp p).map (tm p q) = mp q := by
  have := h.mp_prob
  have := h'.mp_prob
  have m := (h.tm_cont h').measurable
  have := Measure.isProbabilityMeasure_map (μ := mp p) m.aemeasurable
  refine Measure.ext_of_Iic _ _ fun c => ?_
  have e : tm p q ⁻¹' Iic c = Iic (tm q p c) := by
    ext x
    change tm p q x ≤ c ↔ x ≤ tm q p c
    rw [← (h'.tm_mono h).le_iff_le, h.tm_inv h']
  rw [Measure.map_apply m measurableSet_Iic, e, h.mp_Iic, h'.mp_Iic, tm, h.cd_iv (h'.range c)]

end Pd

/-- An integrable function is small at some far away pair of opposite points. -/
theorem far {g : ℝ → ℝ} (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) (R₀ : ℝ) : ∃ R, R₀ ≤ R ∧ g R + g (-R) ≤ ε := by
  by_contra! hc
  have i : Integrable fun x => g x + g (-x) := hg.fun_add hg.comp_neg
  have : IntegrableOn (fun _ : ℝ => ε) (Ici R₀) := by
    refine Integrable.mono' i.integrableOn aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ici).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg hε.le]; exact (hc x hx).le
  rw [integrableOn_const_iff] at this
  rcases this with h | h
  · exact hε.ne' (by simpa using h)
  · simp at h

end Full
