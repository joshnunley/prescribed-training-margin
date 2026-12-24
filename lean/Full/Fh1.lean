import Full.Fg2
import Full.Exs2
import Full.Exs3
/-! **A decreasing curve gives a unique maximizer and condition (24)**, with the Gaussian classes as the first example. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {s p u r μ : ℝ}

/-- **Uniqueness at every ratio** when `(1 - s) I(s) / s` decreases strictly. No differentiation of the entropy is needed: the first-order condition holds at all but countably many ratios and the
maximizers are ordered. -/
theorem Gdec.uni (C : Cls f) (G : Gdec f) (hr : 0 < r) : ∃ p, Uni (Psi dU (U1 f)) r p := by
  have ch := C.marg.chan
  set Ψ := Psi dU (U1 f) with hΨ
  have e (r q : ℝ) : Jp Ψ r 0 q = Ψ q + r * TrainingMargin.Information.slope q := by unfold Jp TrainingMargin.Information.slope; ring
  have opt {r p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) (hm : IsMaxOn (Jp Ψ r 0) (Ico 0 1) p) : TrainingMargin.Information.optimal Ψ r p := ⟨hp, fun x hx => by rw [← e, ← e]; exact hm hx⟩
  have dn := (unique_ratio ch).dense_compl ℝ
  have good {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) : ∃ t, x < t ∧ t < y ∧ ∃ q, Uni Ψ t q := by
    obtain ⟨t, h1, h2, h3⟩ := dn.exists_between hy
    refine ⟨t, h2, h3, ?_⟩
    by_contra hn
    exact h1 ⟨hx.trans_lt h2, hn⟩
  have two {a b : ℝ} (oa : TrainingMargin.Information.optimal Ψ r a) (ob : TrainingMargin.Information.optimal Ψ r b) (hab : a < b) : False := by
    have b1 := ob.1.2
    have a0 : 0 < a := by
      obtain ⟨t, t1, -, q, hq⟩ := good hr.le (show r < r + 1 by linarith)
      exact (C.p_pos (hr.trans t1) hq).trans_le (TrainingMargin.Information.ordered t1 oa (opt hq.mem hq.max))
    have ma : a ∈ Ioo (0:ℝ) 1 := ⟨a0, hab.trans b1⟩
    have mb : b ∈ Ioo (0:ℝ) 1 := ⟨a0.trans hab, b1⟩
    have g1 : (1 - a) * Isd f a / a ≤ r := by
      refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      obtain ⟨t, t1, t2, q, hq⟩ := good hr.le hy
      have h1 := TrainingMargin.Information.ordered t1 oa (opt hq.mem hq.max)
      have h2 := G.antitoneOn ⟨C.p_pos (hr.trans t1) hq, hq.mem.2⟩ ma h1
      simp only [foc C (hr.trans t1) hq] at h2
      exact h2.trans t2.le
    have g2 : r ≤ (1 - b) * Isd f b / b := by
      refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
      obtain ⟨t, t1, t2, q, hq⟩ := good (le_max_right y 0) (max_lt hy hr)
      have t0 : 0 < t := (le_max_right y 0).trans_lt t1
      have h1 := TrainingMargin.Information.ordered t2 (opt hq.mem hq.max) ob
      have h2 := G.antitoneOn mb ⟨C.p_pos t0 hq, hq.mem.2⟩ h1
      simp only [foc C t0 hq] at h2
      exact ((le_max_left y 0).trans t1.le).trans h2
    have := G ma mb hab
    simp only at this
    linarith
  obtain ⟨p, hp, hm⟩ := jp_max ch.psi_cont ch.psi_mono hr le_rfl
  refine ⟨p, hp, fun q hq ne => ?_⟩
  by_contra hc
  push Not at hc
  have oq := opt hq fun x hx => (hm hx).trans hc
  rcases lt_or_gt_of_ne ne with a | a
  · exact two oq (opt hp hm) a
  · exact two (opt hp hm) oq a

/-- **Unique maximizer and condition (24) for all positive `u`.** -/
theorem Gdec.all (C : Cls f) (G : Gdec f) (hu : 0 < u) : ∃ p, Pmax f u p ∧ Easy f u p := by
  obtain ⟨p, hp⟩ := G.uni C (show 0 < u ^ 2 by positivity)
  have h : Pmax f u p := ⟨hp.mem, fun q hq ne => by have := hp.lt q hq ne; unfold Jp at this; simpa using this⟩
  exact ⟨p, h, G.easy C hu h⟩

/-- `I(s)` as an integral against the density of `B_s`. -/
theorem Isd_dns (C : Cls f) (s0 : 0 < s) (s1 : s < 1) : Isd f s = (∫ b, hsd f s b * fsd f s b ^ 2 ∂g1) / s := by
  have := C.mlw_prob
  have ch := C.marg.chan
  have := mark_prob ch
  have mr : Measurable (fsd f s) := by
    have := Measure.isProbabilityMeasure_map (μ := mlw f) (f := fun x => √s * x) (by fun_prop)
    have h : Measurable (phs (mlw f) √s) := (msc_cont (M := (mlw f).map fun x => √s * x) (by rw [Real.sq_sqrt s0.le]; linarith)).measurable
    rwa [show fsd f s = phs (mlw f) √s from funext fun b => fsd_eq C s0.le s1 b]
  have m2 : Measurable fun q : Unit × ℝ => fsd f s q.2 ^ 2 := (mr.comp measurable_snd).pow_const 2
  have ms : Measurable fun q : Unit × ℝ => ENNReal.ofReal (sm (U1 f) s q.1 q.2) := (sm_meas' ch.meas s).ennreal_ofReal
  have mk : MeasurePreserving (fun ω : (Unit × ℝ) × ℝ => (ω.1.2, ω.2)) (scl dU (U1 f)) ((mlw f).prod g1) :=
    MeasurePreserving.prod (⟨measurable_snd, C.mark_mlw⟩ : MeasurePreserving (Prod.snd : Unit × ℝ → ℝ) (markLaw dU (U1 f)) (mlw f)) (MeasurePreserving.id g1)
  have m3 : Measurable fun q : ℝ × ℝ => fsd f s (√s * q.1 + √(1 - s) * q.2) ^ 2 := (mr.comp (by fun_prop)).pow_const 2
  rw [Isd, if_neg s0.ne', ← mk.map_eq, integral_map mk.measurable.aemeasurable (by rw [mk.map_eq]; exact m3.aestronglyMeasurable)]
  congr 1
  have h1 : ∫ q, fsd f s q.2 ^ 2 ∂(lw dU (U1 f) s) = ∫ ω : (Unit × ℝ) × ℝ, fsd f s (√s * ω.1.2 + √(1 - s) * ω.2) ^ 2 ∂(scl dU (U1 f)) := by
    rw [← mbo_law ch s0.le s1.le, integral_map (mbo_meas s).aemeasurable m2.aestronglyMeasurable]; rfl
  rw [← h1, lw, integral_withDensity_eq_integral_toReal_smul ms (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have m4 : Measurable fun q : Unit × ℝ => (ENNReal.ofReal (sm (U1 f) s q.1 q.2)).toReal • fsd f s q.2 ^ 2 := ms.ennreal_toReal.smul m2
  rw [u_int m4]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (sm_nn ch.nn _ _ _)]; rfl

/-! ### Gaussian classes -/

theorem hsd_locf (s1 : s ≤ 1) (b : ℝ) : hsd (locf μ) s b = Real.exp (μ * √s * b - s * μ ^ 2 / 2) := by
  have h := g1_exp (μ * √(1 - s))
  have e (z : ℝ) : locf μ (√s * b + √(1 - s) * z) = Real.exp (μ * √s * b - μ ^ 2 / 2) * Real.exp (μ * √(1 - s) * z) := by
    unfold locf; rw [← Real.exp_add]; congr 1; ring
  unfold hsd
  simp only [e]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1
  rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

/-- `I(s) = μ²` for two Gaussian classes. -/
theorem Isd_locf (hμ : 0 < μ) (s0 : 0 < s) (s1 : s < 1) : Isd (locf μ) s = μ ^ 2 := by
  have C := locf_cls hμ
  have h (b : ℝ) : fsd (locf μ) s b = μ * √s := by
    have e : (fun b => Real.log (hsd (locf μ) s b)) = fun b => μ * √s * b - s * μ ^ 2 / 2 := by funext b; rw [hsd_locf s1.le, Real.log_exp]
    rw [fsd, e]
    have d := ((hasDerivAt_id' b).const_mul (μ * √s)).sub_const (s * μ ^ 2 / 2)
    rw [d.deriv, mul_one]
  have := C.mlw_prob
  rw [Isd, if_neg s0.ne']
  simp only [h, integral_const, probReal_univ, one_smul]
  rw [mul_pow, Real.sq_sqrt s0.le]; field_simp

theorem locf_dec (hμ : 0 < μ) : Gdec (locf μ) := by
  intro s hs t ht hst
  simp only
  rw [Isd_locf hμ hs.1 hs.2, Isd_locf hμ ht.1 ht.2, div_lt_div_iff₀ ht.1 hs.1]
  have := hs.1
  have : 0 < μ ^ 2 * (t - s) := mul_pos (by positivity) (by linarith)
  nlinarith

/-- **The Gaussian location model**: the maximizer is `μ² / (μ² + u²)`. -/
theorem locf_p (hμ : 0 < μ) (hu : 0 < u) (hp : Pmax (locf μ) u p) : p = μ ^ 2 / (μ ^ 2 + u ^ 2) := by
  have C := locf_cls hμ
  have H := (C.pmx hu hp).uni
  have hr : 0 < u ^ 2 := by positivity
  have p0 := C.p_pos hr H
  have h := foc C hr H
  rw [Isd_locf hμ p0 H.mem.2, div_eq_iff p0.ne'] at h
  rw [eq_div_iff (by positivity)]; linarith
end Full
