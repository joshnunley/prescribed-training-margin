import Full.Fluct
/-! Experiments that agree up to a measure preserving map, rotations, and the fluctuation of the
log likelihood after several rows and a side observation. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Ex
variable {e e' e'' : Ex E} {ρ : Measure E}

/-- The second experiment is a function of the first, with the same likelihood ratios. -/
def Iso (e e' : Ex E) : Prop := ∃ T : e.Ω → e'.Ω, MeasurePreserving T e.P e'.P ∧ ∀ ω v, e'.L (T ω) v = e.L ω v

theorem Iso.refl (e : Ex E) : Iso e e := ⟨id, MeasurePreserving.id _, fun _ _ => rfl⟩

theorem Iso.trans (h : Iso e e') (h' : Iso e' e'') : Iso e e'' := by
  obtain ⟨T, hT, h1⟩ := h
  obtain ⟨T', hT', h2⟩ := h'
  exact ⟨T' ∘ T, hT'.comp hT, fun ω v => (h2 _ _).trans (h1 _ _)⟩

theorem Iso.left (a : Ex E) (h : Iso e e') : Iso (a.mul e) (a.mul e') := by
  obtain ⟨T, hT, h1⟩ := h
  refine ⟨Prod.map id T, (MeasurePreserving.id _).prod hT, fun ω v => ?_⟩
  exact congrArg (a.L ω.1 v * ·) (h1 ω.2 v)

theorem Iso.right (a : Ex E) (h : Iso e e') : Iso (e.mul a) (e'.mul a) := by
  obtain ⟨T, hT, h1⟩ := h
  refine ⟨Prod.map T id, hT.prod (MeasurePreserving.id _), fun ω v => ?_⟩
  exact congrArg (· * a.L ω.2 v) (h1 ω.1 v)

theorem Iso.assoc (a b c : Ex E) : Iso ((a.mul b).mul c) (a.mul (b.mul c)) :=
  ⟨MeasurableEquiv.prodAssoc, measurePreserving_prodAssoc a.P b.P c.P, fun ω v => (mul_assoc (a.L ω.1.1 v) (b.L ω.1.2 v) (c.L ω.2 v)).symm⟩

theorem Iso.assoc' (a b c : Ex E) : Iso (a.mul (b.mul c)) ((a.mul b).mul c) :=
  ⟨MeasurableEquiv.prodAssoc.symm, (measurePreserving_prodAssoc a.P b.P c.P).symm _, fun ω v => mul_assoc (a.L ω.1 v) (b.L ω.2.1 v) (c.L ω.2.2 v)⟩

theorem Iso.unit (a : Ex E) : Iso ((un E).mul a) a :=
  ⟨Prod.snd, measurePreserving_snd, fun ω v => (one_mul (a.L ω.2 v)).symm⟩

theorem Iso.avg (h : Iso e e') (hρ : Sph ρ) {F : ℝ → ℝ} {G : Measure E → ℝ} (hF : Measurable F) (hG : Obs G) :
    ∫ ω, F (e.ev ρ ω) * G (e.po ρ ω) ∂e.P = ∫ ω, F (e'.ev ρ ω) * G (e'.po ρ ω) ∂e'.P := by
  have := hρ.prob
  obtain ⟨T, hT, h1⟩ := h
  have e1 (ω : e.Ω) : e'.ev ρ (T ω) = e.ev ρ ω := by unfold ev; simp_rw [h1]
  have e2 (ω : e.Ω) : e'.po ρ (T ω) = e.po ρ ω := by unfold po; simp_rw [e1, h1]
  have hm : Measurable fun ω => F (e'.ev ρ ω) * G (e'.po ρ ω) := (hF.comp (e'.ev_meas ρ)).mul (e'.av_meas hρ hG)
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [e1, e2]

theorem Iso.av (h : Iso e e') (hρ : Sph ρ) {G : Measure E → ℝ} (hG : Obs G) : e.av G ρ = e'.av G ρ :=
  h.avg hρ measurable_id hG

theorem Iso.inf (h : Iso e e') (hρ : Sph ρ) : e.inf ρ = e'.inf ρ := by
  have := h.avg hρ measurable_klFun (Obs.const 1)
  simpa [Ex.inf] using this

/-- Mean distance of the log likelihood from `M`. -/
def fl (e : Ex E) (ρ : Measure E) (M : ℝ) : ℝ := ∫ ω, e.ev ρ ω * |Real.log (e.ev ρ ω) - M| ∂e.P

theorem Iso.fl (h : Iso e e') (hρ : Sph ρ) (M : ℝ) : e.fl ρ M = e'.fl ρ M := by
  have := h.avg hρ (F := fun x => x * |Real.log x - M|) (by fun_prop) (Obs.const 1)
  simpa [Ex.fl] using this

/-- Rotations of the direction are absorbed by the data. -/
def Eqv (e : Ex E) : Prop := ∀ R : E ≃ₗᵢ[ℝ] E, ∃ T : e.Ω → e.Ω, MeasurePreserving T e.P e.P ∧ ∀ ω v, e.L (T ω) (R v) = e.L ω v

theorem Eqv.mul (h : Eqv e) (h' : Eqv e') : Eqv (e.mul e') := fun R => by
  obtain ⟨T, hT, h1⟩ := h R
  obtain ⟨T', hT', h2⟩ := h' R
  refine ⟨Prod.map T T', hT.prod hT', fun ω v => ?_⟩
  exact congrArg₂ (· * ·) (h1 ω.1 v) (h2 ω.2 v)

/-- Invariance of a law under rotations. -/
def Rot (ρ : Measure E) : Prop := ∀ R : E ≃ₗᵢ[ℝ] E, ρ.map R = ρ

theorem rot_to {v w : E} (h : ‖v‖ = ‖w‖) : ∃ R : E ≃ₗᵢ[ℝ] E, R v = w :=
  ⟨(ℝ ∙ (v - w))ᗮ.reflection, Submodule.reflection_sub h⟩

theorem Eqv.mean (h : Eqv e) (hρ : Sph ρ) (hr : Rot ρ) {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ ω, Real.log (e.ev ρ ω) ∂(e.tr v) = ∫ ω, Real.log (e.ev ρ ω) ∂(e.tr w) := by
  have := hρ.prob
  obtain ⟨R, hR⟩ := rot_to (hv.trans hw.symm)
  obtain ⟨T, hT, h1⟩ := h R
  have e1 (ω : e.Ω) : e.ev ρ (T ω) = e.ev ρ ω := by
    unfold ev
    conv_lhs => rw [← hr R]
    rw [integral_map (by fun_prop) (e.meas_right _).aestronglyMeasurable]
    simp_rw [h1]
  rw [e.tr_int, e.tr_int]
  have hm : Measurable fun ω => e.L ω w * Real.log (e.ev ρ ω) := (e.meas_left w).mul (Real.measurable_log.comp (e.ev_meas ρ))
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [e1, ← hR, h1]

/-- **Fluctuations** of the log likelihood under the mixture over the prior. -/
theorem Con.fl {V : ℝ} (h : e.Con V) (he : Eqv e) (hρ : Sph ρ) (hr : Rot ρ) : ∃ M, e.fl ρ M ≤ √V := by
  have := hρ.prob
  obtain ⟨v0, hv0⟩ := hρ.nm.exists
  set M := ∫ ω, Real.log (e.ev ρ ω) ∂(e.tr v0) with hM
  refine ⟨M, ?_⟩
  set F : e.Ω → ℝ := fun ω => |Real.log (e.ev ρ ω) - M| with hF
  have mF : Measurable F := ((Real.measurable_log.comp (e.ev_meas ρ)).sub_const M).abs
  have b {v : E} (hv : ‖v‖ = 1) : ∫ ω, e.L ω v * F ω ∂e.P ≤ √V := by
    have := e.tr_prob hv
    rw [← e.tr_int]
    have := vr_abs (h.lp ρ hρ v hv) (h.vr ρ hρ v hv)
    rwa [he.mean hρ hr hv hv0] at this
  have i {v : E} (hv : ‖v‖ = 1) : Integrable (fun ω => e.L ω v * F ω) e.P := by
    have := e.tr_prob hv
    have h1 : Integrable F (e.tr v) := (((h.lp ρ hρ v hv).integrable (by norm_num)).sub (integrable_const M)).abs
    rw [tr, integrable_withDensity_iff_integrable_smul' (e.meas_left v).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (e.nn ω v), smul_eq_mul]
  have nn (ω : e.Ω) (v : E) : 0 ≤ e.L ω v * F ω := mul_nonneg (e.nn ω v) (abs_nonneg _)
  have j : Integrable (Function.uncurry fun (ω : e.Ω) (v : E) => e.L ω v * F ω) (e.P.prod ρ) := by
    have hm : Measurable (Function.uncurry fun (ω : e.Ω) (v : E) => e.L ω v * F ω) := e.meas.mul (mF.comp measurable_fst)
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨hρ.nm.mono fun v hv => i hv, ?_⟩
    refine Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_left' (μ := e.P)).aestronglyMeasurable (√V) (hρ.nm.mono fun v hv => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) (b hv)
    exact Real.norm_of_nonneg (nn ω v)
  have e1 : e.fl ρ M = ∫ ω, ∫ v, e.L ω v * F ω ∂ρ ∂e.P :=
    integral_congr_ae (Eventually.of_forall fun ω => (integral_mul_const (F ω) (e.L ω)).symm)
  rw [e1, integral_integral_swap j]
  have := integral_mono_ae j.integral_prod_right (integrable_const (√V)) (hρ.nm.mono fun v hv => b hv)
  simpa using this

/-- `n` copies of `r` placed in front of `e`. -/
def tow (r e : Ex E) : ℕ → Ex E
  | 0 => e
  | n + 1 => r.mul (tow r e n)

theorem tow_iso (r e : Ex E) (n : ℕ) : Iso (tow r e n) ((tow r (un E) n).mul e) := by
  induction n with
  | zero => exact ⟨fun ω => ((), ω), ⟨by exact measurable_const.prodMk measurable_id, by
      change e.P.map (Prod.mk ()) = (Measure.dirac ()).prod e.P
      rw [Measure.dirac_prod]⟩, fun ω v => one_mul _⟩
  | succ n ih => exact (ih.left r).trans (Iso.assoc' r _ e)

theorem tow_iso' (r e : Ex E) (n : ℕ) : Iso ((tow r (un E) n).mul e) (tow r e n) := by
  induction n with
  | zero => exact Iso.unit e
  | succ n ih => exact (Iso.assoc r _ e).trans (ih.left r)

theorem Eqv.tow {r e : Ex E} (h : Eqv r) (h' : Eqv e) (n : ℕ) : Eqv (tow r e n) := by
  induction n with
  | zero => exact h'
  | succ n ih => exact h.mul ih

theorem Con.tow {r e : Ex E} {V c C : ℝ} (h : e.Con V) (c0 : 0 < c) (lo : ∀ ω v, c ≤ r.L ω v) (hi : ∀ ω v, r.L ω v ≤ C) (n : ℕ) :
    (tow r e n).Con (V + n * (Real.log C - Real.log c) ^ 2) := by
  induction n with
  | zero =>
    change e.Con _
    simpa using h
  | succ n ih =>
    have := ih.step r _ c0 lo hi
    rw [add_assoc, ← add_one_mul] at this
    push_cast; exact this

end Ex

theorem sd_eqv (t : ℝ≥0) : (sd E t).Eqv := fun R => by
  refine ⟨fun x : E => R x, ⟨R.continuous.measurable, stdGaussian_map R⟩, fun (ω : E) (v : E) => ?_⟩
  change Real.exp (en t (√t • R ω) (R v)) = Real.exp (en t (√t • ω) v)
  rw [en, en, ← map_smul, R.inner_map_map, R.norm_map]

theorem rw_eqv {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} (c : Chan π h) : (rw1 E c).Eqv := fun R => by
  have := c.prob
  refine ⟨Prod.map id R, (MeasurePreserving.id π).prod ⟨R.continuous.measurable, stdGaussian_map R⟩, fun ω v => ?_⟩
  change h ω.1 ⟪R ω.2, R v⟫ = h ω.1 ⟪ω.2, v⟫
  rw [R.inner_map_map]

theorem sd_iso (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) : ((sd E t).mul (sd E s)).Iso (sd E (t + s)) := by
  have hc : 0 < √((t + s : ℝ≥0) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have key := split_sq (NNReal.coe_nonneg t) (NNReal.coe_nonneg s)
  have mT : Measurable fun p : E × E => (√((t + s : ℝ≥0) : ℝ))⁻¹ • (√t • p.1 + √s • p.2) := by fun_prop
  refine ⟨fun p : E × E => (√((t + s : ℝ≥0) : ℝ))⁻¹ • (√t • p.1 + √s • p.2), ⟨mT, ?_⟩, fun (p : E × E) (v : E) => ?_⟩
  · change ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E => (√((t + s : ℝ≥0) : ℝ))⁻¹ • (√t • p.1 + √s • p.2)) = stdGaussian E
    have h1 := std_sum (E := E) (a := √t) (b := √s) (c := √((t + s : ℝ≥0) : ℝ)) (by push_cast; exact key)
    have h2 := congrArg (fun μ => μ.map fun x : E => (√((t + s : ℝ≥0) : ℝ))⁻¹ • x) h1
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h2
    refine h2.trans ?_
    have : (fun x : E => (√((t + s : ℝ≥0) : ℝ))⁻¹ • x) ∘ (fun x => √((t + s : ℝ≥0) : ℝ) • x) = id := by
      funext x; simp only [Function.comp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, id]
    rw [this, Measure.map_id]
  · change Real.exp (en ((t + s : ℝ≥0) : ℝ) (√((t + s : ℝ≥0) : ℝ) • ((√((t + s : ℝ≥0) : ℝ))⁻¹ • (√t • p.1 + √s • p.2))) v) =
      Real.exp (en t (√t • p.1) v) * Real.exp (en s (√s • p.2) v)
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, NNReal.coe_add, en_add, Real.exp_add]

theorem Ball.log_lip {ρ : Measure E} (hρ : Ball ρ) (t : ℝ) (w w' : E) : |Real.log (Zs ρ t w) - Real.log (Zs ρ t w')| ≤ ‖w - w'‖ := by
  have key (w w' : E) : Real.log (Zs ρ t w) ≤ ‖w - w'‖ + Real.log (Zs ρ t w') := by
    have h1 : Zs ρ t w ≤ Real.exp ‖w - w'‖ * Zs ρ t w' := by
      unfold Zs
      rw [← integral_const_mul]
      refine integral_mono_ae (hρ.exp_int t w) ((hρ.exp_int t w').const_mul _) (hρ.bd.mono fun v hv => ?_)
      simp only
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h2 := (le_abs_self _).trans ((abs_real_inner_le_norm (w - w') v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
      rw [inner_sub_left] at h2
      unfold en; linarith
    have h3 := Real.log_le_log (hρ.Zs_pos t w) h1
    rwa [Real.log_mul (Real.exp_pos _).ne' (hρ.Zs_pos t w').ne', Real.log_exp] at h3
  rw [abs_le]
  constructor
  · have := key w' w; rw [norm_sub_rev] at this; linarith
  · linarith [key w w']

theorem side_law (t : ℝ≥0) (v : E) : (stdGaussian E).withDensity (fun g => ENNReal.ofReal (Real.exp (en t (√t • g) v))) =
    (stdGaussian E).map fun g => g + √t • v := by
  refine Measure.ext fun s hs => ?_
  have h := shift_lintegral (√t • v) (f := s.indicator fun _ => 1) (measurable_const.indicator hs)
  rw [Measure.map_apply (by fun_prop) hs]
  have e1 : ∫⁻ x, s.indicator (fun _ => (1:ℝ≥0∞)) (x + √t • v) ∂(stdGaussian E) = (stdGaussian E) ((fun g => g + √t • v) ⁻¹' s) := by
    rw [← lintegral_indicator_one (measurableSet_preimage (by fun_prop) hs)]; rfl
  rw [← e1, h, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, mul_one]
    congr 2
    rw [en, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (NNReal.coe_nonneg t), real_inner_smul_left, real_inner_smul_right]
  · simp only [indicator_of_notMem hx, mul_zero]

theorem side_vr {ρ : Measure E} (t : ℝ≥0) (hρ : Sph ρ) (v : E) :
    MemLp (fun g : E => Real.log (Zs ρ t (√t • g))) 2 ((stdGaussian E).map fun g => g + √t • v) ∧
      vr ((stdGaussian E).map fun g => g + √t • v) (fun g : E => Real.log (Zs ρ t (√t • g))) ≤ 16 * t := by
  have key : LipschitzWith (NNReal.sqrt t) fun g => Real.log (Zs ρ t (√t • (g + √t • v))) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hρ.ball.log_lip t _ _).trans (le_of_eq ?_)
    rw [← smul_sub, norm_smul, add_sub_add_right_eq_sub, dist_eq_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; simp
  have hm : Measurable fun g : E => Real.log (Zs ρ t (√t • g)) := by
    have := hρ.prob
    exact Real.measurable_log.comp ((Zs_meas_right ρ t).comp (by fun_prop))
  constructor
  · rw [memLp_map_measure_iff hm.aestronglyMeasurable (by fun_prop)]
    exact (gauss_vr key).1
  · refine le_trans (le_of_eq ?_) ((gauss_vr key).2.trans (le_of_eq ?_))
    · unfold vr
      rw [integral_map (by fun_prop) hm.aestronglyMeasurable, integral_map (by fun_prop) ((hm.sub_const _).pow_const 2).aestronglyMeasurable]
    · rw [← NNReal.coe_pow, NNReal.sq_sqrt]

/-- The log likelihood of the side observation has bounded fluctuations. -/
theorem sd_con (t : ℝ≥0) : (sd E t).Con (16 * t) := by
  have e (v : E) : (sd E t).tr v = (stdGaussian E).map fun g => g + √t • v := side_law t v
  refine ⟨fun ρ hρ g => hρ.ball.Zs_pos _ _, fun ρ hρ v hv => ?_, fun ρ hρ v hv => ?_⟩
  · rw [e]; exact (side_vr t hρ v).1
  · rw [e]; exact (side_vr t hρ v).2

end Full
