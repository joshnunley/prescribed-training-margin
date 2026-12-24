import Full.Model
/-! The log likelihood of one channel when the rows come from another channel. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

namespace Ex

/-- Laws of `n` rows with law `R v` in front of data with law `T v`. -/
def twt (r e : Ex E) (R : E → Measure r.Ω) (T : E → Measure e.Ω) : (n : ℕ) → E → Measure (tow r e n).Ω
  | 0 => T
  | n + 1 => r.two (tow r e n) R (twt r e R T n)

theorem twt_prob {r e : Ex E} {R : E → Measure r.Ω} {T : E → Measure e.Ω} (hR : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (R v))
    (hT : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T v)) (n : ℕ) {v : E} (hv : ‖v‖ = 1) : IsProbabilityMeasure (twt r e R T n v) := by
  induction n with
  | zero => exact hT v hv
  | succ n ih =>
    have := hR v hv
    change IsProbabilityMeasure ((R v).prod (twt r e R T n v))
    infer_instance

theorem Cot.tow {r e : Ex E} {R : E → Measure r.Ω} {T : E → Measure e.Ω} {V c C : ℝ} (h : e.Cot T V) (hR : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (R v))
    (hT : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T v)) (c0 : 0 < c) (lo : ∀ ω v, c ≤ r.L ω v) (hi : ∀ ω v, r.L ω v ≤ C) (n : ℕ) :
    (Ex.tow r e n).Cot (twt r e R T n) (V + n * (Real.log C - Real.log c) ^ 2) := by
  induction n with
  | zero =>
    change e.Cot T _
    simpa using h
  | succ n ih =>
    have := Cot.step r _ ih hR (fun v hv => twt_prob hR hT n hv) c0 lo hi
    rw [add_assoc, ← add_one_mul] at this
    push_cast; exact this

theorem stk_mp2 {r e : Ex E} {R : E → Measure r.Ω} {T : E → Measure e.Ω} (hR : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (R v))
    (hT : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T v)) (n : ℕ) {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (stk e r n) ((Measure.pi fun _ : Fin n => R v).prod (T v)) (twt r e R T n v) := by
  have i1 := hR v hv
  have i2 := hT v hv
  induction n with
  | zero => exact measurePreserving_snd (μ := Measure.pi fun _ : Fin 0 => R v) (ν := T v)
  | succ n ih =>
    have i3 := twt_prob hR hT n hv
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => R v) 0).prod (MeasurePreserving.id (T v))
    have h2 := measurePreserving_prodAssoc (R v) (Measure.pi fun _ : Fin n => R v) (T v)
    exact ((MeasurePreserving.id (R v)).prod ih).comp (h2.comp h1)

theorem fam_ev (r e : Ex E) (n : ℕ) (ω : (e.fam r n).Ω) : (e.fam r n).ev ρ ω = (tow r e n).ev ρ (stk e r n ω) :=
  integral_congr_ae (Eventually.of_forall fun v => stk_L e r n ω v)

/-- **Fluctuations of a bounded likelihood** under independent rows of any law. -/
theorem Cot.fam {r e : Ex E} {R : E → Measure r.Ω} {T : E → Measure e.Ω} {V c C : ℝ} (h : e.Cot T V) (hR : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (R v))
    (hT : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T v)) (c0 : 0 < c) (lo : ∀ ω v, c ≤ r.L ω v) (hi : ∀ ω v, r.L ω v ≤ C) (n : ℕ) :
    (e.fam r n).Cot (fun v => (Measure.pi fun _ : Fin n => R v).prod (T v)) (V + n * (Real.log C - Real.log c) ^ 2) := by
  have k := h.tow hR hT c0 lo hi n
  refine ⟨fun ρ hρ ω => by rw [fam_ev]; exact k.pos ρ hρ _, fun ρ hρ v hv => ?_, fun ρ hρ v hv => ?_⟩
  · simp_rw [fam_ev]
    exact (k.lp ρ hρ v hv).comp_measurePreserving (stk_mp2 hR hT n hv)
  · have := hρ.prob
    simp_rw [fam_ev]
    have hm := Real.measurable_log.comp ((Ex.tow r e n).ev_meas ρ)
    have mp := stk_mp2 hR hT n hv
    refine le_of_eq_of_le ?_ (k.vr ρ hρ v hv)
    have e1 : ∫ ω, Real.log ((Ex.tow r e n).ev ρ (stk e r n ω)) ∂((Measure.pi fun _ : Fin n => R v).prod (T v)) =
        ∫ ω, Real.log ((Ex.tow r e n).ev ρ ω) ∂(twt r e R T n v) := by
      rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (hm.aestronglyMeasurable (f := fun ω => Real.log ((Ex.tow r e n).ev ρ ω)))]
    have hm2 : Measurable fun ω => (Real.log ((Ex.tow r e n).ev ρ ω) - ∫ ω, Real.log ((Ex.tow r e n).ev ρ ω) ∂(twt r e R T n v)) ^ 2 :=
      (hm.sub_const _).pow_const 2
    unfold Full.vr
    refine Eq.trans ?_ (congrArg (fun μ => ∫ ω, (Real.log ((Ex.tow r e n).ev ρ ω) - ∫ ω, Real.log ((Ex.tow r e n).ev ρ ω) ∂(twt r e R T n v)) ^ 2 ∂μ) mp.map_eq)
    rw [integral_map mp.measurable.aemeasurable hm2.aestronglyMeasurable, ← e1]
    rfl

variable (e : Ex E)

/-- Integrability over data and direction from bounds for each direction. -/
theorem joint_int (hρ : Sph ρ) {F : e.Ω → E → ℝ} (hF : Measurable (Function.uncurry F)) {K : ℝ}
    (h : ∀ v, ‖v‖ = 1 → Integrable (fun ω => F ω v) (e.tr v) ∧ ∫ ω, |F ω v| ∂(e.tr v) ≤ K) :
    Integrable (Function.uncurry fun ω v => e.L ω v * F ω v) (e.P.prod ρ) := by
  have := hρ.prob
  have hm : Measurable (Function.uncurry fun ω v => e.L ω v * F ω v) := e.meas.mul hF
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨hρ.nm.mono fun v hv => ?_, ?_⟩
  · have h1 := (h v hv).1
    rw [tr, integrable_withDensity_iff_integrable_smul' (e.meas_left v).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (e.nn ω v), smul_eq_mul, Function.uncurry]
  · refine Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_left' (μ := e.P)).aestronglyMeasurable K (hρ.nm.mono fun v hv => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (h v hv).2
    rw [tr_int]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.nn ω v)]

/-- Averages under the law of the data are averages over the direction. -/
theorem mix_mean (hρ : Sph ρ) {F : e.Ω → E → ℝ} (hF : Measurable (Function.uncurry F)) {K : ℝ}
    (h : ∀ v, ‖v‖ = 1 → Integrable (fun ω => F ω v) (e.tr v) ∧ ∫ ω, |F ω v| ∂(e.tr v) ≤ K) {M : ℝ}
    (hM : ∀ v, ‖v‖ = 1 → ∫ ω, F ω v ∂(e.tr v) ≤ M) : ∫ ω, ∫ v, e.L ω v * F ω v ∂ρ ∂e.P ≤ M := by
  have := hρ.prob
  have j := e.joint_int hρ hF h
  rw [integral_integral_swap j]
  have := integral_mono_ae j.integral_prod_right (integrable_const M) (hρ.nm.mono fun v hv => (e.tr_int v _).symm.le.trans (hM v hv))
  simpa using this

theorem mix_fun (hρ : Sph ρ) {F : e.Ω → ℝ} (hF : Measurable F) {K : ℝ}
    (h : ∀ v, ‖v‖ = 1 → Integrable F (e.tr v) ∧ ∫ ω, |F ω| ∂(e.tr v) ≤ K) :
    Integrable (fun ω => e.ev ρ ω * F ω) e.P ∧ ∫ ω, e.ev ρ ω * |F ω| ∂e.P ≤ K := by
  have := hρ.prob
  have hF' : Measurable (Function.uncurry fun ω (_ : E) => F ω) := hF.comp measurable_fst
  have hF2 : Measurable (Function.uncurry fun ω (_ : E) => |F ω|) := hF'.abs
  constructor
  · refine (e.joint_int hρ hF' h).integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
    exact integral_mul_const (F ω) (e.L ω)
  · refine le_of_eq_of_le ?_ (e.mix_mean hρ hF2 (K := K) (fun v hv => ⟨(h v hv).1.abs, by simp_rw [abs_abs]; exact (h v hv).2⟩) (M := K) fun v hv => (h v hv).2)
    exact integral_congr_ae (Eventually.of_forall fun ω => (integral_mul_const (|F ω|) (e.L ω)).symm)

end Ex

theorem log_tangent {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q) : a * Real.log q + a - q * b ≤ a * (Real.log a - Real.log b) := by
  rcases ha.eq_or_lt with rfl | h
  · simp only [zero_mul, add_zero, zero_sub]; nlinarith [mul_pos hq hb]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq hb) h)
    rw [Real.log_div (mul_pos hq hb).ne' h.ne', Real.log_mul hq.ne' hb.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : a * (q * b / a - 1) = q * b - a := by field_simp
    rw [h3] at h2; linarith

/-- The logarithm of the averaged likelihood ratio is at most the averaged logarithm. -/
theorem log_sum {f g : E → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ) (f0 : ∀ v, 0 ≤ f v) (g0 : ∀ v, 0 < g v)
    (hG : 0 < ∫ v, g v ∂ρ) (hi : Integrable (fun v => f v * (Real.log (f v) - Real.log (g v))) ρ) :
    (∫ v, f v ∂ρ) * (Real.log (∫ v, f v ∂ρ) - Real.log (∫ v, g v ∂ρ)) ≤ ∫ v, f v * (Real.log (f v) - Real.log (g v)) ∂ρ := by
  set F := ∫ v, f v ∂ρ with hF
  set G := ∫ v, g v ∂ρ with hGd
  rcases (integral_nonneg f0 : 0 ≤ F).eq_or_lt with h | h
  · have h0 := (integral_eq_zero_iff_of_nonneg f0 hf).mp h.symm
    have hz : F = 0 := h.symm
    rw [hz, zero_mul, integral_eq_zero_of_ae]
    exact h0.mono fun v hv => by simp only [hv, Pi.zero_apply, zero_mul]
  · have hq := div_pos h hG
    have h1 := integral_mono (((hf.mul_const (Real.log (F / G))).fun_add hf).sub (hg.const_mul (F / G))) hi
      fun v => log_tangent (f0 v) (g0 v) hq
    have h2 : ∫ v, (f v * Real.log (F / G) + f v - F / G * g v) ∂ρ = F * Real.log (F / G) := by
      rw [integral_sub ((hf.mul_const _).fun_add hf) (hg.const_mul _), integral_add (hf.mul_const _) hf, integral_mul_const, integral_const_mul,
        ← hF, ← hGd, div_mul_cancel₀ _ hG.ne']; ring
    have h3 : F * Real.log (F / G) ≤ ∫ v, f v * (Real.log (f v) - Real.log (g v)) ∂ρ := h2.symm.le.trans h1
    rwa [Real.log_div (ne_of_gt h) hG.ne'] at h3

namespace Ex
variable (e : Ex E)

theorem ev_rot (hr : Rot ρ) (R : E ≃ₗᵢ[ℝ] E) {ω ω' : e.Ω} (h : ∀ v, e.L ω' (R v) = e.L ω v) : e.ev ρ ω' = e.ev ρ ω := by
  unfold ev
  conv_lhs => rw [← hr R]
  rw [integral_map (by fun_prop) (e.meas_right _).aestronglyMeasurable]
  simp_rw [h]

theorem mean_rot (R : E ≃ₗᵢ[ℝ] E) {T : e.Ω → e.Ω} (hT : MeasurePreserving T e.P e.P) (hL : ∀ ω v, e.L (T ω) (R v) = e.L ω v)
    {f : e.Ω → ℝ} (mf : Measurable f) (hf : ∀ ω, f (T ω) = f ω) (v : E) : ∫ ω, f ω ∂(e.tr (R v)) = ∫ ω, f ω ∂(e.tr v) := by
  have hm : Measurable fun ω => e.L ω (R v) * f ω := (e.meas_left _).mul mf
  rw [e.tr_int, e.tr_int]
  conv_lhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hf, hL]

/-- Fluctuations of the log likelihood from those of a comparison likelihood `g`. -/
theorem fl_gen (hρ : Sph ρ) {g w : e.Ω → E → ℝ} (mg : Measurable (Function.uncurry g)) (mw : Measurable (Function.uncurry w)) {k K V M : ℝ}
    (g0 : ∀ ω v, 0 < g ω v) (gi : ∀ ω, Integrable (g ω) ρ) (b0 : ∀ ω, 0 < ∫ v, g ω v ∂ρ)
    (ib : Integrable (fun ω => ∫ v, g ω v ∂ρ) e.P) (b1 : ∫ ω, ∫ v, g ω v ∂ρ ∂e.P = 1)
    (hlog : ∀ ω v, e.L ω v * (Real.log (e.L ω v) - Real.log (g ω v)) = e.L ω v * w ω v)
    (wb : ∀ v, ‖v‖ = 1 → Integrable (fun ω => w ω v) (e.tr v) ∧ ∫ ω, |w ω v| ∂(e.tr v) ≤ K)
    (wk : ∀ v, ‖v‖ = 1 → ∫ ω, w ω v ∂(e.tr v) ≤ k)
    (lp : ∀ v, ‖v‖ = 1 → MemLp (fun ω => Real.log (∫ v, g ω v ∂ρ)) 2 (e.tr v))
    (var : ∀ v, ‖v‖ = 1 → Full.vr (e.tr v) (fun ω => Real.log (∫ v, g ω v ∂ρ)) ≤ V)
    (mean : ∀ v, ‖v‖ = 1 → ∫ ω, Real.log (∫ v, g ω v ∂ρ) ∂(e.tr v) = M) :
    e.fl ρ (e.inf ρ) ≤ 2 * (k + 2 + √V) := by
  have := hρ.prob
  set a : e.Ω → ℝ := e.ev ρ with ha
  set b : e.Ω → ℝ := fun ω => ∫ v, g ω v ∂ρ with hb
  have mb : Measurable b := (mg.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have a0 (ω) : 0 ≤ a ω := e.ev_nn ρ ω
  have ia : Integrable a e.P := e.ev_int hρ
  have a1 : ∫ ω, a ω ∂e.P = 1 := e.ev_one hρ
  set f : e.Ω → ℝ := fun ω => Real.log (b ω) with hf
  have mf : Measurable f := Real.measurable_log.comp mb
  obtain ⟨i1, s1⟩ := e.mix_fun hρ (F := fun ω => f ω - M) (mf.sub_const M) (K := √V) fun v hv => by
    have := e.tr_prob hv
    refine ⟨((lp v hv).integrable (by norm_num)).sub (integrable_const M), ?_⟩
    have := vr_abs (lp v hv) (var v hv)
    rwa [mean v hv] at this
  have s2 := e.mix_mean hρ mw wb wk
  have j2 := e.joint_int hρ mw wb
  have s3 : ∀ᵐ ω ∂e.P, a ω * (Real.log (a ω) - f ω) ≤ ∫ v, e.L ω v * w ω v ∂ρ := by
    filter_upwards [e.good hρ, j2.prod_right_ae] with ω h1 h2
    have h3 := log_sum (ρ := ρ) (f := e.L ω) (g := g ω) h1 (gi ω) (e.nn ω) (g0 ω) (b0 ω) (by simp_rw [hlog]; exact h2)
    simp_rw [hlog] at h3
    exact h3
  have i4 : Integrable (fun ω => a ω * (Real.log (a ω) - M)) e.P := e.log_int hρ M
  have i5 : Integrable (fun ω => a ω * (Real.log (a ω) - f ω)) e.P :=
    (i4.sub i1).congr (Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
  have s4 : ∫ ω, a ω * (Real.log (a ω) - f ω) ∂e.P ≤ k := (integral_mono_ae i5 j2.integral_prod_left s3).trans s2
  have i6 : Integrable (fun ω => a ω * |Real.log (a ω) - f ω|) e.P :=
    i5.abs.congr (Eventually.of_forall fun ω => by simp only; rw [abs_mul, abs_of_nonneg (a0 ω)])
  have s5 : ∫ ω, a ω * |Real.log (a ω) - f ω| ∂e.P ≤ k + 2 := by
    have h1 := integral_mono i6 (i5.fun_add (ib.const_mul 2)) fun ω => by
      have h2 := log_tangent (a0 ω) (b0 ω) one_pos
      simp only [Real.log_one, mul_zero, zero_add, one_mul] at h2
      change a ω * |Real.log (a ω) - f ω| ≤ a ω * (Real.log (a ω) - f ω) + 2 * b ω
      have h3 : a ω * |Real.log (a ω) - f ω| = |a ω * (Real.log (a ω) - f ω)| := by rw [abs_mul, abs_of_nonneg (a0 ω)]
      have h4 : a ω - b ω ≤ a ω * (Real.log (a ω) - f ω) := h2
      have h5 : 0 < b ω := b0 ω
      rw [h3, abs_le]
      constructor <;> linarith [a0 ω]
    rw [integral_add i5 (ib.const_mul 2), integral_const_mul, b1] at h1
    linarith
  have i7 : Integrable (fun ω => a ω * |f ω - M|) e.P :=
    i1.abs.congr (Eventually.of_forall fun ω => by simp only; rw [abs_mul, abs_of_nonneg (a0 ω)])
  have i8 (x : ℝ) : Integrable (fun ω => a ω * |Real.log (a ω) - x|) e.P := e.fl_int hρ x
  set B := k + 2 + √V with hB
  have s6 : ∫ ω, a ω * |Real.log (a ω) - M| ∂e.P ≤ B := by
    have h1 := integral_mono (i8 M) (i6.fun_add i7) fun ω => by
      change a ω * |Real.log (a ω) - M| ≤ a ω * |Real.log (a ω) - f ω| + a ω * |f ω - M|
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (a0 ω)
    rw [integral_add i6 i7] at h1
    have : ∫ ω, a ω * |f ω - M| ∂e.P ≤ √V := s1
    linarith
  have s7 : |e.inf ρ - M| ≤ B := by
    rw [← e.log_mean hρ M]
    refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) s6)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change |a ω * (Real.log (a ω) - M)| = _
    rw [abs_mul, abs_of_nonneg (a0 ω)]
  have s8 := integral_mono (i8 (e.inf ρ)) ((i8 M).fun_add (ia.mul_const |e.inf ρ - M|)) fun ω => by
    change a ω * |Real.log (a ω) - e.inf ρ| ≤ a ω * |Real.log (a ω) - M| + a ω * |e.inf ρ - M|
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (a0 ω)
    rw [abs_sub_comm (e.inf ρ) M]; exact abs_sub_le _ _ _
  rw [integral_add (i8 M) (ia.mul_const _), integral_mul_const, a1, one_mul] at s8
  have : e.fl ρ (e.inf ρ) = ∫ ω, a ω * |Real.log (a ω) - e.inf ρ| ∂e.P := rfl
  linarith

end Ex

theorem fst_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} (μ : Measure X) (ν : Measure Y) (h1 : IsProbabilityMeasure μ)
    (h2 : IsProbabilityMeasure ν) (i : Fin n) : MeasurePreserving (fun ω : (Fin n → X) × Y => ω.1 i) ((Measure.pi fun _ : Fin n => μ).prod ν) μ :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).comp measurePreserving_fst

end Full
