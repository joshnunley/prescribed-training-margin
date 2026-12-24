import Full.Pair
/-! Information in one fresh row when two posterior draws have a nearly constant inner product. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {C Λ : ℝ}

theorem cf_meas (hf : Measurable f) : Measurable (cf f) := by
  have : StronglyMeasurable fun q : ℝ × (ℝ × ℝ) => f q.2.1 * f (q.1 * q.2.1 + √(1 - q.1 ^ 2) * q.2.2) :=
    (by fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem BL.cf_bd (h : BL f C Λ) (r : ℝ) : |cf f r| ≤ C * C := by
  have := norm_integral_le_of_norm_le (μ := g1.prod g1) (f := fun p : ℝ × ℝ => f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2))
    (integrable_const (C * C)) (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (h.bd _) (h.bd _) (norm_nonneg _) h.nn)
  simpa [cf] using this

theorem gm_meas (hf : Measurable f) : Measurable fun p : ℝ × ℝ => gm f p.1 p.2 := by
  have : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ => f (q.1.2 + √(1 - q.1.1) * q.2) := (by fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem gm_meas' (hf : Measurable f) (q : ℝ) : Measurable (gm f q) := (gm_meas hf).comp (measurable_const.prodMk measurable_id)

theorem avg_bd {V : Type} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν] {F : V → ℝ} (h : ∀ v, |F v| ≤ C) :
    |∫ v, F v ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le (μ := ν) (f := F) (integrable_const C) (Eventually.of_forall h)
  simpa using this

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {σ : Measure E}

/-- Average of `f ⟪x, v⟫` over the law `σ` of `v`. -/
def sv (f : ℝ → ℝ) (σ : Measure E) (x : E) : ℝ := ∫ v, f ⟪x, v⟫ ∂σ

theorem sv_meas (hf : Measurable f) (σ : Measure E) [SFinite σ] : Measurable (sv f σ) := by
  have : StronglyMeasurable fun q : E × E => f ⟪q.1, q.2⟫ := (by fun_prop : Measurable _).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem gap_eq (h : BL f C Λ) (hσ : Sph σ) :
    ∫ x, (sv f σ x - gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2 ∂(stdGaussian E) =
      ∫ p, (cf f ⟪p.1, p.2⟫ - cf f (‖mn σ‖ ^ 2)) ∂(σ.prod σ) - 2 * ∫ v, (cf f ⟪v, mn σ⟫ - cf f (‖mn σ‖ ^ 2)) ∂σ := by
  have := hσ.prob
  have hf := h.meas
  have hc := cf_meas hf
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hσ.ball
  set ρ := √(1 - ‖m‖ ^ 2) with hρ
  have sm := sv_meas hf σ
  have gmm : Measurable fun x : E => gm f (‖m‖ ^ 2) ⟪x, m⟫ := (gm_meas' hf _).comp (by fun_prop)
  have sb (x : E) : |sv f σ x| ≤ C := avg_bd fun v => h.bd _
  have gb (x : E) : |gm f (‖m‖ ^ 2) ⟪x, m⟫| ≤ C := avg_bd fun v => h.bd _
  have pb {a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) : ‖a * b‖ ≤ C * C := by
    rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) h.nn
  have a1 : ∫ x, sv f σ x * sv f σ x ∂(stdGaussian E) = ∫ v, ∫ v', cf f ⟪v, v'⟫ ∂σ ∂σ := by
    unfold sv
    rw [cross (f := fun x v : E => f ⟪x, v⟫) (g := fun x v : E => f ⟪x, v⟫) (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop) h.nn (fun _ _ => h.bd _) (fun _ _ => h.bd _)]
    refine integral_congr_ae (hσ.nm.mono fun v hv => integral_congr_ae (hσ.nm.mono fun v' hv' => ?_))
    exact corr_vv v v' hv hv' hf
  have a2 : ∫ x, sv f σ x * gm f (‖m‖ ^ 2) ⟪x, m⟫ ∂(stdGaussian E) = ∫ v, cf f ⟪v, m⟫ ∂σ := by
    unfold sv gm
    rw [cross (f := fun x v : E => f ⟪x, v⟫) (g := fun (x : E) (z : ℝ) => f (⟪x, m⟫ + ρ * z)) (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop) h.nn (fun _ _ => h.bd _) (fun _ _ => h.bd _)]
    refine integral_congr_ae (hσ.nm.mono fun v hv => ?_)
    simp only
    rw [← corr_vm v m hv m1 hf, integral_prod]
    · have h1 := integral_fun_fst (μ := g1) (ν := g1) fun z : ℝ => ∫ x : E, f ⟪x, v⟫ * f (⟪x, m⟫ + ρ * z) ∂(stdGaussian E)
      rw [probReal_univ, one_smul] at h1
      exact h1.symm
    · exact Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => pb (h.bd _) (h.bd _))
  have a3 : ∫ x, gm f (‖m‖ ^ 2) ⟪x, m⟫ * gm f (‖m‖ ^ 2) ⟪x, m⟫ ∂(stdGaussian E) = cf f (‖m‖ ^ 2) := by
    unfold gm
    rw [cross (f := fun (x : E) (z : ℝ) => f (⟪x, m⟫ + ρ * z)) (g := fun (x : E) (z : ℝ) => f (⟪x, m⟫ + ρ * z)) (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop) h.nn (fun _ _ => h.bd _) (fun _ _ => h.bd _), ← corr_mm m m1 hf, integral_prod, integral_prod]
    · have : Integrable (fun p : (ℝ × ℝ) × E => f (⟪p.2, m⟫ + ρ * p.1.1) * f (⟪p.2, m⟫ + ρ * p.1.2)) ((g1.prod g1).prod (stdGaussian E)) :=
        Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => pb (h.bd _) (h.bd _))
      exact this.integral_prod_left
    · exact Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => pb (h.bd _) (h.bd _))
  have e (x : E) : (sv f σ x - gm f (‖m‖ ^ 2) ⟪x, m⟫) ^ 2 =
      sv f σ x * sv f σ x - 2 * (sv f σ x * gm f (‖m‖ ^ 2) ⟪x, m⟫) + gm f (‖m‖ ^ 2) ⟪x, m⟫ * gm f (‖m‖ ^ 2) ⟪x, m⟫ := by ring
  simp_rw [e]
  have i1 : Integrable (fun x => sv f σ x * sv f σ x) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (sb x) (sb x))
  have i2 : Integrable (fun x => sv f σ x * gm f (‖m‖ ^ 2) ⟪x, m⟫) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (sb x) (gb x))
  have i3 : Integrable (fun x => gm f (‖m‖ ^ 2) ⟪x, m⟫ * gm f (‖m‖ ^ 2) ⟪x, m⟫) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (gb x) (gb x))
  have j1 : Integrable (fun p : E × E => cf f ⟪p.1, p.2⟫) (σ.prod σ) :=
    Integrable.of_bound (hc.comp (by fun_prop : Measurable fun p : E × E => ⟪p.1, p.2⟫)).aestronglyMeasurable (C * C) (Eventually.of_forall fun p => h.cf_bd _)
  have j2 : Integrable (fun v : E => cf f ⟪v, m⟫) σ :=
    Integrable.of_bound (hc.comp (by fun_prop : Measurable fun v : E => ⟪v, m⟫)).aestronglyMeasurable (C * C) (Eventually.of_forall fun p => h.cf_bd _)
  rw [integral_add (int_sub i1 (i2.const_mul 2)) i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, a1, a2, a3,
    integral_sub j1 (integrable_const _), integral_sub j2 (integrable_const _), integral_prod _ j1]
  simp; ring

/-- Second moment of the difference, bounded by the fluctuation of the overlap. -/
theorem gap_le (h : BL f C Λ) (hσ : Sph σ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (sv f σ x - gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2 ∂(stdGaussian E) ≤ 9 * (C * Λ) * (ε + dv σ (‖mn σ‖ ^ 2) / (4 * ε)) := by
  have := hσ.prob
  have hc := cf_meas h.meas
  rw [gap_eq h hσ]
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hσ.ball
  have q1 : |‖m‖ ^ 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) m1
  have B0 : 0 ≤ 3 * (C * Λ) := by have := mul_nonneg h.nn h.nn'; positivity
  have key {r : ℝ} (hr : |r| ≤ 1) : |cf f r - cf f (‖m‖ ^ 2)| ≤ 3 * (C * Λ) * (ε + |r - ‖m‖ ^ 2| / (4 * ε)) :=
    (h.cf_diff hr q1).trans (mul_le_mul_of_nonneg_left (lin_sqrt (abs_nonneg _) hε) B0)
  have d1 := hσ.ball.dv_int (‖m‖ ^ 2)
  have b1 : |∫ p : E × E, (cf f ⟪p.1, p.2⟫ - cf f (‖m‖ ^ 2)) ∂(σ.prod σ)| ≤ 3 * (C * Λ) * (ε + dv σ (‖m‖ ^ 2) / (4 * ε)) := by
    have := norm_integral_le_of_norm_le (f := fun p : E × E => cf f ⟪p.1, p.2⟫ - cf f (‖m‖ ^ 2))
      (((integrable_const ε).fun_add (d1.div_const (4 * ε))).const_mul (3 * (C * Λ)))
      (hσ.ball.two_bd.mono fun p hp => key (inner_le_one hp.1 hp.2))
    rw [integral_const_mul, integral_add (integrable_const _) (d1.div_const _), integral_div] at this
    simpa [dv] using this
  have d2 : Integrable (fun v => |⟪v, m⟫ - ‖m‖ ^ 2|) σ := ((hσ.ball.id_int.inner_const _).sub (integrable_const _)).abs
  have b2 : |∫ v : E, (cf f ⟪v, m⟫ - cf f (‖m‖ ^ 2)) ∂σ| ≤ 3 * (C * Λ) * (ε + dv σ (‖m‖ ^ 2) / (4 * ε)) := by
    have := norm_integral_le_of_norm_le (f := fun v : E => cf f ⟪v, m⟫ - cf f (‖m‖ ^ 2))
      (((integrable_const ε).fun_add (d2.div_const (4 * ε))).const_mul (3 * (C * Λ)))
      (hσ.nm.mono fun v hv => key (inner_le_one hv.le m1))
    rw [integral_const_mul, integral_add (integrable_const _) (d2.div_const _), integral_div] at this
    simp only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) B0)
    exact div_le_div_of_nonneg_right (hσ.ball.mn_dv_avg _) (by positivity)
  have := (abs_le.mp b1).2
  have := (abs_le.mp b2).1
  linarith

/-- Law of the inner product with a fixed vector. -/
theorem inner_any (m : E) {F : ℝ → ℝ} (hF : Measurable F) : ∫ x, F ⟪x, m⟫ ∂(stdGaussian E) = ∫ b, F (‖m‖ * b) ∂g1 := by
  by_cases h0 : m = 0
  · subst h0; simp
  · have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hu : ‖(‖m‖)⁻¹ • m‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hM : Measurable fun b => F (‖m‖ * b) := hF.comp (by fun_prop : Measurable fun b => ‖m‖ * b)
    rw [g1, ← inner_law hu, integral_map (by fun_prop) hM.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem kl_lip {c C x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hx' : x ≤ C) (hy : c ≤ y) (hy' : y ≤ C) :
    |klFun x - klFun y| ≤ (|Real.log c| + |Real.log C|) * |x - y| := by
  have key {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) (hy' : y ≤ C) : klFun y - klFun x ≤ (|Real.log c| + |Real.log C|) * |x - y| := by
    have y0 : 0 < y := hc.trans_le hy
    have h1 := kl_ge (hc.trans_le hx).le (Real.log y)
    rw [Real.exp_log y0] at h1
    have h2 : klFun y - klFun x ≤ -(Real.log y * (x - y)) := by
      have : klFun y = y * Real.log y + 1 - y := rfl
      rw [this]; linarith
    refine h2.trans ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have l1 := Real.log_le_log hc hy
    have l2 := Real.log_le_log y0 hy'
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  rw [abs_le]
  constructor
  · have := key hx hy hy'; linarith
  · have := key hy hx hx'; rwa [abs_sub_comm]

/-- Channels bounded away from zero and infinity, and Lipschitz. -/
structure Tam {S : Type} (h : S → ℝ → ℝ) (c C Λ : ℝ) : Prop where
  pos : 0 < c
  lo : ∀ m x, c ≤ h m x
  bl : ∀ m, BL (h m) C Λ

theorem avg_lo {V : Type} [MeasurableSpace V] {ν : Measure V} [IsProbabilityMeasure ν] {F : V → ℝ} {c : ℝ} (hF : Integrable F ν)
    (h : ∀ v, c ≤ F v) : c ≤ ∫ v, F v ∂ν := by
  have := integral_mono (integrable_const c) hF h
  simpa using this

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {c : ℝ}

/-- The function `Ψ`: relative entropy of a mark and a part of variance `q` of its Gaussian coordinate. -/
def Psi (π : Measure S) (h : S → ℝ → ℝ) (q : ℝ) : ℝ := ∫ m, ∫ b, klFun (gm (h m) q (√q * b)) ∂g1 ∂π

namespace Tam

/-- Lipschitz constant of the entropy function on the range of the channel. -/
def _root_.Full.lk (c C : ℝ) : ℝ := |Real.log c| + |Real.log C|
theorem _root_.Full.lk_nn (c C : ℝ) : 0 ≤ lk c C := by unfold lk; positivity

theorem gm_rng (T : Tam h c C Λ) (m : S) (q u : ℝ) : c ≤ gm (h m) q u ∧ gm (h m) q u ≤ C := by
  have hm := (T.bl m).meas
  refine ⟨avg_lo (Integrable.of_bound (hm.comp (by fun_prop : Measurable fun z => u + √(1 - q) * z)).aestronglyMeasurable C (Eventually.of_forall fun z => (T.bl m).bd _)) fun z => T.lo m _, ?_⟩
  exact (le_abs_self _).trans (avg_bd fun z => (T.bl m).bd _)

theorem sv_rng (T : Tam h c C Λ) [IsProbabilityMeasure σ] (m : S) (x : E) : c ≤ sv (h m) σ x ∧ sv (h m) σ x ≤ C := by
  have hm := (T.bl m).meas
  refine ⟨avg_lo (Integrable.of_bound (hm.comp (by fun_prop : Measurable fun v : E => ⟪x, v⟫)).aestronglyMeasurable C (Eventually.of_forall fun z => (T.bl m).bd _)) fun z => T.lo m _, ?_⟩
  exact (le_abs_self _).trans (avg_bd fun z => (T.bl m).bd _)

/-- Bound of the entropy function on the range of the channel. -/
theorem kl_bd (T : Tam h c C Λ) {x : ℝ} (h1 : c ≤ x) (h2 : x ≤ C) : |klFun x| ≤ klFun c + lk c C * (C - c) := by
  have a := kl_lip T.pos h1 h2 le_rfl (h1.trans h2)
  have b := klFun_nonneg T.pos.le
  have d : |x - c| ≤ C - c := by rw [abs_of_nonneg (by linarith)]; linarith
  have e := mul_le_mul_of_nonneg_left d (lk_nn c C)
  have f := abs_sub_abs_le_abs_sub (klFun x) (klFun c)
  rw [abs_of_nonneg b] at f
  unfold lk at *
  linarith

/-- One fresh row for a fixed mark. -/
theorem mark (T : Tam h c C Λ) (hσ : Sph σ) (m : S) {ε : ℝ} (hε : 0 < ε) :
    |∫ x, klFun (sv (h m) σ x) ∂(stdGaussian E) - ∫ b, klFun (gm (h m) (‖mn σ‖ ^ 2) (‖mn σ‖ * b)) ∂g1| ≤
      lk c C * (ε + 9 * (C * Λ) * (ε ^ 2 + dv σ (‖mn σ‖ ^ 2) / (4 * ε ^ 2)) / (4 * ε)) := by
  have := hσ.prob
  have hf := (T.bl m).meas
  have g2 := gm_meas' hf (‖mn σ‖ ^ 2)
  have s2 := sv_meas hf σ
  have k := measurable_klFun
  have g3 : Measurable fun x : E => gm (h m) (‖mn σ‖ ^ 2) ⟪x, mn σ⟫ := g2.comp (by fun_prop)
  rw [← inner_any (mn σ) (F := fun u => klFun (gm (h m) (‖mn σ‖ ^ 2) u)) (k.comp g2)]
  have i1 : Integrable (fun x => klFun (sv (h m) σ x)) (stdGaussian E) :=
    Integrable.of_bound (k.comp s2).aestronglyMeasurable _ (Eventually.of_forall fun x => T.kl_bd (T.sv_rng m x).1 (T.sv_rng m x).2)
  have i2 : Integrable (fun x : E => klFun (gm (h m) (‖mn σ‖ ^ 2) ⟪x, mn σ⟫)) (stdGaussian E) :=
    Integrable.of_bound (k.comp g3).aestronglyMeasurable _ (Eventually.of_forall fun x => T.kl_bd (T.gm_rng m _ _).1 (T.gm_rng m _ _).2)
  rw [← integral_sub i1 i2]
  have i3 : Integrable (fun x : E => (sv (h m) σ x - gm (h m) (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2) (stdGaussian E) := by
    refine Integrable.of_bound ((s2.sub g3).pow_const 2).aestronglyMeasurable ((C + C) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (avg_bd fun z => (T.bl m).bd _) (avg_bd fun z => (T.bl m).bd _))) 2
  have h1 := norm_integral_le_of_norm_le (f := fun x : E => klFun (sv (h m) σ x) - klFun (gm (h m) (‖mn σ‖ ^ 2) ⟪x, mn σ⟫))
    (((integrable_const ε).fun_add (i3.div_const (4 * ε))).const_mul (lk c C)) (Eventually.of_forall fun x =>
      (kl_lip T.pos (T.sv_rng m x).1 (T.sv_rng m x).2 (T.gm_rng m _ _).1 (T.gm_rng m _ _).2).trans
        (mul_le_mul_of_nonneg_left (lin_abs hε) (lk_nn c C)))
  rw [integral_const_mul, integral_add (integrable_const _) (i3.div_const _),
    integral_div _ (fun x : E => (sv (h m) σ x - gm (h m) (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (lk_nn c C))
  exact div_le_div_of_nonneg_right (gap_le (T.bl m) hσ (by positivity)) (by positivity)

theorem psi_mark (T : Tam h c C Λ) (m : S) {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    |∫ b, klFun (gm (h m) q (√q * b)) ∂g1 - ∫ b, klFun (gm (h m) r (√r * b)) ∂g1| ≤ lk c C * (2 * Λ * √|q - r|) := by
  have hf := (T.bl m).meas
  have k := measurable_klFun
  have g2 (q : ℝ) : Measurable fun b => gm (h m) q (√q * b) := (gm_meas' hf q).comp (by fun_prop)
  have i (q : ℝ) : Integrable (fun b => klFun (gm (h m) q (√q * b))) g1 :=
    Integrable.of_bound (k.comp (g2 q)).aestronglyMeasurable _ (Eventually.of_forall fun x => T.kl_bd (T.gm_rng m _ _).1 (T.gm_rng m _ _).2)
  rw [← integral_sub (i q) (i r)]
  have a1 : |√q - √r| ≤ √|q - r| := sqrt_diff hq hr
  have a2 : |√(1 - q) - √(1 - r)| ≤ √|q - r| := by
    have := sqrt_diff (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)
    rwa [show 1 - q - (1 - r) = -(q - r) by ring, abs_neg] at this
  set u := √|q - r| with hu
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have L0 := (T.bl m).nn'
  have p (b : ℝ) : |gm (h m) q (√q * b) - gm (h m) r (√r * b)| ≤ Λ * u * |b| + Λ * u := by
    have j (q u : ℝ) : Integrable (fun z => h m (u + √(1 - q) * z)) g1 :=
      Integrable.of_bound (hf.comp (by fun_prop : Measurable fun z => u + √(1 - q) * z)).aestronglyMeasurable C
        (Eventually.of_forall fun z => (T.bl m).bd _)
    unfold gm
    rw [← integral_sub (j _ _) (j _ _)]
    have h1 := norm_integral_le_of_norm_le (f := fun z => h m (√q * b + √(1 - q) * z) - h m (√r * b + √(1 - r) * z))
      ((integrable_const (Λ * u * |b|)).fun_add (abs_g1_int.const_mul (Λ * u))) (Eventually.of_forall fun z => by
        refine ((T.bl m).lip _ _).trans ?_
        rw [mul_assoc, mul_assoc, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ L0
        rw [show √q * b + √(1 - q) * z - (√r * b + √(1 - r) * z) = (√q - √r) * b + (√(1 - q) - √(1 - r)) * z by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right a1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right a2 (abs_nonneg _)))
    rw [integral_add (integrable_const _) (abs_g1_int.const_mul _), integral_const_mul (Λ * u) (fun z : ℝ => |z|)] at h1
    simp only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_of_le_one_right (mul_nonneg L0 u0) abs_g1
    linarith
  have h1 := norm_integral_le_of_norm_le (f := fun b => klFun (gm (h m) q (√q * b)) - klFun (gm (h m) r (√r * b)))
    (((abs_g1_int.const_mul (Λ * u)).fun_add (integrable_const (Λ * u))).const_mul (lk c C)) (Eventually.of_forall fun b =>
      (kl_lip T.pos (T.gm_rng m _ _).1 (T.gm_rng m _ _).2 (T.gm_rng m _ _).1 (T.gm_rng m _ _).2).trans
        (mul_le_mul_of_nonneg_left (p b) (lk_nn c C)))
  rw [integral_const_mul, integral_add (abs_g1_int.const_mul _) (integrable_const _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (lk_nn c C))
  have := mul_le_of_le_one_right (mul_nonneg L0 u0) abs_g1
  linarith

theorem gmh_meas (hm : Measurable (Function.uncurry h)) (q : ℝ) : Measurable fun p : S × ℝ => gm (h p.1) q (√q * p.2) := by
  have : StronglyMeasurable fun p : (S × ℝ) × ℝ => h p.1.1 (√q * p.1.2 + √(1 - q) * p.2) :=
    (hm.comp (by fun_prop : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem psi_in (T : Tam h c C Λ) [IsProbabilityMeasure π] (hm : Measurable (Function.uncurry h)) (q : ℝ) :
    Integrable (fun p : S × ℝ => klFun (gm (h p.1) q (√q * p.2))) (π.prod g1) :=
  Integrable.of_bound (measurable_klFun.comp (gmh_meas hm q)).aestronglyMeasurable _
    (Eventually.of_forall fun p => T.kl_bd (T.gm_rng p.1 _ _).1 (T.gm_rng p.1 _ _).2)

theorem _root_.Full.inf_eq (ch : Chan π h) (hσ : Sph σ) :
    (rw1 E ch).inf σ = ∫ m, ∫ x, klFun (sv (h m) σ x) ∂(stdGaussian E) ∂π := by
  have := ch.prob
  exact integral_prod (μ := π) (ν := stdGaussian E) _ ((rw1 E ch).inf_int hσ)

theorem _root_.Full.inf_mark_int (ch : Chan π h) (hσ : Sph σ) :
    Integrable (fun m => ∫ x, klFun (sv (h m) σ x) ∂(stdGaussian E)) π := by
  have := ch.prob
  have h : Integrable (fun p : S × E => klFun (sv (h p.1) σ p.2)) (π.prod (stdGaussian E)) := (rw1 E ch).inf_int hσ
  exact h.integral_prod_left

theorem psi_lip (T : Tam h c C Λ) [IsProbabilityMeasure π] (hm : Measurable (Function.uncurry h)) {q r : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) : |Psi π h q - Psi π h r| ≤ lk c C * (2 * Λ * √|q - r|) := by
  rw [Psi, Psi, ← integral_sub (T.psi_in hm q).integral_prod_left (T.psi_in hm r).integral_prod_left]
  exact avg_bd fun m => T.psi_mark m hq hq1 hr hr1

/-- **Fresh row.** Its information is close to `Ψ q` if the inner products of posterior draws are close to `q`,
uniformly in the dimension. -/
theorem fresh (T : Tam h c C Λ) (ch : Chan π h) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ → ∀ q, 0 ≤ q → q ≤ 1 → |(rw1 E ch).inf σ - Psi π h q| ≤ ε + A * dv σ q := by
  have hπ := ch.prob
  obtain ⟨m0⟩ := nonempty_of_isProbabilityMeasure π
  have C0 := (T.bl m0).nn
  have L0 := (T.bl m0).nn'
  have k0 := lk_nn c C
  set K := lk c C * (1 + 9 * (C * Λ) / 4 + 2 * Λ) with hK
  have K0 : 0 ≤ K := by positivity
  set δ := ε / (K + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have hKδ : K * δ ≤ ε := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨lk c C * (9 * (C * Λ) * (2 / (4 * δ ^ 2)) / (4 * δ) + 2 * Λ * (1 / (4 * δ))), by positivity, ?_⟩
  intro E _ _ _ _ _ σ hσ q hq hq1
  have := hσ.prob
  have hd := dv_nonneg σ q
  set r := ‖mn σ‖ ^ 2 with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 := hσ.ball.mn_sq_le
  have sr : √r = ‖mn σ‖ := Real.sqrt_sq (norm_nonneg _)
  have hrq : |r - q| ≤ dv σ q := hσ.ball.mn_dv q
  have d1 : dv σ r ≤ 2 * dv σ q := by
    have := hσ.ball.dv_tri r q
    rw [abs_sub_comm] at this; linarith
  have b1 : |(rw1 E ch).inf σ - Psi π h r| ≤ lk c C * (δ + 9 * (C * Λ) * (δ ^ 2 + dv σ r / (4 * δ ^ 2)) / (4 * δ)) := by
    rw [inf_eq ch hσ, Psi, ← integral_sub (inf_mark_int ch hσ) (T.psi_in ch.meas r).integral_prod_left]
    refine avg_bd fun m => ?_
    rw [sr]; exact T.mark hσ m δ0
  have b2 := T.psi_lip (π := π) ch.meas r0 r1 hq hq1
  have b3 : √|r - q| ≤ δ + dv σ q / (4 * δ) :=
    (lin_sqrt (abs_nonneg _) δ0).trans (add_le_add le_rfl (div_le_div_of_nonneg_right hrq (by positivity)))
  have b4 : |(rw1 E ch).inf σ - Psi π h q| ≤ lk c C * (δ + 9 * (C * Λ) * (δ ^ 2 + 2 * dv σ q / (4 * δ ^ 2)) / (4 * δ)) +
      lk c C * (2 * Λ * (δ + dv σ q / (4 * δ))) := by
    refine (abs_sub_le _ (Psi π h r) _).trans (add_le_add (b1.trans ?_) (b2.trans ?_))
    · gcongr
    · gcongr
  refine b4.trans ?_
  have e : lk c C * (δ + 9 * (C * Λ) * (δ ^ 2 + 2 * dv σ q / (4 * δ ^ 2)) / (4 * δ)) + lk c C * (2 * Λ * (δ + dv σ q / (4 * δ))) =
      K * δ + lk c C * (9 * (C * Λ) * (2 / (4 * δ ^ 2)) / (4 * δ) + 2 * Λ * (1 / (4 * δ))) * dv σ q - lk c C * (9 * (C * Λ) / 4 - 9 * (C * Λ) / 4) * δ := by
    rw [hK]; field_simp; ring
  rw [e]; linarith

end Tam
end Full
