import Full.Mo3
import Mathlib.MeasureTheory.Measure.SeparableMeasure
/-! **A countable list of densities** that approximates every density of finite entropy in relative entropy. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s : ℝ → ℝ}

/-- Densities between two positive constants. -/
structure Bdd (s : ℝ → ℝ) : Prop where
  meas : Measurable s
  one : ∫ x, s x ∂g1 = 1
  bd : ∃ c C : ℝ, 0 < c ∧ ∀ x, c ≤ s x ∧ s x ≤ C

/-- The measure `(1 + x²) γ`. -/
def gw : Measure ℝ := g1.withDensity fun x => ENNReal.ofReal (1 + x ^ 2)

theorem sq1_int : Integrable (fun x : ℝ => 1 + x ^ 2) g1 := (integrable_const 1).add ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)

instance gw_fin : IsFiniteMeasure gw := isFiniteMeasure_withDensity_ofReal sq1_int.2

theorem gw_int {g : ℝ → ℝ} : Integrable g gw ↔ Integrable (fun x => (1 + x ^ 2) * g x) g1 := by
  rw [gw, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem gw_eq (g : ℝ → ℝ) : ∫ x, g x ∂gw = ∫ x, (1 + x ^ 2) * g x ∂g1 := by
  rw [gw, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Truncation to `[1/B, B]`. -/
def clp (B x : ℝ) : ℝ := max (1 / B) (min x B)

theorem clp_rng {B : ℝ} (hB : 1 ≤ B) (x : ℝ) : 1 / B ≤ clp B x ∧ clp B x ≤ B := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem clp_lip (B x y : ℝ) : |clp B x - clp B y| ≤ |x - y| :=
  by
  have a := abs_max_sub_max_le_max (1 / B) (min x B) (1 / B) (min y B)
  have b := abs_min_sub_min_le_max x B y B
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min x B - min y B))] at a
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] at b
  exact a.trans b

theorem clp_idem {B : ℝ} (hB : 1 ≤ B) (x : ℝ) : clp B (clp B x) = clp B x := by
  obtain ⟨a, b⟩ := clp_rng hB x
  conv_lhs => rw [clp, min_eq_left b, max_eq_right a]

theorem clp_meas (B : ℝ) : Measurable (clp B) := by unfold clp; fun_prop

instance one_top : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩

/-- Dense sequence of integrable functions for the weight `1 + x²`. -/
def dsq (j : ℕ) : ℝ → ℝ := (TopologicalSpace.denseSeq (Lp ℝ 1 gw) j : Lp ℝ 1 gw)

theorem dsq_meas (j : ℕ) : Measurable (dsq j) := (Lp.stronglyMeasurable _).measurable

theorem dsq_near {g : ℝ → ℝ} (hg : Integrable g gw) {ε : ℝ} (hε : 0 < ε) : ∃ j, Integrable (fun x => dsq j x - g x) gw ∧ ∫ x, |dsq j x - g x| ∂gw < ε := by
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 gw)).exists_dist_lt (hg.toL1 g) hε
  refine ⟨j, (L1.integrable_coeFn _).sub hg, ?_⟩
  rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm] at hj
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hj
  filter_upwards [Lp.coeFn_sub (TopologicalSpace.denseSeq (Lp ℝ 1 gw) j) (hg.toL1 g), hg.coeFn_toL1] with x a b
  rw [a, Pi.sub_apply, b]; rfl

/-- **The list of densities.** -/
def sfu (k : ℕ) (x : ℝ) : ℝ := clp (k.unpair.2 + 1) (dsq k.unpair.1 x) / ∫ y, clp (k.unpair.2 + 1) (dsq k.unpair.1 y) ∂g1

theorem clp_int {B : ℝ} (hB : 1 ≤ B) {g : ℝ → ℝ} (mg : Measurable g) : Integrable (fun x => clp B (g x)) g1 :=
  Integrable.of_bound ((clp_meas B).comp mg).aestronglyMeasurable B (Eventually.of_forall fun x => by
    obtain ⟨a, b⟩ := clp_rng hB (g x)
    have : 0 < 1 / B := by positivity
    rw [Real.norm_of_nonneg (by linarith)]; exact b)

theorem clp_mean {B : ℝ} (hB : 1 ≤ B) {g : ℝ → ℝ} (mg : Measurable g) : 1 / B ≤ ∫ x, clp B (g x) ∂g1 ∧ ∫ x, clp B (g x) ∂g1 ≤ B := by
  have i := clp_int hB mg
  constructor
  · simpa using integral_mono (integrable_const (1 / B)) i fun x => (clp_rng hB (g x)).1
  · simpa using integral_mono i (integrable_const B) fun x => (clp_rng hB (g x)).2

theorem nrm_bdd {B : ℝ} (hB : 1 ≤ B) {g : ℝ → ℝ} (mg : Measurable g) : Bdd fun x => clp B (g x) / ∫ y, clp B (g y) ∂g1 := by
  have B0 : 0 < 1 / B := by positivity
  obtain ⟨m1, m2⟩ := clp_mean hB mg
  have Z := B0.trans_le m1
  refine ⟨((clp_meas B).comp mg).div_const _, by rw [integral_div, div_self Z.ne'], 1 / B / B, B / (1 / B), by positivity, fun x => ?_⟩
  obtain ⟨a, b⟩ := clp_rng hB (g x)
  exact ⟨div_le_div₀ (B0.le.trans a) a Z m2, div_le_div₀ (by linarith) b B0 m1⟩

theorem sfu_bdd (k : ℕ) : Bdd (sfu k) := nrm_bdd (by linarith [Nat.cast_nonneg (α := ℝ) k.unpair.2]) (dsq_meas _)

/-- Integrals over the set where `f` is large tend to zero. -/
theorem tail0 {F : ℝ → ℝ} (mf : Measurable f) (hF : Integrable F g1) : Tendsto (fun B : ℕ => ∫ x, {x | (B : ℝ) < f x}.indicator F x ∂g1) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := g1) (F := fun (B : ℕ) x => {x | (B : ℝ) < f x}.indicator F x) (f := fun _ => 0) (fun x => ‖F x‖)
    (fun B => (hF.indicator (measurableSet_lt measurable_const mf)).aestronglyMeasurable) hF.norm (fun B => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (f x)] with B hB
      rw [indicator_of_notMem]; exact not_lt.mpr hB))
  simpa using this

theorem log_near {B a b : ℝ} (hB : 0 < B) (ha : 1 / B ≤ a) (hb : 1 / B ≤ b) : Real.log a - Real.log b ≤ B * |a - b| := by
  have B0 : 0 < 1 / B := by positivity
  have a0 := B0.trans_le ha
  have b0 := B0.trans_le hb
  rw [← Real.log_div a0.ne' b0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos a0 b0)).trans ?_
  have e : a / b - 1 = (a - b) * (1 / b) := by field_simp
  have : 1 / b ≤ B := by rw [div_le_iff₀ b0]; rw [div_le_iff₀ hB] at hb; linarith
  rw [e]
  calc (a - b) * (1 / b) ≤ |a - b| * (1 / b) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |a - b| * B := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- Densities of finite entropy. -/
structure Dns (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  int : Integrable f g1
  one : ∫ x, f x ∂g1 = 1
  ent : Integrable (fun x => klFun (f x)) g1
  two : Integrable (fun x => x ^ 2 * f x) g1

theorem Cls.dns (C : Cls f) : Dns f := ⟨C.meas, C.nn, C.int0, C.one, C.ent, C.int2⟩

theorem Dns.flog (D : Dns f) : Integrable (fun x => f x * Real.log (f x)) g1 :=
  ((D.ent.add D.int).sub (integrable_const 1)).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.sub_apply, klFun]; ring)

/-- The relative entropy `∫ f log (f / s) dγ`. -/
def rel (f s : ℝ → ℝ) : ℝ := ∫ x, f x * (Real.log (f x) - Real.log (s x)) ∂g1

theorem Dns.rel_int (D : Dns f) (S : Bdd s) : Integrable (fun x => f x * (Real.log (f x) - Real.log (s x))) g1 := by
  obtain ⟨c, C, c0, h⟩ := S.bd
  have : Integrable (fun x => f x * Real.log (s x)) g1 := by
    refine (D.int.norm.mul_const (|Real.log c| + |Real.log C|)).mono' (D.meas.mul (Real.measurable_log.comp S.meas)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have s0 := c0.trans_le (h x).1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [Real.log_le_log c0 (h x).1, neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [Real.log_le_log s0 (h x).2, le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  exact (D.flog.sub this).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)

theorem Dns.gint (D : Dns f) : Integrable f gw := gw_int.mpr ((D.int.add D.two).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring))

theorem gw_one (g : ℝ → ℝ) (h : Integrable g gw) (nn : ∀ x, 0 ≤ g x) : Integrable g g1 ∧ ∫ x, g x ∂g1 ≤ ∫ x, g x ∂gw := by
  have i := gw_int.mp h
  have m : AEStronglyMeasurable g g1 := by
    have : AEStronglyMeasurable (fun x : ℝ => (1 + x ^ 2)⁻¹ * ((1 + x ^ 2) * g x)) g1 := (by fun_prop : Measurable fun x : ℝ => (1 + x ^ 2)⁻¹).aestronglyMeasurable.mul i.1
    refine this.congr (Eventually.of_forall fun x => ?_)
    have : 1 + x ^ 2 ≠ 0 := by positivity
    simp only; field_simp
  have le (x : ℝ) : g x ≤ (1 + x ^ 2) * g x := by nlinarith [mul_nonneg (sq_nonneg x) (nn x)]
  have i' : Integrable g g1 := i.mono' m (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (nn x)]; exact le x)
  exact ⟨i', by rw [gw_eq]; exact integral_mono i' i le⟩

/-- **The list approximates every density of finite entropy**, with bounded second moments. -/
theorem sfu_dense (D : Dns f) : ∃ M, ∀ ε > 0, ∃ k, rel f (sfu k) ≤ ε ∧ ∫ x, x ^ 2 * sfu k x ∂g1 ≤ M := by
  set M0 := ∫ x, x ^ 2 * f x ∂g1
  refine ⟨4 * (M0 + 3), fun ε hε => ?_⟩
  -- the level
  obtain ⟨b, b1, b2, b3⟩ : ∃ b : ℕ, (1 : ℝ) / (b + 1) ≤ ε / 8 ∧ ∫ x, {x | ((b + 1 : ℕ) : ℝ) < f x}.indicator (fun x => f x * Real.log (f x)) x ∂g1 ≤ ε / 8 ∧ ∫ x, {x | ((b + 1 : ℕ) : ℝ) < f x}.indicator f x ∂g1 ≤ 1 / 2 := by
    have a1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds (show (0:ℝ) < ε / 8 by positivity))
    have a2 := ((tail0 D.meas D.flog).comp (tendsto_add_atTop_nat 1)).eventually (ge_mem_nhds (show (0:ℝ) < ε / 8 by positivity))
    have a3 := ((tail0 D.meas D.int).comp (tendsto_add_atTop_nat 1)).eventually (ge_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))
    obtain ⟨b, h1, h2, h3⟩ := (a1.and (a2.and a3)).exists
    exact ⟨b, h1, h2, h3⟩
  set B : ℝ := (b : ℝ) + 1 with hB
  have eB : ((b + 1 : ℕ) : ℝ) = B := by push_cast; rfl
  rw [eB] at b2 b3
  have B1 : 1 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have B0 : 0 < B := by linarith
  -- the second level
  obtain ⟨K, k1⟩ : ∃ K : ℕ, ∫ x, {x | (K : ℝ) < f x}.indicator f x ∂g1 ≤ ε / (8 * B ^ 2) := ((tail0 D.meas D.int).eventually (ge_mem_nhds (show (0:ℝ) < ε / (8 * B ^ 2) by positivity))).exists
  set η : ℝ := min (1 / 4) (min (ε / 8) (ε / (8 * B * (K + 1)))) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 / 4 := min_le_left _ _
  have η2 : η ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ ε / (8 * B * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set T : ℝ → ℝ := fun x => clp B (f x) with hT
  have mT : Measurable T := (clp_meas B).comp D.meas
  have Tn (x : ℝ) := clp_rng B1 (f x)
  have B0' : 0 < 1 / B := by positivity
  have iT : Integrable T gw := Integrable.of_bound mT.aestronglyMeasurable B (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (B0'.le.trans (Tn x).1)]; exact (Tn x).2)
  obtain ⟨j, j1, j2⟩ := dsq_near iT η0
  set g : ℝ → ℝ := fun x => clp B (dsq j x) with hg
  have mg : Measurable g := (clp_meas B).comp (dsq_meas j)
  have gn (x : ℝ) := clp_rng B1 (dsq j x)
  have dgT (x : ℝ) : |g x - T x| ≤ |dsq j x - T x| := by
    have := clp_lip B (dsq j x) (T x)
    rwa [hT, clp_idem B1] at this
  have ig : Integrable (fun x => |g x - T x|) gw := j1.abs.mono' (mg.sub mT).abs.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact dgT x)
  have dw : ∫ x, |g x - T x| ∂gw ≤ η := (integral_mono ig j1.abs dgT).trans j2.le
  obtain ⟨ig1, dg1⟩ := gw_one _ ig fun x => abs_nonneg _
  have dg := dg1.trans dw
  have dq : ∫ x, x ^ 2 * |g x - T x| ∂g1 ≤ η := by
    refine le_trans ?_ dw
    rw [gw_eq]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (gw_int.mp ig) (Eventually.of_forall fun x => ?_)
    simp only; nlinarith [abs_nonneg (g x - T x)]
  have iT1 : Integrable T g1 := clp_int B1 D.meas
  have igg : Integrable g g1 := clp_int B1 (dsq_meas j)
  set Z := ∫ x, g x ∂g1 with hZ
  have Tf (x : ℝ) : T x ≤ f x + 1 / B := max_le (by linarith [D.nn x]) ((min_le_left _ _).trans (by linarith))
  have fT (x : ℝ) : f x - {x | B < f x}.indicator f x ≤ T x := by
    by_cases h : x ∈ {x | B < f x}
    · rw [indicator_of_mem h, sub_self]; exact B0'.le.trans (Tn x).1
    · rw [indicator_of_notMem h, sub_zero]; exact le_max_of_le_right (le_min le_rfl (not_lt.mp h))
  have iB : Integrable ({x | B < f x}.indicator f) g1 := D.int.indicator (measurableSet_lt measurable_const D.meas)
  have T1 : ∫ x, T x ∂g1 ≤ 1 + 1 / B := by
    have := integral_mono iT1 (D.int.add (integrable_const (1 / B))) Tf
    rw [integral_add' D.int (integrable_const _), D.one] at this
    simpa using this
  have T2 : 1 / 2 ≤ ∫ x, T x ∂g1 := by
    have := integral_mono (D.int.sub iB) iT1 fT
    rw [integral_sub' D.int iB, D.one] at this
    linarith
  have ZT : |Z - ∫ x, T x ∂g1| ≤ η := by
    rw [hZ, ← integral_sub igg iT1]
    exact (abs_integral_le_integral_abs).trans dg
  have ZT := abs_le.mp ZT
  have Z1 : Z ≤ 1 + 1 / B + η := by linarith
  have Z2 : 1 / 4 ≤ Z := by linarith
  have Z0 : 0 < Z := by linarith
  have es : sfu (Nat.pair j b) = fun x => g x / Z := by
    funext x
    simp only [sfu, Nat.unpair_pair]
    rfl
  have S := sfu_bdd (Nat.pair j b)
  refine ⟨Nat.pair j b, ?_, ?_⟩
  · -- relative entropy
    have i1 := D.rel_int S
    have iF : Integrable ({x | B < f x}.indicator fun x => f x * Real.log (f x)) g1 := D.flog.indicator (measurableSet_lt measurable_const D.meas)
    have iK : Integrable ({x | (K:ℝ) < f x}.indicator f) g1 := D.int.indicator (measurableSet_lt measurable_const D.meas)
    have i2 : Integrable (fun x => {x | B < f x}.indicator (fun x => f x * Real.log (f x)) x + (B * K * |g x - T x| + B ^ 2 * {x | (K:ℝ) < f x}.indicator f x) + f x * Real.log Z) g1 :=
      (iF.add ((ig1.const_mul _).add (iK.const_mul _))).add (D.int.mul_const _)
    have pt (x : ℝ) : f x * (Real.log (f x) - Real.log (sfu (Nat.pair j b) x)) ≤ {x | B < f x}.indicator (fun x => f x * Real.log (f x)) x + (B * K * |g x - T x| + B ^ 2 * {x | (K:ℝ) < f x}.indicator f x) + f x * Real.log Z := by
      have g0 : 0 < g x := B0'.trans_le (gn x).1
      have t0 : 0 < T x := B0'.trans_le (Tn x).1
      have f0 := D.nn x
      rw [es]
      simp only
      rw [Real.log_div g0.ne' Z0.ne']
      have a1 : f x * (Real.log (f x) - Real.log (T x)) ≤ {x | B < f x}.indicator (fun x => f x * Real.log (f x)) x := by
        by_cases h : x ∈ {x | B < f x}
        · rw [indicator_of_mem h]
          have h : B < f x := h
          have eT : T x = B := by simp only [hT, clp]; rw [min_eq_right h.le, max_eq_right]; rw [div_le_iff₀ B0]; nlinarith
          rw [eT]
          have := Real.log_nonneg B1
          exact mul_le_mul_of_nonneg_left (by linarith) f0
        · rw [indicator_of_notMem h]
          rcases f0.eq_or_lt with h0 | h0
          · rw [← h0, zero_mul]
          · have : f x ≤ T x := le_max_of_le_right (le_min le_rfl (not_lt.mp h))
            exact mul_nonpos_of_nonneg_of_nonpos f0 (sub_nonpos.mpr (Real.log_le_log h0 this))
      have a2 : f x * (Real.log (T x) - Real.log (g x)) ≤ B * K * |g x - T x| + B ^ 2 * {x | (K:ℝ) < f x}.indicator f x := by
        have l := log_near B0 (Tn x).1 (gn x).1
        rw [abs_sub_comm] at l
        have l' := mul_le_mul_of_nonneg_left l f0
        refine l'.trans ?_
        by_cases h : x ∈ {x | (K:ℝ) < f x}
        · rw [indicator_of_mem h]
          have : |g x - T x| ≤ B := by rw [abs_le]; constructor <;> linarith [(gn x).1, (gn x).2, (Tn x).1, (Tn x).2]
          have h1 := mul_le_mul_of_nonneg_left this (mul_nonneg f0 B0.le)
          have h2 : 0 ≤ B * K * |g x - T x| := by positivity
          nlinarith
        · rw [indicator_of_notMem h, mul_zero, add_zero]
          have := mul_le_mul_of_nonneg_right (not_lt.mp h) (mul_nonneg B0.le (abs_nonneg (g x - T x)))
          linarith
      linarith
    have j1 : Integrable (fun x => B * K * |g x - T x| + B ^ 2 * {x | (K:ℝ) < f x}.indicator f x) g1 := (ig1.const_mul _).add (iK.const_mul _)
    have j2 : Integrable (fun x => {x | B < f x}.indicator (fun x => f x * Real.log (f x)) x + (B * K * |g x - T x| + B ^ 2 * {x | (K:ℝ) < f x}.indicator f x)) g1 := iF.add j1
    refine (integral_mono i1 i2 pt).trans ?_
    rw [integral_add j2 (D.int.mul_const _), integral_add iF j1, integral_add (ig1.const_mul _) (iK.const_mul _),
      integral_const_mul, integral_const_mul, integral_mul_const, D.one, one_mul]
    have c1 : Real.log Z ≤ 1 / B + η := (Real.log_le_sub_one_of_pos Z0).trans (by linarith)
    have c2 : B * K * ∫ x, |g x - T x| ∂g1 ≤ ε / 8 := by
      calc B * K * ∫ x, |g x - T x| ∂g1 ≤ B * K * (ε / (8 * B * (K + 1))) := mul_le_mul_of_nonneg_left (dg.trans η3) (by positivity)
        _ = ε / 8 * (K / (K + 1)) := by field_simp
        _ ≤ ε / 8 * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith) (by positivity)
        _ = ε / 8 := mul_one _
    have c3 : B ^ 2 * ∫ x, {x | (K:ℝ) < f x}.indicator f x ∂g1 ≤ ε / 8 := by
      calc _ ≤ B ^ 2 * (ε / (8 * B ^ 2)) := mul_le_mul_of_nonneg_left k1 (by positivity)
        _ = ε / 8 := by field_simp
    linarith
  · -- second moment
    rw [es]
    have B' : 1 / B ≤ 1 := by rw [div_le_one B0]; exact B1
    have ix : Integrable (fun x : ℝ => x ^ 2) g1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have x1 : ∫ x : ℝ, x ^ 2 ∂g1 = 1 := by
      have := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      simpa [variance_id_gaussianReal] using this.symm
    have iq : Integrable (fun x => x ^ 2 * |g x - T x|) g1 := (gw_int.mp ig).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith [abs_nonneg (g x - T x)])
    have pt (x : ℝ) : x ^ 2 * (g x / Z) ≤ 4 * (x ^ 2 * f x + x ^ 2 + x ^ 2 * |g x - T x|) := by
      have g0 : 0 < g x := B0'.trans_le (gn x).1
      have a : g x / Z ≤ 4 * g x := by rw [div_le_iff₀ Z0]; nlinarith
      have b : g x ≤ f x + 1 + |g x - T x| := by linarith [Tf x, le_abs_self (g x - T x)]
      have := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4))) (sq_nonneg x)
      linarith
    have k1 : Integrable (fun x => x ^ 2 * f x + x ^ 2) g1 := D.two.add ix
    have k2 : Integrable (fun x => x ^ 2 * f x + x ^ 2 + x ^ 2 * |g x - T x|) g1 := k1.add iq
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (k2.const_mul 4) (Eventually.of_forall pt)).trans ?_
    · have := (B0'.trans_le (gn x).1).le
      positivity
    · rw [integral_const_mul, integral_add k1 iq, integral_add D.two ix, x1]
      linarith
end Full
