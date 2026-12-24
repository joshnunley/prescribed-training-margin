import Full.Exper
import Mathlib.Probability.Kernel.WithDensity
/-! Relative entropy of an experiment: convexity bound, products and the chain rule. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Ex
variable (e e' : Ex E) {ρ : Measure E} {G G' : Measure E → ℝ}

theorem kl_joint (hρ : Sph ρ) : Integrable (fun p : e.Ω × E => klFun (e.L p.1 p.2)) (e.P.prod ρ) := by
  have := hρ.prob
  have hm : Measurable fun p : e.Ω × E => klFun (e.L p.1 p.2) := measurable_klFun.comp e.meas
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨hρ.nm.mono fun v hv => e.ent v hv, ?_⟩
  refine Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_left' (μ := e.P)).aestronglyMeasurable e.J (hρ.nm.mono fun v hv => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))).trans (e.le v hv)
  exact Real.norm_of_nonneg (klFun_nonneg (e.nn ω v))

theorem kl_jensen (hρ : Sph ρ) : ∀ᵐ ω ∂e.P, klFun (e.ev ρ ω) ≤ ∫ v, klFun (e.L ω v) ∂ρ := by
  have := hρ.prob
  filter_upwards [e.good hρ, (e.kl_joint hρ).prod_right_ae] with ω h1 h2
  exact convexOn_klFun.map_integral_le continuous_klFun.continuousOn isClosed_Ici (Eventually.of_forall fun v => e.nn ω v) h1 h2

theorem inf_int (hρ : Sph ρ) : Integrable (fun ω => klFun (e.ev ρ ω)) e.P := by
  have := hρ.prob
  refine (e.kl_joint hρ).integral_prod_left.mono' (measurable_klFun.comp (e.ev_meas ρ)).aestronglyMeasurable
    ((e.kl_jensen hρ).mono fun ω h => ?_)
  rwa [Real.norm_of_nonneg (klFun_nonneg (e.ev_nn ρ ω))]

theorem inf_nn (ρ : Measure E) : 0 ≤ e.inf ρ := integral_nonneg fun ω => klFun_nonneg (e.ev_nn ρ ω)

theorem inf_le (hρ : Sph ρ) : e.inf ρ ≤ e.J := by
  have := hρ.prob
  refine (integral_mono_ae (e.inf_int hρ) (e.kl_joint hρ).integral_prod_left (e.kl_jensen hρ)).trans ?_
  have h := integral_integral_swap (f := fun ω v => klFun (e.L ω v)) (μ := e.P) (ν := ρ) (e.kl_joint hρ)
  rw [h]
  have i : Integrable (fun v => ∫ ω, klFun (e.L ω v) ∂e.P) ρ := (e.kl_joint hρ).integral_prod_right
  refine (integral_mono_ae i (integrable_const e.J) (hρ.nm.mono fun v hv => e.le v hv)).trans (by simp)

/-- Two experiments with independent data given the direction. -/
def mul : Ex E where
  Ω := e.Ω × e'.Ω
  ms := inferInstance
  P := e.P.prod e'.P
  L := fun p v => e.L p.1 v * e'.L p.2 v
  J := e.J + e'.J
  prob := inferInstance
  meas := by
    have h1 := e.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd : Measurable fun p : (e.Ω × e'.Ω) × E => (p.1.1, p.2))
    have h2 := e'.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd : Measurable fun p : (e.Ω × e'.Ω) × E => (p.1.2, p.2))
    exact h1.mul h2
  nn := fun p v => mul_nonneg (e.nn _ v) (e'.nn _ v)
  one := fun v hv => by
    rw [integral_prod_mul (fun ω => e.L ω v) (fun ω => e'.L ω v), e.one v hv, e'.one v hv, one_mul]
  ent := fun v hv => by
    simp_rw [fun p : e.Ω × e'.Ω => kl_mul' (e.nn p.1 v) (e'.nn p.2 v)]
    refine (Integrable.fun_add ((e.int v hv).mul_prod (e'.ent v hv)) ?_).fun_add
      (((e.int v hv).sub (integrable_const 1)).mul_prod ((e'.int v hv).sub (integrable_const 1)))
    simp_rw [mul_comm (e'.L _ v)]
    exact (e.ent v hv).mul_prod (e'.int v hv)
  le := fun v hv => by
    simp_rw [fun p : e.Ω × e'.Ω => kl_mul' (e.nn p.1 v) (e'.nn p.2 v), mul_comm (e'.L _ v)]
    have i1 := (e.int v hv).mul_prod (e'.ent v hv)
    have i2 := (e.ent v hv).mul_prod (e'.int v hv)
    have i3 := ((e.int v hv).sub (integrable_const 1)).mul_prod ((e'.int v hv).sub (integrable_const 1))
    refine (integral_add (i1.fun_add i2) i3).le.trans ?_
    have a1 := integral_prod_mul (μ := e.P) (ν := e'.P) (fun ω => e.L ω v) (fun ω => klFun (e'.L ω v))
    have a2 := integral_prod_mul (μ := e.P) (ν := e'.P) (fun ω => klFun (e.L ω v)) (fun ω => e'.L ω v)
    have a3 := integral_prod_mul (μ := e.P) (ν := e'.P) (fun ω => e.L ω v - 1) (fun ω => e'.L ω v - 1)
    have a4 : ∫ ω, (e.L ω v - 1) ∂e.P = 0 := by rw [integral_sub (e.int v hv) (integrable_const _), e.one v hv]; simp
    rw [integral_add i1 i2, a1, a2, e.one v hv, e'.one v hv]
    refine (add_le_add le_rfl (a3.trans (by rw [a4, zero_mul])).le).trans ?_
    have := e.le v hv
    have := e'.le v hv
    linarith

/-- A pair of data points as a data point of the product experiment. -/
def pr (ω : e.Ω) (ω' : e'.Ω) : (e.mul e').Ω := (ω, ω')

theorem ev_mul (hρ : Sph ρ) : ∀ᵐ ω ∂e.P, ∀ ω', (e.mul e').ev ρ (e.pr e' ω ω') = e.ev ρ ω * e'.ev (e.po ρ ω) ω' := by
  filter_upwards [e.good hρ] with ω h ω'
  exact (e.po_smul h (e'.L ω')).symm

theorem po_mul (hρ : Sph ρ) : ∀ᵐ ω ∂e.P, ∀ ω', 0 < (e.mul e').ev ρ (e.pr e' ω ω') →
    (e.mul e').po ρ (e.pr e' ω ω') = e'.po (e.po ρ ω) ω' := by
  filter_upwards [e.ev_mul e' hρ] with ω h ω' hp
  have h0 := hp
  rw [h ω'] at hp
  have h1 : 0 < e.ev ρ ω := (e.ev_nn ρ ω).lt_of_ne fun h => by rw [← h, zero_mul] at hp; exact lt_irrefl _ hp
  have h2 : 0 < e'.ev (e.po ρ ω) ω' := pos_of_mul_pos_right hp h1.le
  rw [(e.mul e').po_pos h0, e'.po_pos h2, h ω']
  have m1 : Measurable fun v => ENNReal.ofReal ((e.ev ρ ω)⁻¹ * e.L ω v) := ((e.meas_right ω).const_mul _).ennreal_ofReal
  have m2 : Measurable fun v => ENNReal.ofReal ((e'.ev (e.po ρ ω) ω')⁻¹ * e'.L ω' v) := ((e'.meas_right ω').const_mul _).ennreal_ofReal
  have m3 := withDensity_mul ρ m1 m2
  rw [← e.po_pos h1] at m3
  rw [← m3]
  congr 1
  funext v
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr h1.le) (e.nn ω v))]
  congr 1
  change _ * (e.L ω v * e'.L ω' v) = _
  rw [mul_inv]; ring

theorem int_mul {f : (e.mul e').Ω → ℝ} (hf : Integrable f (e.mul e').P) :
    ∫ p, f p ∂(e.mul e').P = ∫ ω, ∫ ω', f (e.pr e' ω ω') ∂e'.P ∂e.P := integral_prod (μ := e.P) (ν := e'.P) f hf

/-- **Chain rule** for averages over the posterior law. -/
theorem av_mul (hρ : Sph ρ) (hG : Obs G) : (e.mul e').av G ρ = e.av (e'.av G) ρ := by
  have := hρ.prob
  rw [av, e.int_mul e' ((e.mul e').av_int hρ hG)]
  refine integral_congr_ae ?_
  filter_upwards [e.ev_mul e' hρ, e.po_mul e' hρ] with ω h1 h2
  rw [av, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
  simp only
  rcases ((e.mul e').ev_nn ρ (e.pr e' ω ω')).eq_or_lt with h0 | h0
  · have := h1 ω'; rw [← h0] at this ⊢
    rw [← mul_assoc, ← this, zero_mul, zero_mul]
  · rw [h2 ω' h0, h1 ω', mul_assoc]

theorem inf_step {σ : Measure E} (hσ : Sph σ) {z : ℝ} (hz : 0 ≤ z) :
    ∫ ω, klFun (z * e.ev σ ω) ∂e.P = klFun z + z * e.inf σ := by
  have := hσ.prob
  simp_rw [fun ω => kl_mul' hz (e.ev_nn σ ω)]
  have i1 := (e.inf_int hσ).const_mul z
  have i2 := (e.ev_int hσ).mul_const (klFun z)
  have i3 : Integrable (fun ω => (z - 1) * (e.ev σ ω - 1)) e.P := (int_sub (e.ev_int hσ) (integrable_const 1)).const_mul (z - 1)
  refine (integral_add (i1.fun_add i2) i3).trans ?_
  have a : ∫ ω, (z - 1) * (e.ev σ ω - 1) ∂e.P = 0 := by
    rw [integral_const_mul]
    have := integral_sub (e.ev_int hσ) (integrable_const (μ := e.P) (1:ℝ))
    rw [e.ev_one hσ] at this
    rw [this]; simp
  rw [a, integral_add i1 i2, integral_const_mul, integral_mul_const, e.ev_one hσ, inf]; ring

end Ex

/-- The entropy of an experiment is an observable of the law. -/
theorem Ex.obs_ev (e : Ex E) (Ω : Type) [MeasurableSpace Ω] (κ : Kernel Ω E) [IsMarkovKernel κ] :
    Measurable fun p : Ω × e.Ω => e.ev (κ p.1) p.2 := by
  let κ' : Kernel (Ω × e.Ω) E := κ.comap Prod.fst measurable_fst
  have h : StronglyMeasurable fun q : (Ω × e.Ω) × E => e.L q.1.2 q.2 :=
    (e.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := κ')).measurable

theorem Ex.obs_inf (e : Ex E) : Obs e.inf := by
  refine ⟨fun Ω _ κ _ => ?_, e.J, fun σ hσ => ?_⟩
  · exact ((measurable_klFun.comp (e.obs_ev Ω κ)).stronglyMeasurable.integral_prod_right' (ν := e.P)).measurable
  · rw [abs_of_nonneg (e.inf_nn σ)]; exact e.inf_le hσ

/-- Integrals of bounded functions are observables. -/
theorem Obs.lin {f : E → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ v, ‖v‖ = 1 → |f v| ≤ B) : Obs fun σ => ∫ v, f v ∂σ := by
  refine ⟨fun Ω _ κ _ => ?_, B, fun σ hσ => ?_⟩
  · have h : StronglyMeasurable fun q : Ω × E => f q.2 := (hf.comp measurable_snd).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := κ)).measurable
  · have := hσ.prob
    have h := norm_integral_le_of_norm_le (μ := σ) (f := f) (integrable_const B) (hσ.nm.mono fun v hv => hB v hv)
    simpa using h

namespace Ex
variable (e e' : Ex E) {ρ : Measure E} {G G' : Measure E → ℝ}

/-- **Chain rule** for the relative entropy. -/
theorem inf_mul (hρ : Sph ρ) : (e.mul e').inf ρ = e.inf ρ + e.av e'.inf ρ := by
  have := hρ.prob
  rw [inf, e.int_mul e' ((e.mul e').inf_int hρ)]
  have h : ∀ᵐ ω ∂e.P, ∫ ω', klFun ((e.mul e').ev ρ (e.pr e' ω ω')) ∂e'.P = klFun (e.ev ρ ω) + e.ev ρ ω * e'.inf (e.po ρ ω) := by
    filter_upwards [e.ev_mul e' hρ] with ω h1
    simp_rw [h1]
    exact e'.inf_step (e.po_sph hρ ω) (e.ev_nn ρ ω)
  rw [integral_congr_ae h, integral_add (e.inf_int hρ) (e.av_int hρ e'.obs_inf), av, inf]

theorem inf_comm (ρ : Measure E) : (e.mul e').inf ρ = (e'.mul e).inf ρ := by
  have h := integral_prod_swap (μ := e'.P) (ν := e.P) (f := fun p : e'.Ω × e.Ω => klFun ((e'.mul e).ev ρ (e'.pr e p.1 p.2)))
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)

/-- Exchanging the order of two experiments. -/
theorem inf_exch (hρ : Sph ρ) : e.inf ρ + e.av e'.inf ρ = e'.inf ρ + e'.av e.inf ρ := by
  rw [← e.inf_mul e' hρ, e.inf_comm e', e'.inf_mul e hρ]

theorem obs_av (hG : Obs G) : Obs (e.av G) := by
  obtain ⟨B, hB⟩ := hG.bd
  refine ⟨fun Ω _ κ _ => ?_, B, fun σ hσ => ?_⟩
  · let κ' : Kernel (Ω × e.Ω) E := κ.comap Prod.fst measurable_fst
    have hm := e.obs_ev Ω κ
    have hs : MeasurableSet {p : Ω × e.Ω | 0 < e.ev (κ p.1) p.2} := measurableSet_lt measurable_const hm
    let f : Ω × e.Ω → E → ℝ≥0∞ := fun p v => ENNReal.ofReal ((e.ev (κ p.1) p.2)⁻¹ * e.L p.2 v)
    have hf : Measurable (Function.uncurry f) :=
      ((hm.comp measurable_fst).inv.mul (e.meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
    classical
    let κ'' : Kernel (Ω × e.Ω) E := Kernel.piecewise hs (κ'.withDensity f) κ'
    have hk (p : Ω × e.Ω) : κ'' p = e.po (κ p.1) p.2 := by
      by_cases h : 0 < e.ev (κ p.1) p.2
      · rw [e.po_pos h, Kernel.piecewise_apply, if_pos (show p ∈ {p : Ω × e.Ω | 0 < e.ev (κ p.1) p.2} from h), Kernel.withDensity_apply _ hf]; rfl
      · rw [e.po_neg h, Kernel.piecewise_apply, if_neg (show p ∉ {p : Ω × e.Ω | 0 < e.ev (κ p.1) p.2} from h)]; rfl
    have : IsMarkovKernel κ'' := ⟨fun p => by rw [hk]; exact e.po_prob _⟩
    have h1 := hG.nice (Ω × e.Ω) κ''
    simp_rw [hk] at h1
    exact ((hm.mul h1).stronglyMeasurable.integral_prod_right' (ν := e.P)).measurable
  · refine (e.av_abs G σ).trans ?_
    rw [← e.av_const hσ B]
    exact e.av_mono hσ hG.abs (Obs.const B) hB

end Ex

theorem kl_sup {y c : ℝ} (hy : 0 ≤ y) (h : ∀ a : ℝ, y * a + 1 - Real.exp a ≤ c) : klFun y ≤ c := by
  rcases hy.eq_or_lt with rfl | h0
  · rw [klFun_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h (Real.log ε)
    rw [Real.exp_log hε] at this; linarith
  · have := h (Real.log y)
    rw [Real.exp_log h0] at this; rw [klFun]; linarith

namespace Ex
variable (e e' : Ex E) {ρ : Measure E} {G G' : Measure E → ℝ}

/-- More data increase the entropy of the next observation. -/
theorem inf_grow (hρ : Sph ρ) : e'.inf ρ ≤ e.av e'.inf ρ := by
  have := hρ.prob
  have := e.pk_markov hρ
  have m1 : Measurable fun p : e.Ω × e'.Ω => e'.ev (e.po ρ p.1) p.2 := e'.obs_ev e.Ω (e.pk ρ)
  have m2 : Measurable fun p : e.Ω × e'.Ω => e.ev ρ p.1 := (e.ev_meas ρ).comp measurable_fst
  have i1 : Integrable (fun p : e.Ω × e'.Ω => e.ev ρ p.1 * klFun (e'.ev (e.po ρ p.1) p.2)) (e.P.prod e'.P) := by
    have hm : Measurable fun p : e.Ω × e'.Ω => e.ev ρ p.1 * klFun (e'.ev (e.po ρ p.1) p.2) := m2.mul (measurable_klFun.comp m1)
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => (e'.inf_int (e.po_sph hρ ω)).const_mul (e.ev ρ ω), ?_⟩
    refine (e.av_int hρ e'.obs_inf).congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [inf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω' => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (e.ev_nn _ _) (klFun_nonneg (e'.ev_nn _ _)))).symm
  have i2 : Integrable (fun p : e.Ω × e'.Ω => e.ev ρ p.1 * e'.ev (e.po ρ p.1) p.2) (e.P.prod e'.P) := by
    have hm : Measurable fun p : e.Ω × e'.Ω => e.ev ρ p.1 * e'.ev (e.po ρ p.1) p.2 := m2.mul m1
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => (e'.ev_int (e.po_sph hρ ω)).const_mul (e.ev ρ ω), ?_⟩
    refine (e.ev_int hρ).congr (Eventually.of_forall fun ω => ?_)
    simp only
    have h1 : ∫ ω', e.ev ρ ω * e'.ev (e.po ρ ω) ω' ∂e'.P = e.ev ρ ω := by
      rw [integral_const_mul, e'.ev_one (e.po_sph hρ ω), mul_one]
    conv_lhs => rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun ω' => (Real.norm_of_nonneg (mul_nonneg (e.ev_nn _ _) (e'.ev_nn _ _))).symm)
  have mid : ∀ᵐ ω' ∂e'.P, ∫ ω, e.ev ρ ω * e'.ev (e.po ρ ω) ω' ∂e.P = e'.ev ρ ω' := by
    filter_upwards [e'.good hρ] with ω' h
    have j : Integrable (Function.uncurry fun (ω : e.Ω) (v : E) => e.L ω v * e'.L ω' v) (e.P.prod ρ) := by
      have hm : Measurable (Function.uncurry fun (ω : e.Ω) (v : E) => e.L ω v * e'.L ω' v) :=
        e.meas.mul ((e'.meas_right ω').comp measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨hρ.nm.mono fun v hv => by simpa [Function.uncurry] using (e.int v hv).mul_const (e'.L ω' v), h.congr (hρ.nm.mono fun v hv => ?_)⟩
      simp only [Function.uncurry]
      have : ∫ ω, e.L ω v * e'.L ω' v ∂e.P = e'.L ω' v := by rw [integral_mul_const, e.one v hv, one_mul]
      conv_lhs => rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun ω => (Real.norm_of_nonneg (mul_nonneg (e.nn ω v) (e'.nn ω' v))).symm)
    have e1 : ∫ ω, e.ev ρ ω * e'.ev (e.po ρ ω) ω' ∂e.P = ∫ ω, ∫ v, e.L ω v * e'.L ω' v ∂ρ ∂e.P :=
      integral_congr_ae ((e.good hρ).mono fun ω hω => e.po_smul hω (e'.L ω'))
    rw [e1, integral_integral_swap j]
    refine integral_congr_ae (hρ.nm.mono fun v hv => ?_)
    simp only
    rw [integral_mul_const, e.one v hv, one_mul]
  have key : ∀ᵐ ω' ∂e'.P, klFun (e'.ev ρ ω') ≤ ∫ ω, e.ev ρ ω * klFun (e'.ev (e.po ρ ω) ω') ∂e.P := by
    filter_upwards [mid, i1.prod_left_ae, i2.prod_left_ae] with ω' h1 h2 h3
    refine kl_sup (e'.ev_nn _ _) fun a => ?_
    have h4 : ∫ ω, (e.ev ρ ω * e'.ev (e.po ρ ω) ω' * a + e.ev ρ ω * (1 - Real.exp a)) ∂e.P ≤
        ∫ ω, e.ev ρ ω * klFun (e'.ev (e.po ρ ω) ω') ∂e.P := by
      refine integral_mono ((h3.mul_const a).fun_add ((e.ev_int hρ).mul_const _)) h2 fun ω => ?_
      have := mul_le_mul_of_nonneg_left (kl_ge (e'.ev_nn (e.po ρ ω) ω') a) (e.ev_nn ρ ω)
      simp only; linarith
    rw [integral_add (h3.mul_const a) ((e.ev_int hρ).mul_const _), integral_mul_const, integral_mul_const, h1, e.ev_one hρ] at h4
    linarith
  refine (integral_mono_ae (e'.inf_int hρ) i1.integral_prod_right key).trans (le_of_eq ?_)
  have h := integral_integral_swap (f := fun ω ω' => e.ev ρ ω * klFun (e'.ev (e.po ρ ω) ω')) (μ := e.P) (ν := e'.P) i1
  rw [← h, av]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [integral_const_mul, inf]

end Ex
end Full
