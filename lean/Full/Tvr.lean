import Full.Grw
/-! **A small gain of entropy means a small change of the predictive density.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem kl_breg {z w : ℝ} (hz : 0 ≤ z) (hw : 0 < w) : klFun w + (z - w) * Real.log w + (√z - √w) ^ 2 ≤ klFun z := by
  have sw := Real.sq_sqrt hw.le
  have sz := Real.sq_sqrt hz
  have w0 := Real.sqrt_pos.mpr hw
  rcases hz.eq_or_lt with rfl | z0
  · simp only [klFun, Real.sqrt_zero]; nlinarith
  · have s0 := Real.sqrt_pos.mpr z0
    have a := Real.one_sub_inv_le_log_of_pos (div_pos s0 w0)
    rw [Real.log_div s0.ne' w0.ne', Real.log_sqrt hz, Real.log_sqrt hw.le, inv_div] at a
    have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * √z ^ 2)
    have c : 2 * √z ^ 2 * (1 - √w / √z) = 2 * √z ^ 2 - 2 * √z * √w := by field_simp
    rw [c, sz] at b
    simp only [klFun]
    nlinarith

theorem abs_hell {z w δ : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hδ : 0 < δ) : |z - w| ≤ (√z - √w) ^ 2 / (2 * δ) + δ * (z + w) := by
  have sw := Real.sq_sqrt hw
  have sz := Real.sq_sqrt hz
  have e : z - w = (√z - √w) * (√z + √w) := by nlinarith
  have k (x y : ℝ) : x * y ≤ x ^ 2 / (2 * δ) + δ * (y ^ 2 / 2) := by
    have : x ^ 2 / (2 * δ) + δ * (y ^ 2 / 2) - x * y = (x - δ * y) ^ 2 / (2 * δ) := by field_simp; ring
    have h2 : 0 ≤ (x - δ * y) ^ 2 / (2 * δ) := by positivity
    linarith
  have h3 : δ * ((√z + √w) ^ 2 / 2) ≤ δ * (z + w) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (√z - √w)]) hδ.le
  rw [abs_le]; constructor
  · have := k (-(√z - √w)) (√z + √w)
    rw [neg_sq] at this; rw [e]; linarith
  · rw [e]; exact (k _ _).trans (by linarith)

/-- Mean distance from the mean for a variable of small entropy gain. -/
theorem br_int {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {z : Y → ℝ} {w δ : ℝ} (mz : Measurable z) (hz : ∀ y, 0 ≤ z y) (iz : Integrable z μ)
    (hw : ∫ y, z y ∂μ = w) (hδ : 0 < δ) :
    ∫⁻ y, ENNReal.ofReal |z y - w| ∂μ + ENNReal.ofReal (klFun w / (2 * δ)) ≤ ∫⁻ y, ENNReal.ofReal (klFun (z y) / (2 * δ)) ∂μ + ENNReal.ofReal (2 * δ * w) := by
  have w0 : 0 ≤ w := hw ▸ integral_nonneg hz
  have mk : Measurable fun y => klFun (z y) := measurable_klFun.comp mz
  rcases w0.eq_or_lt with h0 | h0
  · have a := (integral_eq_zero_iff_of_nonneg hz iz).mp (hw.trans h0.symm)
    have e1 : ∫⁻ y, ENNReal.ofReal |z y - w| ∂μ = 0 := by
      rw [lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [a] with y hy
      rw [hy, ← h0]; simp
    have e2 : ∫⁻ y, ENNReal.ofReal (klFun (z y) / (2 * δ)) ∂μ = ENNReal.ofReal (klFun w / (2 * δ)) := by
      rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (klFun w / (2 * δ))) (a.mono fun y hy => by simp only; rw [hy, ← h0]; rfl)]; simp
    rw [e1, e2, zero_add]; exact le_self_add
  by_cases ik : Integrable (fun y => klFun (z y)) μ
  swap
  · have : ∫⁻ y, ENNReal.ofReal (klFun (z y) / (2 * δ)) ∂μ = ⊤ := by
      by_contra hc
      refine ik ?_
      have i : Integrable (fun y => klFun (z y) / (2 * δ)) μ := (lintegral_ofReal_ne_top_iff_integrable (mk.div_const _).aestronglyMeasurable (Eventually.of_forall fun y => div_nonneg (klFun_nonneg (hz y)) (by positivity))).mp hc
      refine (i.mul_const (2 * δ)).congr (Eventually.of_forall fun y => ?_)
      simp only; field_simp
    rw [this, top_add]; exact le_top
  have pt (y : Y) : |z y - w| + (klFun w / (2 * δ) + Real.log w / (2 * δ) * (z y - w)) ≤ klFun (z y) / (2 * δ) + δ * (z y + w) := by
    have a := kl_breg (hz y) h0
    have b := abs_hell (hz y) w0 hδ
    have c := div_le_div_of_nonneg_right a (by positivity : 0 ≤ 2 * δ)
    have d : (klFun w + (z y - w) * Real.log w + (√(z y) - √w) ^ 2) / (2 * δ) = klFun w / (2 * δ) + Real.log w / (2 * δ) * (z y - w) + (√(z y) - √w) ^ 2 / (2 * δ) := by ring
    rw [d] at c; linarith
  have i1 : Integrable (fun y => |z y - w|) μ := (iz.sub (integrable_const _)).abs
  have i2 : Integrable (fun y => z y - w) μ := iz.sub (integrable_const _)
  have H := integral_mono (i1.fun_add ((integrable_const _).fun_add (i2.const_mul _))) ((ik.div_const _).fun_add ((iz.fun_add (integrable_const _)).const_mul _)) pt
  rw [integral_add i1 ((integrable_const _).fun_add (i2.const_mul _)), integral_add (integrable_const _) (i2.const_mul _), integral_const_mul, integral_sub iz (integrable_const _), hw,
    integral_add (ik.div_const _) ((iz.fun_add (integrable_const _)).const_mul _), integral_const_mul, integral_add iz (integrable_const _), hw] at H
  simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero] at H
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun _ => abs_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (ik.div_const _) (Eventually.of_forall fun y => div_nonneg (klFun_nonneg (hz y)) (by positivity)),
    ← ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _) (div_nonneg (klFun_nonneg w0) (by positivity)),
    ← ENNReal.ofReal_add (integral_nonneg fun y => div_nonneg (klFun_nonneg (hz y)) (by positivity)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

namespace Ex
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e r : Ex E) {σ : Measure E}

/-- A draw from the posterior law, on average over the data. -/
theorem draw_lint (hσ : Sph σ) {F : E → ℝ≥0∞} (mF : Measurable F) : ∫⁻ y, ∫⁻ v, F v ∂(e.po σ y) ∂(e.law σ) = ∫⁻ v, F v ∂σ := by
  rw [e.law_draw hσ (F := fun q => F q.2) (mF.comp measurable_snd)]
  refine lintegral_congr_ae (hσ.nm.mono fun v hv => ?_)
  have := e.tr_prob hv
  simp

theorem draw_map (hσ : Sph σ) [SFinite σ] [IsMarkovKernel (e.pk σ)] [IsProbabilityMeasure (e.law σ)] : (e.law σ ⊗ₘ e.pk σ).map Prod.snd = σ := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m : Measurable fun p : e.Ω × E => F p.2 := mF.comp measurable_snd
  rw [lintegral_map mF measurable_snd, Measure.lintegral_compProd m]
  exact e.draw_lint hσ mF

theorem draw_int (hσ : Sph σ) {f : E → ℝ} (hf : Integrable f σ) : Integrable (fun y => ∫ v, f v ∂(e.po σ y)) (e.law σ) ∧ ∫ y, ∫ v, f v ∂(e.po σ y) ∂(e.law σ) = ∫ v, f v ∂σ := by
  have := hσ.prob
  have := e.pk_markov hσ
  have := e.law_prob hσ
  have m := e.draw_map hσ
  have i : Integrable (fun p : e.Ω × E => f p.2) (e.law σ ⊗ₘ e.pk σ) := by
    rw [← m] at hf; exact hf.comp_measurable measurable_snd
  refine ⟨i.integral_compProd, ?_⟩
  have h := Measure.integral_compProd i
  refine h.symm.trans ?_
  rw [← m] at hf
  conv_rhs => rw [← m]
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

/-- **Change of the predictive density of `r` caused by the data of `e`.** -/
theorem tv (hσ : Sph σ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ω, ∫⁻ y, ENNReal.ofReal |r.ev (e.po σ y) ω - r.ev σ ω| ∂(e.law σ) ∂r.P ≤ ENNReal.ofReal ((e.av r.inf σ - r.inf σ) / (2 * δ) + 2 * δ) := by
  have := hσ.prob
  have := e.pk_markov hσ
  have := e.law_prob hσ
  have m1 : Measurable fun p : e.Ω × r.Ω => r.ev (e.po σ p.1) p.2 := r.obs_ev e.Ω (e.pk σ)
  have mk : Measurable fun p : e.Ω × r.Ω => ENNReal.ofReal (klFun (r.ev (e.po σ p.1) p.2) / (2 * δ)) := ((measurable_klFun.comp m1).div_const _).ennreal_ofReal
  have H : ∀ᵐ ω ∂r.P, ∫⁻ y, ENNReal.ofReal |r.ev (e.po σ y) ω - r.ev σ ω| ∂(e.law σ) + ENNReal.ofReal (klFun (r.ev σ ω) / (2 * δ)) ≤
      ∫⁻ y, ENNReal.ofReal (klFun (r.ev (e.po σ y) ω) / (2 * δ)) ∂(e.law σ) + ENNReal.ofReal (2 * δ * r.ev σ ω) := by
    filter_upwards [r.good hσ] with ω hω
    obtain ⟨a, b⟩ := e.draw_int hσ hω
    exact br_int (m1.comp measurable_prodMk_right) (fun y => r.ev_nn _ _) a b hδ
  have H2 := lintegral_mono_ae H
  have n0 : 0 ≤ e.av r.inf σ := by
    rw [← e.av_const hσ 0]; exact e.av_mono hσ (Obs.const 0) r.obs_inf fun τ _ => r.inf_nn τ
  have e1 : ∫⁻ ω, ENNReal.ofReal (klFun (r.ev σ ω) / (2 * δ)) ∂r.P = ENNReal.ofReal (r.inf σ / (2 * δ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((r.inf_int hσ).div_const _) (Eventually.of_forall fun ω => div_nonneg (klFun_nonneg (r.ev_nn _ _)) (by positivity)), integral_div]; rfl
  have e2 : ∫⁻ ω, ENNReal.ofReal (2 * δ * r.ev σ ω) ∂r.P = ENNReal.ofReal (2 * δ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((r.ev_int hσ).const_mul _) (Eventually.of_forall fun ω => mul_nonneg (by positivity) (r.ev_nn _ _)), integral_const_mul, r.ev_one hσ, mul_one]
  have e3 : ∫⁻ ω, ∫⁻ y, ENNReal.ofReal (klFun (r.ev (e.po σ y) ω) / (2 * δ)) ∂(e.law σ) ∂r.P = ENNReal.ofReal (e.av r.inf σ / (2 * δ)) := by
    rw [lintegral_lintegral_swap (f := fun ω y => ENNReal.ofReal (klFun (r.ev (e.po σ y) ω) / (2 * δ))) (mk.comp measurable_swap).aemeasurable]
    have a (y : e.Ω) : ∫⁻ ω, ENNReal.ofReal (klFun (r.ev (e.po σ y) ω) / (2 * δ)) ∂r.P = ENNReal.ofReal (r.inf (e.po σ y) / (2 * δ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((r.inf_int (e.po_sph hσ y)).div_const _) (Eventually.of_forall fun ω => div_nonneg (klFun_nonneg (r.ev_nn _ _)) (by positivity)), integral_div]; rfl
    simp_rw [a]
    have mi := e.av_meas hσ r.obs_inf
    have ii : Integrable (fun y => r.inf (e.po σ y)) (e.law σ) := by
      refine Integrable.of_bound mi.aestronglyMeasurable r.J (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (r.inf_nn _)]; exact r.inf_le (e.po_sph hσ y)
    rw [← ofReal_integral_eq_lintegral_ofReal (ii.div_const _) (Eventually.of_forall fun y => div_nonneg (r.inf_nn _) (by positivity)), integral_div, e.law_int hσ]; rfl
  have q1 : Measurable fun ω => ENNReal.ofReal (klFun (r.ev σ ω) / (2 * δ)) := ((measurable_klFun.comp (r.ev_meas σ)).div_const _).ennreal_ofReal
  have q2 : Measurable fun ω => ENNReal.ofReal (2 * δ * r.ev σ ω) := ((r.ev_meas σ).const_mul _).ennreal_ofReal
  rw [lintegral_add_right _ q1, lintegral_add_right _ q2, e1, e2, e3,
    ← ENNReal.ofReal_add (div_nonneg n0 (by positivity)) (by positivity)] at H2
  have f1 : ENNReal.ofReal (r.inf σ / (2 * δ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have H3 := ENNReal.le_sub_of_add_le_right f1 H2
  rw [← ENNReal.ofReal_sub _ (div_nonneg (r.inf_nn _) (by positivity))] at H3
  refine H3.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

/-- Mean of a bounded test function under the predictive law, averaged over the draw used in the test. -/
def tst (b : r.Ω → E → ℝ) (τ : Measure E) : ℝ := ∫ ω, r.ev τ ω * ∫ v, b ω v ∂τ ∂r.P

/-- **Stability of bounded tests.** -/
theorem tst_near (hσ : Sph σ) {b : r.Ω → E → ℝ} (mb : Measurable (Function.uncurry b)) (hb : ∀ ω v, |b ω v| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    |∫ y, r.tst b (e.po σ y) ∂(e.law σ) - r.tst b σ| ≤ (e.av r.inf σ - r.inf σ) / (2 * δ) + 2 * δ := by
  have := hσ.prob
  have := e.pk_markov hσ
  have := e.law_prob hσ
  have m1 : Measurable fun p : e.Ω × r.Ω => r.ev (e.po σ p.1) p.2 := r.obs_ev e.Ω (e.pk σ)
  have m0 : Measurable fun p : e.Ω × r.Ω => r.ev σ p.2 := (r.ev_meas σ).comp measurable_snd
  have m2 : Measurable fun p : e.Ω × r.Ω => ∫ v, b p.2 v ∂(e.po σ p.1) := by
    let κ' : Kernel (e.Ω × r.Ω) E := (e.pk σ).comap Prod.fst measurable_fst
    have h : StronglyMeasurable fun q : (e.Ω × r.Ω) × E => b q.1.2 q.2 := (mb.comp (by fun_prop : Measurable fun q : (e.Ω × r.Ω) × E => (q.1.2, q.2))).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := κ')).measurable
  have bd (y : e.Ω) (ω : r.Ω) : |∫ v, b ω v ∂(e.po σ y)| ≤ 1 := by
    have := (e.po_sph hσ y).prob
    have h := norm_integral_le_of_norm_le (μ := e.po σ y) (f := b ω) (integrable_const 1) (Eventually.of_forall fun v => hb ω v)
    simpa using h
  have T := e.tv r hσ hδ
  have gp : 0 ≤ (e.av r.inf σ - r.inf σ) / (2 * δ) + 2 * δ := by
    have := e.inf_grow r hσ
    have := div_nonneg (sub_nonneg.mpr this) (by positivity : 0 ≤ 2 * δ)
    linarith
  -- integrability on the product
  have j1 : Integrable (fun p : e.Ω × r.Ω => r.ev (e.po σ p.1) p.2) ((e.law σ).prod r.P) := by
    rw [integrable_prod_iff m1.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => r.ev_int (e.po_sph hσ y), (integrable_const (1:ℝ)).congr (Eventually.of_forall fun y => ?_)⟩
    simp_rw [Real.norm_of_nonneg (r.ev_nn _ _)]; exact (r.ev_one (e.po_sph hσ y)).symm
  have j0 : Integrable (fun p : e.Ω × r.Ω => r.ev σ p.2) ((e.law σ).prod r.P) := (r.ev_int hσ).comp_snd _
  have jb {g : e.Ω × r.Ω → ℝ} (hg : Integrable g ((e.law σ).prod r.P)) : Integrable (fun p => g p * ∫ v, b p.2 v ∂(e.po σ p.1)) ((e.law σ).prod r.P) :=
    hg.mul_bdd (c := 1) m2.aestronglyMeasurable (Eventually.of_forall fun p => bd p.1 p.2)
  have s1 : ∫ y, r.tst b (e.po σ y) ∂(e.law σ) = ∫ p, r.ev (e.po σ p.1) p.2 * ∫ v, b p.2 v ∂(e.po σ p.1) ∂((e.law σ).prod r.P) := (integral_prod _ (jb j1)).symm
  have s2 : r.tst b σ = ∫ p, r.ev σ p.2 * ∫ v, b p.2 v ∂(e.po σ p.1) ∂((e.law σ).prod r.P) := by
    rw [integral_prod_symm _ (jb j0)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    have mbω : Measurable (b ω) := mb.comp measurable_prodMk_left
    rw [integral_const_mul, (e.draw_int hσ (Integrable.of_bound mbω.aestronglyMeasurable 1 (Eventually.of_forall fun v => hb ω v))).2]
  rw [s1, s2, ← integral_sub (jb j1) (jb j0)]
  have j2 : Integrable (fun p : e.Ω × r.Ω => |r.ev (e.po σ p.1) p.2 - r.ev σ p.2|) ((e.law σ).prod r.P) := (j1.sub j0).abs
  have s3 : ∫ p, |r.ev (e.po σ p.1) p.2 - r.ev σ p.2| ∂((e.law σ).prod r.P) ≤ (e.av r.inf σ - r.inf σ) / (2 * δ) + 2 * δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) j2.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal gp ?_
    have q : Measurable fun p : e.Ω × r.Ω => ENNReal.ofReal |r.ev (e.po σ p.1) p.2 - r.ev σ p.2| := (m1.sub m0).abs.ennreal_ofReal
    rw [lintegral_prod_symm' _ q]
    exact T
  refine (abs_integral_le_integral_abs.trans (integral_mono ((jb j1).sub (jb j0)).abs j2 fun p => ?_)).trans s3
  simp only [Pi.sub_apply]
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bd p.1 p.2)
end Ex
end Full
