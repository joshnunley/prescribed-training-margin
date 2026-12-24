import Full.Trg
/-! **Overlaps without side observation do not exceed those with side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {τ τ' ρ σ : Measure E} {p : ℝ}

/-- The spread is controlled by the distance of the overlaps from a constant. -/
theorem Ball.sp_dv (h : Ball τ) (p : ℝ) : sp τ ≤ 16 * dv τ p := by
  have := h.prob
  set m := mn τ with hm
  have i1 := h.dv_int p
  have n1 := mn_norm h
  have i2 : Integrable (fun v => |⟪v, m⟫ - p|) τ := by
    refine Integrable.of_bound (by fun_prop) (1 + |p|) (h.bd.mono fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (inner_le_one hv n1) le_rfl)
  have b1 := h.mn_dv_avg p
  have b2 := h.mn_dv p
  have i3 : Integrable (fun q : E × E => |⟪q.1, m⟫ - p|) (τ.prod τ) := i2.comp_fst τ
  have i4 : Integrable (fun q : E × E => |⟪q.2, m⟫ - p|) (τ.prod τ) := i2.comp_snd τ
  have e3 : ∫ q : E × E, |⟪q.1, m⟫ - p| ∂(τ.prod τ) = ∫ v, |⟪v, m⟫ - p| ∂τ := by rw [integral_fun_fst (f := fun v => |⟪v, m⟫ - p|)]; simp
  have e4 : ∫ q : E × E, |⟪q.2, m⟫ - p| ∂(τ.prod τ) = ∫ v, |⟪v, m⟫ - p| ∂τ := by rw [integral_fun_snd (f := fun v => |⟪v, m⟫ - p|)]; simp
  have pt : ∀ᵐ q ∂(τ.prod τ), ⟪q.2 - m, q.1 - m⟫ ^ 2 ≤ 4 * (((|⟪q.1, q.2⟫ - p| + |⟪q.1, m⟫ - p|) + |⟪q.2, m⟫ - p|) + |‖m‖ ^ 2 - p|) := by
    have a := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ)).ae h.ctr
    have b := (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae h.ctr
    filter_upwards [a, b] with q h1 h2
    have c : |⟪q.2 - m, q.1 - m⟫| ≤ 4 := (abs_real_inner_le_norm _ _).trans ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_two).trans (by norm_num))
    have d : ⟪q.2 - m, q.1 - m⟫ = (⟪q.1, q.2⟫ - p) - (⟪q.1, m⟫ - p) - (⟪q.2, m⟫ - p) + (‖m‖ ^ 2 - p) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm q.1 q.2, real_inner_comm q.1 m]; ring
    have e : |⟪q.2 - m, q.1 - m⟫| ≤ ((|⟪q.1, q.2⟫ - p| + |⟪q.1, m⟫ - p|) + |⟪q.2, m⟫ - p|) + |‖m‖ ^ 2 - p| := by
      rw [d]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    rw [← sq_abs, sq]
    exact mul_le_mul c e (abs_nonneg _) (by norm_num)
  have iR := (((i1.fun_add i3).fun_add i4).fun_add (integrable_const |‖m‖ ^ 2 - p|)).const_mul 4
  have iL : Integrable (fun q : E × E => ⟪q.2 - m, q.1 - m⟫ ^ 2) (τ.prod τ) := iR.mono' (by fun_prop) (pt.mono fun q hq => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have e0 : sp τ = ∫ q : E × E, ⟪q.2 - m, q.1 - m⟫ ^ 2 ∂(τ.prod τ) := (integral_prod _ iL).symm
  rw [e0]
  refine (integral_mono_ae iL iR pt).trans ?_
  rw [integral_const_mul, integral_add ((i1.fun_add i3).fun_add i4) (integrable_const _), integral_add (i1.fun_add i3) i4, integral_add i1 i3, e3, e4]
  simp only [integral_const, probReal_univ, one_smul]
  change 4 * (dv τ p + _ + _ + _) ≤ _
  linarith

/-- Projection of a draw on a fixed vector. -/
theorem Ball.lin_dv (h : Ball τ) (p : ℝ) {x : E} (hx : ‖x‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∫ v, |⟪v - mn τ, x⟫| ∂τ ≤ 2 * δ + dv τ p / δ ^ 3 := by
  have := h.prob
  have i1 := h.sq_int x
  have i0 : Integrable (fun v => |⟪v - mn τ, x⟫|) τ := ((h.id_int.sub (integrable_const _)).inner_const x).abs
  have a : ∫ v, |⟪v - mn τ, x⟫| ∂τ ≤ ∫ v, (δ + ⟪v - mn τ, x⟫ ^ 2 / (4 * δ)) ∂τ := integral_mono i0 ((integrable_const _).fun_add (i1.div_const _)) fun v => lin_abs hδ
  rw [integral_add (integrable_const _) (i1.div_const _), integral_div] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  have b : ∫ v, ⟪v - mn τ, x⟫ ^ 2 ∂τ ≤ √(sp τ) := by
    have e : ∫ v, ⟪v - mn τ, x⟫ ^ 2 ∂τ = ⟪x, cv τ x⟫ := by rw [h.cv_inner]; simp_rw [sq]
    rw [e]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (Real.le_sqrt_of_sq_le (h.cv_le_sp hx))))
  have c := lin_sqrt (ε := 4 * δ ^ 2) (sp_nonneg τ) (by positivity)
  have d := h.sp_dv p
  have e : (4 * δ ^ 2 + 16 * dv τ p / (4 * (4 * δ ^ 2))) / (4 * δ) = δ + dv τ p / δ ^ 3 / 4 := by field_simp; ring
  have f : (∫ v, ⟪v - mn τ, x⟫ ^ 2 ∂τ) / (4 * δ) ≤ (4 * δ ^ 2 + 16 * dv τ p / (4 * (4 * δ ^ 2))) / (4 * δ) := by
    refine div_le_div_of_nonneg_right (b.trans (c.trans (add_le_add le_rfl (div_le_div_of_nonneg_right d (by positivity))))) (by positivity)
  have g : 0 ≤ dv τ p / δ ^ 3 := div_nonneg (dv_nonneg _ _) (by positivity)
  linarith

/-- Excess of the overlap over `p`. -/
def exc (p : ℝ) (q : E × E) : ℝ := max (|⟪q.1, q.2⟫| - p) 0

theorem exc_nn (p : ℝ) (q : E × E) : 0 ≤ exc p q := le_max_right _ _
theorem exc_cont (p : ℝ) : Continuous (exc (E := E) p) := by unfold exc; fun_prop
theorem exc_le (hp : 0 ≤ p) {q : E × E} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) : exc p q ≤ 1 := max_le (by linarith [inner_le_one h1 h2]) zero_le_one

/-- Draws from two laws whose own overlaps are near `p`. -/
theorem exc_two (hp : 0 ≤ p) (h : Ball τ) (h' : Ball τ') {δ : ℝ} (hδ : 0 < δ) : Mb (τ.prod τ') (exc p) ((2 * δ + dv τ p / δ ^ 3 + dv τ p) + (2 * δ + dv τ' p / δ ^ 3 + dv τ' p)) := by
  have := h.prob
  have := h'.prob
  set m := mn τ with hm
  set m' := mn τ' with hm'
  have n1 : ‖m‖ ≤ 1 := mn_norm h
  have n2 : ‖m'‖ ≤ 1 := mn_norm h'
  have a := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ')).ae h.bd
  have b := (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ')).ae h'.bd
  have ie : Integrable (exc p) (τ.prod τ') := Integrable.of_bound (exc_cont p).aestronglyMeasurable 1 (by
    filter_upwards [a, b] with q h1 h2
    rw [Real.norm_of_nonneg (exc_nn _ _)]; exact exc_le hp h1 h2)
  have i1 : Integrable (fun q : E × E => |⟪q.1 - m, q.2⟫|) (τ.prod τ') := Integrable.of_bound (by fun_prop) 2 (by
    have a' := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ')).ae h.ctr
    filter_upwards [a', b] with q h1 h2
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_two).trans (by norm_num)))
  have i0 : Integrable (fun v => |⟪v - m', m⟫|) τ' := ((h'.id_int.sub (integrable_const _)).inner_const m).abs
  have i2 : Integrable (fun q : E × E => |⟪q.2 - m', m⟫|) (τ.prod τ') := i0.comp_snd τ
  have pt (q : E × E) : exc p q ≤ |⟪q.1 - m, q.2⟫| + |⟪q.2 - m', m⟫| + (dv τ p + dv τ' p) := by
    have d : ⟪q.1, q.2⟫ = ⟪q.1 - m, q.2⟫ + ⟪q.2 - m', m⟫ + ⟪m', m⟫ := by
      rw [inner_sub_left, inner_sub_left, real_inner_comm m q.2]; ring
    have e : |⟪m', m⟫| ≤ p + (dv τ p + dv τ' p) := by
      have x1 := (abs_le.mp (h.mn_dv p)).2
      have x2 := (abs_le.mp (h'.mn_dv p)).2
      have x3 := abs_real_inner_le_norm m' m
      have x4 := dv_nonneg τ p
      have x5 := dv_nonneg τ' p
      nlinarith [sq_nonneg (‖m'‖ - ‖m‖)]
    refine max_le ?_ (by have := dv_nonneg τ p; have := dv_nonneg τ' p; positivity)
    have f := abs_add_le (⟪q.1 - m, q.2⟫ + ⟪q.2 - m', m⟫) ⟪m', m⟫
    have g := abs_add_le ⟪q.1 - m, q.2⟫ ⟪q.2 - m', m⟫
    rw [d]; linarith
  refine ⟨ie, (integral_mono ie ((i1.fun_add i2).fun_add (integrable_const _)) pt).trans ?_⟩
  rw [integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2, integral_prod_symm _ i1]
  have e2 : ∫ q : E × E, |⟪q.2 - m', m⟫| ∂(τ.prod τ') = ∫ v, |⟪v - m', m⟫| ∂τ' := by rw [integral_fun_snd (f := fun v => |⟪v - m', m⟫|)]; simp
  have e1 : ∫ y, ∫ x, |⟪x - m, y⟫| ∂τ ∂τ' ≤ 2 * δ + dv τ p / δ ^ 3 := by
    have := integral_mono_ae i1.integral_prod_right (integrable_const (2 * δ + dv τ p / δ ^ 3)) (h'.bd.mono fun y hy => h.lin_dv p hy hδ)
    simpa using this
  rw [e2]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [h'.lin_dv p n1 hδ]

/-- Mean excess of the overlap of two draws. -/
def mex (p : ℝ) (σ : Measure E) : ℝ := ∫ q, exc p q ∂(σ.prod σ)

theorem mex_obs (hp : 0 ≤ p) : Obs (E := E) (mex p) := by
  refine ⟨fun Ω _ κ _ => ?_, 1, fun σ hσ => ?_⟩
  · have h : StronglyMeasurable fun q : Ω × (E × E) => exc p q.2 := ((exc_cont p).measurable.comp measurable_snd).stronglyMeasurable
    have := (h.integral_kernel_prod_right' (κ := κ ×ₖ κ)).measurable
    simp_rw [Kernel.prod_apply] at this
    exact this
  · have := hσ.prob
    have h := norm_integral_le_of_norm_le (μ := σ.prod σ) (f := exc p) (integrable_const 1) (hσ.ball.two_bd.mono fun q hq => by
      rw [Real.norm_of_nonneg (exc_nn _ _)]; exact exc_le hp hq.1 hq.2)
    simpa [mex] using h

/-- **The excess is not larger than for a finer experiment.** -/
theorem mex_le (e : Ex E) (hp : 0 ≤ p) (hσ : Sph σ) {δ : ℝ} (hδ : 0 < δ) : mex p σ ≤ 4 * δ + (2 / δ ^ 3 + 2) * e.av (fun τ => dv τ p) σ := by
  have := hσ.prob
  have := e.pk_markov hσ
  have := e.law_prob hσ
  set Q : Measure E → ℝ := fun τ => 2 * δ + (1 / δ ^ 3 + 1) * dv τ p with hQ
  have oQ : Obs Q := (Obs.const _).add ((obs_dv p).smul _)
  have Q0 (τ : Measure E) : 0 ≤ Q τ := by have := dv_nonneg τ p; positivity
  have mQ := e.av_meas hσ oQ
  obtain ⟨B, hB⟩ := oQ.bd
  have iQ : Integrable (fun y => Q (e.po σ y)) (e.law σ) := Integrable.of_bound mQ.aestronglyMeasurable B (Eventually.of_forall fun y => hB _ (e.po_sph hσ y))
  have mF : Measurable fun q : E × E => ENNReal.ofReal (exc p q) := (exc_cont p).measurable.ennreal_ofReal
  have s1 : ∫⁻ q, ENNReal.ofReal (exc p q) ∂(σ.prod σ) = ∫⁻ y, ∫⁻ y', ∫⁻ q, ENNReal.ofReal (exc p q) ∂((e.po σ y).prod (e.po σ y')) ∂(e.law σ) ∂(e.law σ) := by
    rw [lintegral_prod _ mF.aemeasurable, ← e.draw_lint hσ mF.lintegral_prod_right']
    refine lintegral_congr fun y => ?_
    have py := (e.po_sph hσ y).prob
    have a (v : E) : ∫⁻ v', ENNReal.ofReal (exc p (v, v')) ∂σ = ∫⁻ y', ∫⁻ v', ENNReal.ofReal (exc p (v, v')) ∂(e.po σ y') ∂(e.law σ) := (e.draw_lint hσ (mF.comp measurable_prodMk_left)).symm
    simp_rw [a]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y' => ?_
      have py' := (e.po_sph hσ y').prob
      rw [lintegral_prod _ mF.aemeasurable]
    · have m : Measurable fun q : (E × e.Ω) × E => ENNReal.ofReal (exc p (q.1.1, q.2)) := mF.comp (by fun_prop)
      let κ' : Kernel (E × e.Ω) E := (e.pk σ).comap Prod.snd measurable_snd
      exact (m.lintegral_kernel_prod_right' (κ := κ')).aemeasurable
  have s2 : ∫⁻ q, ENNReal.ofReal (exc p q) ∂(σ.prod σ) ≤ ENNReal.ofReal (2 * e.av Q σ) := by
    rw [s1]
    have b (y y' : e.Ω) : ∫⁻ q, ENNReal.ofReal (exc p q) ∂((e.po σ y).prod (e.po σ y')) ≤ ENNReal.ofReal (Q (e.po σ y)) + ENNReal.ofReal (Q (e.po σ y')) := by
      rw [← ENNReal.ofReal_add (Q0 _) (Q0 _)]
      refine (exc_two hp (e.po_sph hσ y).ball (e.po_sph hσ y').ball hδ).lint (fun _ => exc_nn _ _) |>.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [hQ]; ring
    refine (lintegral_mono fun y => lintegral_mono fun y' => b y y').trans (le_of_eq ?_)
    have mq := mQ.ennreal_ofReal
    have c (y : e.Ω) : ∫⁻ y', (ENNReal.ofReal (Q (e.po σ y)) + ENNReal.ofReal (Q (e.po σ y'))) ∂(e.law σ) = ENNReal.ofReal (Q (e.po σ y)) + ∫⁻ y', ENNReal.ofReal (Q (e.po σ y')) ∂(e.law σ) := by
      rw [lintegral_add_right _ mq]; simp
    simp_rw [c]
    rw [lintegral_add_right _ measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal iQ (Eventually.of_forall fun y => Q0 _), ← ENNReal.ofReal_add (integral_nonneg fun y => Q0 _) (integral_nonneg fun y => Q0 _), e.law_int hσ, ← two_mul]; rfl
  have n0 : 0 ≤ e.av Q σ := by rw [← e.av_const hσ 0]; exact e.av_mono hσ (Obs.const 0) oQ fun τ _ => Q0 τ
  have s3 := (Mb.of_lint (exc_cont p).measurable (exc_nn p) (by positivity) s2).2
  have s4 : e.av Q σ = 2 * δ + (1 / δ ^ 3 + 1) * e.av (fun τ => dv τ p) σ := by
    rw [hQ, e.av_add hσ (Obs.const _) ((obs_dv p).smul _), e.av_const hσ, e.av_smul]
  rw [s4] at s3
  refine s3.trans (le_of_eq (by ring))
end Full
