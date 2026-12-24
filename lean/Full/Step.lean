import Full.Same
import Full.Fresh
/-! Growth of the relative entropy when one data row is added. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Squared length of the mean. -/
def g0 (σ : Measure E) : ℝ := ‖mn σ‖ ^ 2

theorem obs_g0 : Obs (E := E) g0 := by
  refine ⟨fun Ω _ κ _ => ?_, 1, fun σ hσ => ?_⟩
  · have h : StronglyMeasurable fun q : Ω × E => q.2 := measurable_snd.stronglyMeasurable
    have := (h.integral_kernel_prod_right' (κ := κ)).measurable
    exact this.norm.pow_const 2
  · rw [g0, abs_of_nonneg (by positivity)]; exact hσ.ball.mn_sq_le

theorem obs_dv (q : ℝ) : Obs (E := E) fun σ => dv σ q := by
  refine ⟨fun Ω _ κ _ => ?_, 1 + |q|, fun σ hσ => ?_⟩
  · have h : StronglyMeasurable fun p : Ω × (E × E) => |⟪p.2.1, p.2.2⟫ - q| := (by fun_prop : Measurable _).stronglyMeasurable
    have := (h.integral_kernel_prod_right' (κ := κ ×ₖ κ)).measurable
    simp only [Kernel.prod_apply] at this
    exact this
  · have := hσ.prob
    rw [abs_of_nonneg (dv_nonneg σ q)]
    have := integral_mono_ae (hσ.ball.dv_int q) (integrable_const (1 + |q|)) (hσ.ball.two_bd.mono fun p hp =>
      (abs_sub _ _).trans (add_le_add (inner_le_one hp.1 hp.2) le_rfl))
    simpa [dv] using this

theorem xlog_eq (x c : ℝ) : x * (Real.log x - c) = klFun x + x - 1 - c * x := by rw [klFun]; ring

namespace Ex
variable (e e' : Ex E) {ρ : Measure E}

theorem fl_int (hρ : Sph ρ) (c : ℝ) : Integrable (fun ω => e.ev ρ ω * |Real.log (e.ev ρ ω) - c|) e.P := by
  have h := ((((e.inf_int hρ).fun_add (e.ev_int hρ)).sub (integrable_const 1)).sub ((e.ev_int hρ).const_mul c)).abs
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply]
  rw [← xlog_eq, abs_mul, abs_of_nonneg (e.ev_nn ρ ω)]

theorem log_int (hρ : Sph ρ) (c : ℝ) : Integrable (fun ω => e.ev ρ ω * (Real.log (e.ev ρ ω) - c)) e.P := by
  have h := (((e.inf_int hρ).fun_add (e.ev_int hρ)).sub (integrable_const 1)).sub ((e.ev_int hρ).const_mul c)
  refine h.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply]
  rw [← xlog_eq]

theorem log_mean (hρ : Sph ρ) (c : ℝ) : ∫ ω, e.ev ρ ω * (Real.log (e.ev ρ ω) - c) ∂e.P = e.inf ρ - c := by
  simp_rw [xlog_eq]
  have i1 : Integrable (fun ω => klFun (e.ev ρ ω) + e.ev ρ ω) e.P := (e.inf_int hρ).fun_add (e.ev_int hρ)
  rw [integral_sub (int_sub i1 (integrable_const 1)) ((e.ev_int hρ).const_mul c), integral_sub i1 (integrable_const 1),
    integral_add (e.inf_int hρ) (e.ev_int hρ), integral_const_mul, e.ev_one hρ, inf]
  simp

/-- The information of a further experiment is nearly constant if the log likelihoods are. -/
theorem inf_fluct (hρ : Sph ρ) (c c' : ℝ) :
    e.av (fun σ => |e'.inf σ - (c' - c)|) ρ ≤ (e.mul e').fl ρ c' + e.fl ρ c := by
  have := hρ.prob
  rw [fl, e.int_mul e' ((e.mul e').fl_int hρ c'), fl, av]
  have i0 : Integrable (fun ω => ∫ ω', (e.mul e').ev ρ (e.pr e' ω ω') * |Real.log ((e.mul e').ev ρ (e.pr e' ω ω')) - c'| ∂e'.P) e.P :=
    ((e.mul e').fl_int hρ c').integral_prod_left (μ := e.P) (ν := e'.P)
  rw [← integral_add i0 (e.fl_int hρ c)]
  refine integral_mono_ae (e.av_int hρ ((e'.obs_inf.sub (Obs.const _)).abs)) (i0.fun_add (e.fl_int hρ c)) ?_
  filter_upwards [e.ev_mul e' hρ] with ω h
  simp_rw [h]
  set z := e.ev ρ ω with hz
  have hσ := e.po_sph hρ ω
  set σ := e.po ρ ω with hs
  rcases (e.ev_nn ρ ω).eq_or_lt with hz0 | z0
  · rw [← hz] at hz0; rw [← hz0]; simp
  rw [← hz] at z0
  have el (ω' : e'.Ω) : z * e'.ev σ ω' * |Real.log (z * e'.ev σ ω') - c'| = z * e'.ev σ ω' * |Real.log (e'.ev σ ω') - (c' - Real.log z)| := by
    rcases (e'.ev_nn σ ω').eq_or_lt with h2 | h2
    · rw [← h2]; simp
    · rw [Real.log_mul z0.ne' h2.ne']; congr 2; ring
  simp_rw [el]
  have e1 : e'.inf σ - (c' - c) = ∫ ω', e'.ev σ ω' * (Real.log (e'.ev σ ω') - (c' - Real.log z)) ∂e'.P - (Real.log z - c) := by
    rw [e'.log_mean hσ]; ring
  have e2 : |∫ ω', e'.ev σ ω' * (Real.log (e'.ev σ ω') - (c' - Real.log z)) ∂e'.P| ≤
      ∫ ω', e'.ev σ ω' * |Real.log (e'.ev σ ω') - (c' - Real.log z)| ∂e'.P := by
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω' => ?_)))
    simp only; rw [abs_mul, abs_of_nonneg (e'.ev_nn σ ω')]
  have e3 : |e'.inf σ - (c' - c)| ≤ ∫ ω', e'.ev σ ω' * |Real.log (e'.ev σ ω') - (c' - Real.log z)| ∂e'.P + |Real.log z - c| := by
    rw [e1]; exact (abs_sub _ _).trans (add_le_add e2 le_rfl)
  refine (mul_le_mul_of_nonneg_left e3 z0.le).trans (le_of_eq ?_)
  rw [mul_add, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω' => (mul_assoc _ _ _).symm)

end Ex

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {c C Λ : ℝ} {ρ : Measure E}

/-- `n` data rows and a side observation of strength `t`. -/
def ex (ch : Chan π h) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (t : ℝ≥0) : Ex E := Ex.tow (rw1 E ch) (sd E t) n
/-- Relative entropy after `n` rows and a side observation of strength `t`. -/
def At (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) : ℝ := (ex ch E n t).inf ρ
/-- Mean overlap after `n` rows and a side observation of strength `t`. -/
def qt (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) : ℝ := (ex ch E n t).av g0 ρ

variable (ch : Chan π h)

theorem sd_g0 (t : ℝ≥0) {σ : Measure E} (hσ : Sph σ) : (sd E t).av g0 σ = qs σ t := sd_qs t hσ

theorem At_eq (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    At ch ρ n t = (Ex.tow (rw1 E ch) (un E) n).inf ρ + (Ex.tow (rw1 E ch) (un E) n).av (sd E t).inf ρ := by
  rw [At, ex, (Ex.tow_iso _ _ n).inf hρ, Ex.inf_mul _ _ hρ]

theorem qt_eq (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    qt ch ρ n t = (Ex.tow (rw1 E ch) (un E) n).av ((sd E t).av g0) ρ := by
  rw [qt, ex, (Ex.tow_iso _ _ n).av hρ obs_g0, Ex.av_mul _ _ hρ obs_g0]

theorem qt_mono (hρ : Sph ρ) (n : ℕ) (t s : ℝ≥0) : qt ch ρ n t ≤ qt ch ρ n (t + s) := by
  rw [qt_eq ch hρ, qt_eq ch hρ]
  refine Ex.av_mono _ hρ ((sd E t).obs_av obs_g0) ((sd E (t + s)).obs_av obs_g0) fun σ hσ => ?_
  rw [sd_g0 t hσ, sd_g0 (t + s) hσ, NNReal.coe_add]
  exact hσ.ball.qs_mono (NNReal.coe_nonneg t) (NNReal.coe_nonneg s)

theorem qt_nn (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : 0 ≤ qt ch ρ n t := by
  rw [← Ex.av_const (ex ch E n t) hρ 0]
  exact Ex.av_mono _ hρ (Obs.const 0) obs_g0 fun σ _ => sq_nonneg _

theorem qt_le (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : qt ch ρ n t ≤ 1 := by
  rw [← Ex.av_const (ex ch E n t) hρ 1]
  exact Ex.av_mono _ hρ obs_g0 (Obs.const 1) fun σ hσ => hσ.ball.mn_sq_le

theorem At_ge (hρ : Sph ρ) (n : ℕ) (t s : ℝ≥0) : At ch ρ n t + s * qt ch ρ n t / 2 ≤ At ch ρ n (t + s) := by
  rw [At_eq ch hρ, At_eq ch hρ, qt_eq ch hρ, add_assoc]
  refine add_le_add le_rfl ?_
  have o1 := (sd E t).obs_inf
  have o2 := (sd E t).obs_av (G := g0) obs_g0
  have : (Ex.tow (rw1 E ch) (un E) n).av (sd E t).inf ρ + s * (Ex.tow (rw1 E ch) (un E) n).av ((sd E t).av g0) ρ / 2 =
      (Ex.tow (rw1 E ch) (un E) n).av (fun σ => (sd E t).inf σ + s / 2 * (sd E t).av g0 σ) ρ := by
    rw [Ex.av_add _ hρ o1 (o2.smul _), Ex.av_smul]; ring
  rw [this]
  refine Ex.av_mono _ hρ (o1.add (o2.smul _)) (sd E (t + s)).obs_inf fun σ hσ => ?_
  rw [sd_g0 t hσ, sd_inf, sd_inf, NNReal.coe_add]
  have := hσ.ball.slope_ge (NNReal.coe_nonneg t) (NNReal.coe_nonneg s)
  linarith

theorem At_le (hρ : Sph ρ) (n : ℕ) (t s : ℝ≥0) : At ch ρ n (t + s) ≤ At ch ρ n t + s * qt ch ρ n (t + s) / 2 := by
  rw [At_eq ch hρ, At_eq ch hρ, qt_eq ch hρ, add_assoc]
  refine add_le_add le_rfl ?_
  have o1 := (sd E t).obs_inf
  have o2 := (sd E (t + s)).obs_av (G := g0) obs_g0
  have : (Ex.tow (rw1 E ch) (un E) n).av (sd E t).inf ρ + s * (Ex.tow (rw1 E ch) (un E) n).av ((sd E (t + s)).av g0) ρ / 2 =
      (Ex.tow (rw1 E ch) (un E) n).av (fun σ => (sd E t).inf σ + s / 2 * (sd E (t + s)).av g0 σ) ρ := by
    rw [Ex.av_add _ hρ o1 (o2.smul _), Ex.av_smul]; ring
  rw [this]
  refine Ex.av_mono _ hρ (sd E (t + s)).obs_inf (o1.add (o2.smul _)) fun σ hσ => ?_
  rw [sd_g0 (t + s) hσ, sd_inf, sd_inf, NNReal.coe_add]
  have := hσ.ball.slope_le (NNReal.coe_nonneg t) (NNReal.coe_nonneg s)
  linarith

theorem At_succ (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : At ch ρ (n + 1) t = At ch ρ n t + (ex ch E n t).av (rw1 E ch).inf ρ := by
  change ((rw1 E ch).mul (ex ch E n t)).inf ρ = _
  rw [Ex.inf_comm, Ex.inf_mul _ _ hρ, At]

/-- A further side observation. -/
theorem ex_add (n : ℕ) (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) : ((ex ch E n t).mul (sd E s)).Iso (ex ch E n (t + s)) :=
  ((Ex.tow_iso _ _ n).right _).trans ((Ex.Iso.assoc _ _ _).trans (((sd_iso t hs).left _).trans (Ex.tow_iso' _ _ n)))

theorem qt_add (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) : (ex ch E n t).av ((sd E s).av g0) ρ = qt ch ρ n (t + s) := by
  rw [← Ex.av_mul _ _ hρ obs_g0, (ex_add ch n t hs).av hρ obs_g0, qt]

/-- Fluctuation bound of the log likelihood. -/
def fb (c C : ℝ) (n : ℕ) (t : ℝ) : ℝ := √(16 * t + n * (Real.log C - Real.log c) ^ 2)

theorem ex_con (T : Tam h c C Λ) (n : ℕ) (t : ℝ≥0) : (ex ch E n t).Con (16 * t + n * (Real.log C - Real.log c) ^ 2) :=
  (sd_con t).tow T.pos (fun (ω : S × E) v => T.lo ω.1 ⟪ω.2, v⟫) (fun (ω : S × E) v => (le_abs_self _).trans ((T.bl ω.1).bd ⟪ω.2, v⟫)) n

/-- Fluctuations of the overlap from those of the log likelihood. -/
theorem overlap_of (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) {M M' B1 B2 : ℝ}
    (hM : (ex ch E n t).fl ρ M ≤ B1) (hM' : (ex ch E n (t + s)).fl ρ M' ≤ B2) :
    (ex ch E n t).av (fun σ => |g0 σ - qt ch ρ n t|) ρ ≤ 2 * ((qt ch ρ n (t + s) - qt ch ρ n t) + 2 / s * (B2 + B1)) := by
  have s0 : (0:ℝ) < s := hs
  rw [← (ex_add ch n t hs).fl hρ] at hM'
  set e := ex ch E n t with he
  set m := 2 / (s:ℝ) * (M' - M) with hm
  set B := (qt ch ρ n (t + s) - qt ch ρ n t) + 2 / s * (B2 + B1) with hB
  have o0 : Obs (E := E) g0 := obs_g0
  have o1 := (sd E s).obs_av (G := g0) obs_g0
  have o2 := ((sd E s).obs_inf.sub (Obs.const (M' - M))).abs
  have h1 := e.inf_fluct (sd E s) hρ M M'
  have key : e.av (fun σ => |g0 σ - m|) ρ ≤ B := by
    have h2 : e.av (fun σ => |g0 σ - m|) ρ ≤ e.av (fun σ => ((sd E s).av g0 σ - g0 σ) + 2 / s * |(sd E s).inf σ - (M' - M)|) ρ := by
      refine e.av_mono hρ (o0.sub (Obs.const _)).abs ((o1.sub o0).add (o2.smul _)) fun σ hσ => ?_
      rw [sd_g0 s hσ, sd_inf]
      have a1 := hσ.ball.As_ge (NNReal.coe_nonneg s)
      have a2 := hσ.ball.As_le (NNReal.coe_nonneg s)
      have a3 : |g0 σ - 2 / s * As σ s| ≤ qs σ s - g0 σ := by
        have b1 : g0 σ ≤ 2 / s * As σ s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ s0]; unfold g0; linarith
        have b2 : 2 / s * As σ s ≤ qs σ s := by
          rw [div_mul_eq_mul_div, div_le_iff₀ s0]; linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have a4 : |2 / s * As σ s - m| = 2 / s * |As σ s - (M' - M)| := by
        rw [hm, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      rw [← a4]
      exact (abs_sub_le _ _ _).trans (add_le_add a3 le_rfl)
    refine h2.trans ?_
    rw [e.av_add hρ (o1.sub o0) (o2.smul _), e.av_sub hρ o1 o0, e.av_smul, qt_add ch hρ n t hs]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans (add_le_add hM' hM)) (by positivity))
  have h3 : |qt ch ρ n t - m| ≤ B := by
    have : qt ch ρ n t - m = e.av (fun σ => g0 σ - m) ρ := by
      rw [e.av_sub hρ o0 (Obs.const m), e.av_const hρ]; rfl
    rw [this]; exact (e.av_abs _ ρ).trans key
  have h4 : e.av (fun σ => |g0 σ - qt ch ρ n t|) ρ ≤ e.av (fun σ => |g0 σ - m| + |qt ch ρ n t - m|) ρ :=
    e.av_mono hρ (o0.sub (Obs.const _)).abs ((o0.sub (Obs.const _)).abs.add (Obs.const _)) fun σ _ => by
      rw [abs_sub_comm (qt ch ρ n t)]; exact abs_sub_le _ _ _
  rw [e.av_add hρ (o0.sub (Obs.const _)).abs (Obs.const _), e.av_const hρ] at h4
  linarith

/-- **Concentration of the overlap** between the direction and its posterior mean. -/
theorem overlap (T : Tam h c C Λ) (hρ : Sph ρ) (hr : Ex.Rot ρ) (n : ℕ) (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    (ex ch E n t).av (fun σ => |g0 σ - qt ch ρ n t|) ρ ≤
      2 * ((qt ch ρ n (t + s) - qt ch ρ n t) + 2 / s * (fb c C n (t + s) + fb c C n t)) := by
  have eq (t : ℝ≥0) : (ex ch E n t).Eqv := (rw_eqv ch).tow (sd_eqv t) n
  obtain ⟨M, hM⟩ := (ex_con ch T n t).fl (eq t) hρ hr
  obtain ⟨M', hM'⟩ := (ex_con ch T n (t + s)).fl (eq (t + s)) hρ hr
  exact overlap_of ch hρ n t hs hM (by simpa [fb] using hM')

/-- The spread of the overlap of two draws. -/
theorem dv_step (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {δ : ℝ} (δ0 : 0 < δ) :
    (ex ch E n t).av (fun σ => dv σ (qt ch ρ n t)) ρ ≤ δ + 4 * (1 / δ + 1 / δ ^ 3) * (qt ch ρ n (t + 1) - qt ch ρ n t) +
      (ex ch E n t).av (fun σ => |g0 σ - qt ch ρ n t|) ρ := by
  set D := 1 / δ + 1 / δ ^ 3 with hD
  have D0 : 0 ≤ D := by positivity
  set e := ex ch E n t with he
  set q := qt ch ρ n t with hq
  have o0 : Obs (E := E) g0 := obs_g0
  have o1 := (sd E 1).obs_av (G := g0) obs_g0
  have od := obs_dv (E := E) q
  have h3 : e.av (fun σ => dv σ q) ρ ≤ e.av (fun σ => (δ + 4 * D * ((sd E 1).av g0 σ - g0 σ)) + |g0 σ - q|) ρ := by
    refine e.av_mono hρ od (((Obs.const δ).add ((o1.sub o0).smul _)).add (o0.sub (Obs.const q)).abs) fun σ hσ => ?_
    rw [sd_g0 1 hσ]
    refine (hσ.ball.dv_tri q (g0 σ)).trans (add_le_add ((hσ.ball.dv_le δ0).trans (add_le_add le_rfl ?_)) le_rfl)
    have := mul_le_mul_of_nonneg_left hσ.ball.sp_le D0
    simp only [NNReal.coe_one, g0]; linarith
  refine h3.trans (le_of_eq ?_)
  rw [e.av_add hρ ((Obs.const δ).add ((o1.sub o0).smul _)) (o0.sub (Obs.const q)).abs, e.av_add hρ (Obs.const δ) ((o1.sub o0).smul _),
    e.av_const hρ, e.av_smul, e.av_sub hρ o1 o0, qt_add ch hρ n t one_pos]; rfl

/-- **One more row.** The relative entropy grows by `Ψ` at the current overlap, up to terms that vanish on average over `t`. -/
theorem row_step (T : Tam h c C Λ) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E), Sph ρ → Ex.Rot ρ → ∀ (n : ℕ) (t s : ℝ≥0), 0 < s →
      |At ch ρ (n + 1) t - At ch ρ n t - Psi π h (qt ch ρ n t)| ≤
        ε + A * ((qt ch ρ n (t + 1) - qt ch ρ n t) + (qt ch ρ n (t + s) - qt ch ρ n t) + 1 / s * (fb c C n (t + s) + fb c C n t)) := by
  obtain ⟨A, hA, hf⟩ := T.fresh ch (half_pos hε)
  set δ := ε / (2 * (A + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have hAδ : A * δ ≤ ε / 2 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set D := 1 / δ + 1 / δ ^ 3 with hD
  have D0 : 0 ≤ D := by positivity
  refine ⟨A * (4 * D + 4), by positivity, fun E _ _ _ _ _ ρ hρ hr n t s hs => ?_⟩
  set e := ex ch E n t with he
  set q := qt ch ρ n t with hq
  have od := obs_dv (E := E) q
  have oi := (rw1 E ch).obs_inf
  rw [At_succ ch hρ, add_sub_cancel_left]
  have h1 : |e.av (rw1 E ch).inf ρ - Psi π h q| ≤ ε / 2 + A * e.av (fun σ => dv σ q) ρ := by
    have : e.av (rw1 E ch).inf ρ - Psi π h q = e.av (fun σ => (rw1 E ch).inf σ - Psi π h q) ρ := by
      rw [e.av_sub hρ oi (Obs.const _), e.av_const hρ]
    rw [this]
    refine (e.av_abs _ ρ).trans ((e.av_mono hρ (oi.sub (Obs.const _)).abs ((Obs.const (ε / 2)).add (od.smul A)) fun σ hσ =>
      hf E σ hσ q (qt_nn ch hρ n t) (qt_le ch hρ n t)).trans (le_of_eq ?_))
    rw [e.av_add hρ (Obs.const _) (od.smul A), e.av_const hρ, e.av_smul]
  have h2 := dv_step ch hρ n t δ0
  have h4 := overlap ch T hρ hr n t hs
  have q1 : 0 ≤ qt ch ρ n (t + 1) - q := sub_nonneg.mpr (qt_mono ch hρ n t 1)
  have q2 : 0 ≤ qt ch ρ n (t + s) - q := sub_nonneg.mpr (qt_mono ch hρ n t s)
  have f0 : 0 ≤ 1 / (s:ℝ) * (fb c C n (t + s) + fb c C n t) := by unfold fb; positivity
  have e5 : 2 / (s:ℝ) * (fb c C n (t + s) + fb c C n t) = 2 * (1 / (s:ℝ) * (fb c C n (t + s) + fb c C n t)) := by ring
  rw [e5] at h4
  have h5 : e.av (fun σ => dv σ q) ρ ≤ δ + (4 * D + 4) * ((qt ch ρ n (t + 1) - q) + (qt ch ρ n (t + s) - q) + 1 / s * (fb c C n (t + s) + fb c C n t)) := by
    have := mul_nonneg D0 q2
    have := mul_nonneg D0 f0
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  linarith

end Full
