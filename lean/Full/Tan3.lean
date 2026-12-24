import Full.Tan2
/-! Averages needed for the equation of the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem lin2_int {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F F1 F2 : Z → ℝ} (i : Integrable F μ) (i1 : Integrable F1 μ) (i2 : Integrable F2 μ) {a b B1 B2 : ℝ}
    (pt : ∀ y, F y ≤ a * F1 y + b * F2 y) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∫ y, F1 y ∂μ ≤ B1) (h2 : ∫ y, F2 y ∂μ ≤ B2) : ∫ y, F y ∂μ ≤ a * B1 + b * B2 := by
  refine (integral_mono i ((i1.const_mul a).fun_add (i2.const_mul b)) pt).trans ?_
  rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Score of the channel. -/
def scr (h h1 : S → ℝ → ℝ) (m : S) (x : ℝ) : ℝ := h1 m x / h m x

theorem Smo.scr_bd (T : Smo h h1 h2 c C Λ) (m : S) (x : ℝ) : |scr h h1 m x| ≤ Λ / c := by
  have h0 := T.pos.trans_le (T.lo m x)
  rw [scr, abs_div, abs_of_pos h0]
  exact div_le_div₀ (T.b1 m).nn ((T.b1 m).bd x) T.pos (T.lo m x)

theorem Smo.scr_meas (T : Smo h h1 h2 c C Λ) : Measurable (Function.uncurry (scr h h1)) := T.m1.div T.m0

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Posterior mean of the score of a row. -/
def lb (h1 : S → ℝ → ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (i : Fin n) (ω : Dt S E n) : ℝ :=
  ∫ v, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ ∂(dp ch ρ n t ω)

theorem Smo.lb_bd (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (i : Fin n) (ω : Dt S E n) : |lb h1 ch ρ n t i ω| ≤ Λ / c := by
  have := (dp_sph ch n t hρ ω).prob
  have h1 := norm_integral_le_of_norm_le_const (μ := dp ch ρ n t ω) (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (T.scr_bd (ω.1 i).1 ⟪(ω.1 i).2, v⟫))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1; exact h1

theorem Smo.lb_meas (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (i : Fin n) : Measurable (lb h1 ch ρ n t i) := by
  have := hρ.prob
  let κ : Kernel (Dt S E n) E := ⟨dp ch ρ n t, (dat ch E n t).po_meas ρ⟩
  have : IsMarkovKernel κ := ⟨fun ω => (dp_sph ch n t hρ ω).prob⟩
  have mm : Measurable fun q : Dt S E n × E => scr h h1 (q.1.1 i).1 ⟪(q.1.1 i).2, q.2⟫ :=
    T.scr_meas.comp (by fun_prop : Measurable fun q : Dt S E n × E => ((q.1.1 i).1, ⟪(q.1.1 i).2, q.2⟫))
  exact (mm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem Smo.mean_sq_int (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {σ : Measure E} (hσ : Sph σ) :
    Integrable (fun y : S × E => (rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) (rw1 E ch).P := by
  have := hσ.prob
  obtain ⟨Kr, Kr0, hKr⟩ := T.sc_bl
  have mw : Measurable fun y : S × E => ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := measurable_snd.inner ((rw1 E ch).po_mn_meas σ)
  have mr : Measurable fun y : S × E => rg h h1 p y.1 ⟪y.2, mn σ⟫ := (T.rg_meas p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, mn σ⟫))
  refine T.sq_int ch hσ (mw.sub mr) (B := 2 + Kr) fun y => ?_
  have a1 : |⟪y.2, mn ((rw1 E ch).po σ y)⟫| ≤ ‖y.2‖ := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm ((rw1 E ch).po_sph hσ y).ball))
  have a2 : |⟪y.2, mn σ⟫| ≤ ‖y.2‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm hσ.ball))
  have a3 : |rg h h1 p y.1 ⟪y.2, mn σ⟫| ≤ ‖y.2‖ + Kr := by
    refine (abs_add_le _ _).trans (add_le_add a2 ?_)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ((hKr p y.1).1.bd _)
  have := norm_nonneg y.2
  refine (abs_sub _ _).trans ((add_le_add a1 a3).trans ?_)
  nlinarith [mul_nonneg Kr0 this]

end

/-- **The posterior mean of the score** is a function of the mark and the fitted value. -/
theorem Smo.score_one (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p < 1) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E) (_ : Sph ρ) (n : ℕ) (t : ℝ≥0) (i : Fin (n + 1)),
      ∫ ω, (lb h1 ch ρ (n + 1) t i ω - mw ch ρ (n + 1) t (ks h h1 p) i ω) ^ 2 ∂(dl ch ρ (n + 1) t) ≤ ε + A * ov ch ρ n t p := by
  have := ch.prob
  obtain ⟨K, K0, hK⟩ := T.ks_bl hp
  obtain ⟨Kr, Kr0, hKr⟩ := T.sc_bl
  obtain ⟨A1, hA1, H1⟩ := T.row_score ch hp.le (by positivity : 0 < ε / 4)
  obtain ⟨A2, hA2, H2⟩ := T.row_mean ch h0 hp.le (by positivity : 0 < ε / (4 * (K ^ 2 + 1)))
  refine ⟨2 * A1 + 2 * K ^ 2 * A2, by positivity, fun E _ _ _ _ _ ρ hρ n t i => ?_⟩
  have := dl_prob ch n t hρ
  have := dl_prob ch (n + 1) t hρ
  have := hρ.prob
  have Λ0 : 0 ≤ Λ := (T.b1 (mark_nonempty π).some).nn
  have c0 := T.pos
  set G : Dt S E (n + 1) → ℝ := fun ω => (lb h1 ch ρ (n + 1) t i ω - mw ch ρ (n + 1) t (ks h h1 p) i ω) ^ 2 with hG
  have mG : Measurable G := ((T.lb_meas ch hρ _ t i).sub (mw_meas ch _ t hρ (T.ks_meas hp) i)).pow_const 2
  have iG : Integrable G (dl ch ρ (n + 1) t) := Integrable.of_bound mG.aestronglyMeasurable ((Λ / c + K) ^ 2) (Eventually.of_forall fun ω => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (T.lb_bd ch hρ _ t i ω) ((hK _).1.bd _))) 2)
  set H : Dt S E n → S × E → ℝ := fun ω y => (∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po (dp ch ρ n t ω) y) -
    ks h h1 p y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫) ^ 2 with hH
  obtain ⟨i5, e5⟩ := one_row ch n t hρ i iG (G' := H) (by
    filter_upwards [ins_po ch n t hρ i] with q hq
    simp only [hG, hH, lb, mw, fw, scr, ins_same, dm, hq])
  rw [e5]
  have b (ω : Dt S E n) : ∫ y, H ω y ∂(rk ch hρ n t ω) ≤ ε + (2 * A1 + 2 * K ^ 2 * A2) * dv (dp ch ρ n t ω) p := by
    set σ := dp ch ρ n t ω with hσ'
    have hσ : Sph σ := dp_sph ch n t hρ ω
    have := hσ.prob
    have rng (y : S × E) := T.rev_rng ch hσ y
    have en (y : S × E) : 0 ≤ (rw1 E ch).ev σ y := T.pos.le.trans (rng y).1
    have msl : Measurable fun y : S × E => ∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) := by
      let κ : Kernel (S × E) E := ⟨(rw1 E ch).po σ, (rw1 E ch).po_meas σ⟩
      have : IsMarkovKernel κ := ⟨fun y => ((rw1 E ch).po_sph hσ y).prob⟩
      have mm : Measurable fun q : (S × E) × E => scr h h1 q.1.1 ⟪q.1.2, q.2⟫ := T.scr_meas.comp (by fun_prop : Measurable fun q : (S × E) × E => (q.1.1, ⟪q.1.2, q.2⟫))
      exact (mm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
    have mw' : Measurable fun y : S × E => ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := measurable_snd.inner ((rw1 E ch).po_mn_meas σ)
    have msc : Measurable fun y : S × E => sc h h1 p y.1 ⟪y.2, mn σ⟫ := (T.sc_meas p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, mn σ⟫))
    have mks : Measurable fun y : S × E => ks h h1 p y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := (T.ks_meas hp).comp (measurable_fst.prodMk mw')
    have bsl (y : S × E) : |∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y)| ≤ Λ / c := by
      have := ((rw1 E ch).po_sph hσ y).prob
      have h1 := norm_integral_le_of_norm_le_const (μ := (rw1 E ch).po σ y) (Eventually.of_forall fun v => (Real.norm_eq_abs _).trans_le (T.scr_bd y.1 ⟪y.2, v⟫))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1; exact h1
    have j1 : Integrable (fun y : S × E => (rw1 E ch).ev σ y * (∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) - sc h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) (rw1 E ch).P := by
      refine T.sq_int ch hσ (msl.sub msc) (B := Λ / c + Kr) fun y => ?_
      refine ((abs_sub _ _).trans (add_le_add (bsl y) ((hKr p y.1).1.bd _))).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y.2])
    have j2 := T.mean_sq_int ch h0 hp.le hσ
    have j3 : Integrable (fun y : S × E => (rw1 E ch).ev σ y * H ω y) (rw1 E ch).P := by
      refine T.sq_int ch hσ (msl.sub mks) (B := Λ / c + K) fun y => ?_
      refine ((abs_sub _ _).trans (add_le_add (bsl y) ((hK y.1).1.bd _))).trans ?_
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y.2])
    have b1 := H1 E σ hσ
    have b2 := H2 E σ hσ
    rw [rk_int]
    have pt (y : S × E) : (rw1 E ch).ev σ y * H ω y ≤ 2 * ((rw1 E ch).ev σ y * (∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) - sc h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) +
        2 * K ^ 2 * ((rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) := by
      have l1 := (hK y.1).1.lip ⟪y.2, mn ((rw1 E ch).po σ y)⟫ (rg h h1 p y.1 ⟪y.2, mn σ⟫)
      rw [T.ks_rg hp] at l1
      have l2 := pow_le_pow_left₀ (abs_nonneg _) l1 2
      rw [sq_abs, mul_pow, sq_abs] at l2
      have l3 : H ω y ≤ 2 * (∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) - sc h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2 +
          2 * (K ^ 2 * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2) := by
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left l2 two_pos.le))
        simp only [hH]
        nlinarith [sq_nonneg ((∫ v, h1 y.1 ⟪y.2, v⟫ / h y.1 ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) - sc h h1 p y.1 ⟪y.2, mn σ⟫) +
          (ks h h1 p y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ - sc h h1 p y.1 ⟪y.2, mn σ⟫))]
      refine (mul_le_mul_of_nonneg_left l3 (en y)).trans (le_of_eq (by ring))
    refine (lin2_int j3 j1 j2 pt two_pos.le (by positivity) b1 b2).trans ?_
    have b4 : 2 * K ^ 2 * (ε / (4 * (K ^ 2 + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg K]
    linarith
  have iov := ov_int ch n t hρ (p := p)
  refine (integral_mono i5 ((integrable_const ε).fun_add (iov.const_mul _)) b).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (iov.const_mul _), integral_const_mul, ov]
  simp

end Full
