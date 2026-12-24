import Full.Score
import Full.Entropy
/-! One fresh row of a smooth channel: posterior mean, posterior score and law of the row, up to the fluctuation of the overlap. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem jen {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {F : α → ℝ} (h1 : Integrable F μ) (h2 : Integrable (fun x => F x ^ 2) μ) :
    (∫ x, F x ∂μ) ^ 2 ≤ ∫ x, F x ^ 2 ∂μ := by
  set a := ∫ x, F x ∂μ with ha
  have h := integral_nonneg (μ := μ) (f := fun x => (F x - a) ^ 2) fun x => sq_nonneg _
  have e : ∫ x, (F x - a) ^ 2 ∂μ = ∫ x, (F x ^ 2 - 2 * a * F x + a ^ 2) ∂μ := integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [e, integral_add (int_sub h2 (h1.const_mul _)) (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul, ← ha] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  nlinarith

/-- Truncation. -/
def clip (K x : ℝ) : ℝ := max (-K) (min K x)

theorem clip_bd {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  unfold clip; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_lip (K x y : ℝ) : |clip K x - clip K y| ≤ |x - y| := by
  unfold clip
  have h1 := abs_max_sub_max_le_max (-K) (min K x) (-K) (min K y)
  have h2 := abs_min_sub_min_le_max K x K y
  rw [sub_self, abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))

theorem clip_err {K : ℝ} (hK : 0 < K) (x : ℝ) : (x - clip K x) ^ 2 ≤ x ^ 4 / K ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  unfold clip
  rcases le_total K x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    have h1 : 0 ≤ x - K := by linarith
    have h2 : (x - K) * K ≤ x * x := mul_le_mul (by linarith) h hK.le (by linarith)
    have := pow_le_pow_left₀ (mul_nonneg h1 hK.le) h2 2
    nlinarith
  · rw [min_eq_right h]
    rcases le_total (-K) x with h' | h'
    · rw [max_eq_right h', sub_self, zero_pow two_ne_zero, zero_mul]; positivity
    · rw [max_eq_left h']
      have h2 : (-x - K) * K ≤ (-x) * (-x) := mul_le_mul (by linarith) (by linarith) hK.le (by linarith)
      have := pow_le_pow_left₀ (mul_nonneg (by linarith) hK.le) h2 2
      nlinarith

theorem clip_bl {K : ℝ} (hK : 0 ≤ K) : BL (clip K) K 1 := ⟨clip_bd hK, fun x y => by rw [one_mul]; exact clip_lip K x y⟩

theorem four_add (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {σ : Measure E}
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ}

theorem Tam.rev_rng (T : Tam h c C Λ) (ch : Chan π h) (hσ : Sph σ) (y : (rw1 E ch).Ω) : c ≤ (rw1 E ch).ev σ y ∧ (rw1 E ch).ev σ y ≤ C :=
  have := hσ.prob
  T.sv_rng (σ := σ) y.1 y.2

/-- Posterior average of a function of one coordinate, after the row. -/
theorem Tam.po_avg (T : Tam h c C Λ) (ch : Chan π h) (hσ : Sph σ) (φ : ℝ → ℝ) (y : S × E) :
    ∫ v, φ ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) = sv (fun g => h y.1 g * φ g) σ y.2 / sv (h y.1) σ y.2 := by
  have p0 : 0 < (rw1 E ch).ev σ y := T.pos.trans_le (T.rev_rng ch hσ y).1
  have := (rw1 E ch).po_smul ((rw1 E ch).L_int p0) (fun v => φ ⟪y.2, v⟫)
  exact eq_div_of_mul_eq p0.ne' ((mul_comm _ _).trans this)

theorem four_law [IsProbabilityMeasure π] (hσ : Sph σ) : Integrable (fun y : S × E => ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ) (π.prod (stdGaussian E)) ∧
    ∫ y : S × E, ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ ∂(π.prod (stdGaussian E)) = m4 ∧ ∀ᵐ y ∂(π.prod (stdGaussian E)), Integrable (fun v => ⟪(y : S × E).2, v⟫ ^ 4) σ := by
  have := hσ.prob
  have mW : Measurable fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫) := by fun_prop
  have i4 : Integrable (fun q : S × ℝ => q.2 ^ 4) (π.prod g1) := m4_int.comp_snd π
  have j := mix_int (W := fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫)) (f := fun q : S × ℝ => q.2 ^ 4) mW (dir_law hσ) i4
  refine ⟨j.integral_prod_left, ?_, j.prod_right_ae⟩
  have e := mix_eq (W := fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫)) (f := fun q : S × ℝ => q.2 ^ 4) mW (dir_law hσ) i4
  refine e.trans ?_
  rw [integral_prod _ i4]; simp [m4]

section
variable (T : Tam h c C Λ) (ch : Chan π h) (hσ : Sph σ)
include T hσ

/-- Fourth powers are integrable for the posterior when they are for the prior. -/
theorem Tam.po_four {y : S × E} (hy : Integrable (fun v => ⟪y.2, v⟫ ^ 4) σ) {F : E → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ v, |F v| ≤ B * (1 + ⟪y.2, v⟫ ^ 4)) :
    Integrable F ((rw1 E ch).po σ y) ∧ (rw1 E ch).ev σ y * ∫ v, F v ∂((rw1 E ch).po σ y) = ∫ v, h y.1 ⟪y.2, v⟫ * F v ∂σ := by
  have := hσ.prob
  have p0 : 0 < (rw1 E ch).ev σ y := T.pos.trans_le (T.rev_rng ch hσ y).1
  have li := (rw1 E ch).L_int p0
  have lm : Measurable fun v => (rw1 E ch).L y v := (rw1 E ch).meas_right y
  refine ⟨?_, (rw1 E ch).po_smul li F⟩
  rw [(rw1 E ch).po_pos p0, integrable_withDensity_iff_integrable_smul' (by exact (lm.const_mul _).ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have j : Integrable (fun v => (((rw1 E ch).ev σ y)⁻¹ * C) * (B * (1 + ⟪y.2, v⟫ ^ 4))) σ := (((integrable_const 1).fun_add hy).const_mul B).const_mul _
  refine j.mono' (((lm.const_mul _).ennreal_ofReal.ennreal_toReal).smul mF).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have n0 : 0 ≤ ((rw1 E ch).ev σ y)⁻¹ * (rw1 E ch).L y v := mul_nonneg (inv_nonneg.mpr p0.le) ((rw1 E ch).nn _ _)
  rw [smul_eq_mul, ENNReal.toReal_ofReal n0, norm_mul, Real.norm_of_nonneg n0]
  have hb : (rw1 E ch).L y v ≤ C := (le_abs_self _).trans ((T.bl y.1).bd _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr p0.le)) (hF v) (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr p0.le) (T.bl y.1).nn)

omit T in
theorem _root_.Full.po_mean (y : S × E) : ⟪y.2, mn ((rw1 E ch).po σ y)⟫ = ∫ v, ⟪y.2, v⟫ ∂((rw1 E ch).po σ y) :=
  (mn_inner ((rw1 E ch).po_sph hσ y).ball y.2).symm

theorem Tam.po_mean_four {y : S × E} (hy : Integrable (fun v => ⟪y.2, v⟫ ^ 4) σ) :
    (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 ≤ C * ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ := by
  have := hσ.prob
  have sp := (rw1 E ch).po_sph hσ y
  have := sp.prob
  have p0 : 0 < (rw1 E ch).ev σ y := T.pos.trans_le (T.rev_rng ch hσ y).1
  have q (x : ℝ) : |x| ≤ 1 * (1 + x ^ 4) ∧ |x ^ 2| ≤ 1 * (1 + x ^ 4) ∧ |x ^ 4| ≤ 1 * (1 + x ^ 4) := by
    have h4 : 0 ≤ x ^ 4 := by positivity
    have e : x ^ 4 = (x ^ 2) ^ 2 := by ring
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_abs x, sq_nonneg (|x| - 1), sq_nonneg (x ^ 2 - 1), abs_nonneg x]
    · rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [sq_nonneg (x ^ 2 - 1)]
    · rw [abs_of_nonneg h4]; linarith
  have a1 := T.po_four ch hσ hy (F := fun v => ⟪y.2, v⟫) (by fun_prop) fun v => (q _).1
  have a2 := T.po_four ch hσ hy (F := fun v => ⟪y.2, v⟫ ^ 2) (by fun_prop) fun v => (q _).2.1
  have a4 := T.po_four ch hσ hy (F := fun v => ⟪y.2, v⟫ ^ 4) (by fun_prop) fun v => (q _).2.2
  have j1 := jen a1.1 a2.1
  have j2 := jen a2.1 (a4.1.congr (Eventually.of_forall fun v => by simp only; ring))
  have e4 : ∫ v, (⟪y.2, v⟫ ^ 2) ^ 2 ∂((rw1 E ch).po σ y) = ∫ v, ⟪y.2, v⟫ ^ 4 ∂((rw1 E ch).po σ y) := integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
  rw [e4] at j2
  have j3 := pow_le_pow_left₀ (sq_nonneg _) j1 2
  have j4 : ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 ≤ ∫ v, ⟪y.2, v⟫ ^ 4 ∂((rw1 E ch).po σ y) := by
    rw [po_mean ch hσ y]
    calc (∫ v, ⟪y.2, v⟫ ∂((rw1 E ch).po σ y)) ^ 4 = ((∫ v, ⟪y.2, v⟫ ∂((rw1 E ch).po σ y)) ^ 2) ^ 2 := by ring
      _ ≤ _ := j3.trans j2
  refine (mul_le_mul_of_nonneg_left j4 p0.le).trans ?_
  rw [a4.2, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (ch.nn _ _) (by positivity)) (hy.const_mul C) (Eventually.of_forall fun v => ?_)
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((T.bl y.1).bd _)) (by positivity)

/-- Error of truncating the coordinate inside the posterior mean. -/
theorem Tam.po_clip {y : S × E} (hy : Integrable (fun v => ⟪y.2, v⟫ ^ 4) σ) {K : ℝ} (hK : 0 < K) :
    (rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - ∫ v, clip K ⟪y.2, v⟫ ∂((rw1 E ch).po σ y)) ^ 2 ≤ C / K ^ 2 * ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ := by
  have := hσ.prob
  have sp := (rw1 E ch).po_sph hσ y
  have := sp.prob
  have p0 : 0 < (rw1 E ch).ev σ y := T.pos.trans_le (T.rev_rng ch hσ y).1
  have mc := (clip_bl hK.le).meas
  have q1 (x : ℝ) : |x| ≤ 1 * (1 + x ^ 4) := by nlinarith [sq_abs x, sq_nonneg (|x| - 1), sq_nonneg (x ^ 2 - 1), abs_nonneg x, sq_nonneg (x ^ 2)]
  have a1 := T.po_four ch hσ hy (F := fun v => ⟪y.2, v⟫) (by fun_prop) fun v => q1 _
  have ac : Integrable (fun v => clip K ⟪y.2, v⟫) ((rw1 E ch).po σ y) :=
    Integrable.of_bound (mc.comp (by fun_prop : Measurable fun v => ⟪y.2, v⟫)).aestronglyMeasurable K (Eventually.of_forall fun v => clip_bd hK.le _)
  have md : Measurable fun v => (⟪y.2, v⟫ - clip K ⟪y.2, v⟫) ^ 2 := ((by fun_prop : Measurable fun v => ⟪y.2, v⟫).sub (mc.comp (by fun_prop : Measurable fun v => ⟪y.2, v⟫))).pow_const 2
  have a2 := T.po_four ch hσ hy (F := fun v => (⟪y.2, v⟫ - clip K ⟪y.2, v⟫) ^ 2) md (B := 1 / K ^ 2) fun v => by
    rw [abs_of_nonneg (sq_nonneg _)]
    refine (clip_err hK _).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have j1 := jen (int_sub a1.1 ac) a2.1
  rw [integral_sub a1.1 ac, ← po_mean ch hσ y] at j1
  refine (mul_le_mul_of_nonneg_left j1 p0.le).trans ?_
  rw [a2.2, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (ch.nn _ _) (sq_nonneg _)) (hy.const_mul _) (Eventually.of_forall fun v => ?_)
  refine (mul_le_mul ((le_abs_self _).trans ((T.bl y.1).bd _)) (clip_err hK _) (sq_nonneg _) (T.bl y.1).nn).trans (le_of_eq (by ring))

end

/-- The same error for the scalar conditional mean. -/
theorem Smo.rg_clip (T : Smo h h1 h2 c C Λ) (h0 : 0 ≤ p) (hp : p ≤ 1) (m : S) (u : ℝ) {K : ℝ} (hK : 0 < K) :
    (rg h h1 p m u - gm (fun g => h m g * clip K g) p u / gm (h m) p u) ^ 2 ≤ (C / c) ^ 2 * (8 / K ^ 2) * (u ^ 4 + m4) := by
  have D0 := T.gm_pos p m u
  have c0 := T.pos
  have mc := (clip_bl hK.le).meas
  have mh := (T.bl m).meas
  have hC := (T.bl m).nn
  set τ := √(1 - p) with hτ
  have τ1 : τ ^ 4 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
  have i1 : Integrable (fun z => (u + τ * z) * h m (u + τ * z)) g1 :=
    ((line_int (T.bl m) p u).const_mul u).fun_add ((line_mul (T.bl m) p u g1_id_int).const_mul τ) |>.congr (Eventually.of_forall fun z => by simp only; ring)
  have i2 : Integrable (fun z => h m (u + τ * z) * clip K (u + τ * z)) g1 := line_int ((T.bl m).mul (clip_bl hK.le)) p u
  have e1 : rg h h1 p m u - gm (fun g => h m g * clip K g) p u / gm (h m) p u =
      (∫ z, ((u + τ * z) - clip K (u + τ * z)) * h m (u + τ * z) ∂g1) / gm (h m) p u := by
    rw [eq_div_iff D0.ne', sub_mul, div_mul_cancel₀ _ D0.ne', ← T.rg_mean hp, gm, ← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have q4 (z : ℝ) : (u + τ * z) ^ 4 ≤ 8 * (u ^ 4 + z ^ 4) := by
    refine (four_add _ _).trans ?_
    have : (τ * z) ^ 4 ≤ z ^ 4 := by rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) τ1
    linarith
  have mw : Measurable fun z => (u + τ * z) - clip K (u + τ * z) := (by fun_prop : Measurable fun z => u + τ * z).sub (mc.comp (by fun_prop : Measurable fun z => u + τ * z))
  have j4 : Integrable (fun z : ℝ => 8 * (u ^ 4 + z ^ 4)) g1 := ((integrable_const _).fun_add m4_int).const_mul 8
  have pt (z : ℝ) : (((u + τ * z) - clip K (u + τ * z)) * h m (u + τ * z)) ^ 2 ≤ C ^ 2 / K ^ 2 * (8 * (u ^ 4 + z ^ 4)) := by
    rw [mul_pow]
    have b1 : h m (u + τ * z) ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((T.bl m).bd _) 2
    refine (mul_le_mul ((clip_err hK _).trans (div_le_div_of_nonneg_right (q4 z) (by positivity))) b1 (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have i3 : Integrable (fun z => ((u + τ * z) - clip K (u + τ * z)) * h m (u + τ * z)) g1 :=
    (int_sub i1 i2).congr (Eventually.of_forall fun z => by simp only; ring)
  have i4 : Integrable (fun z => (((u + τ * z) - clip K (u + τ * z)) * h m (u + τ * z)) ^ 2) g1 :=
    (j4.const_mul _).mono' ((mw.mul (mh.comp (by fun_prop : Measurable fun z => u + τ * z))).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pt z)
  have j5 := (jen i3 i4).trans (integral_mono i4 (j4.const_mul _) pt)
  rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) m4_int] at j5
  simp only [integral_const, probReal_univ, one_smul] at j5
  rw [e1, div_pow, div_le_iff₀ (by positivity)]
  refine j5.trans ?_
  have e2 : c ^ 2 ≤ gm (h m) p u ^ 2 := pow_le_pow_left₀ c0.le (T.gm_lo p m u) 2
  have n4 := m4_nn
  have n5 : 0 ≤ (C / c) ^ 2 * (8 / K ^ 2) * (u ^ 4 + m4) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e2 n5)
  change C ^ 2 / K ^ 2 * (8 * (u ^ 4 + m4)) = _
  field_simp

/-- **Posterior mean along a fresh row.** -/
theorem Smo.row_mean (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      ∫ y, (rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, mn σ⟫) ^ 2 ∂(rw1 E ch).P ≤ ε + A * dv σ p := by
  have := ch.prob
  by_cases hS : Nonempty S
  swap
  · exact absurd (⟨fun s => (hS ⟨s⟩).elim⟩ : IsEmpty S) (by
      intro hS'
      have := measure_univ (μ := π)
      rw [Set.univ_eq_empty_iff.mpr hS', measure_empty] at this; exact zero_ne_one this)
  obtain ⟨m₀⟩ := hS
  have c0 := T.pos
  have hC := (T.bl m₀).nn
  have n4 := m4_nn
  set Q := 3 * (C * m4) + 3 * (C * ((C / c) ^ 2 * 8) * (2 * m4)) with hQ
  have Q0 : 0 ≤ Q := by positivity
  set K := √((Q + 1) / (ε / 2)) with hK'
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have K2 : K ^ 2 = (Q + 1) / (ε / 2) := Real.sq_sqrt (by positivity)
  have QK : Q / K ^ 2 ≤ ε / 2 := by
    rw [K2, div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨A, hA, hcav⟩ := T.toTam.cav (π := π) T.m0 (φ := fun m g => h m g * clip K g) (fun m => (T.bl m).mul (clip_bl hK.le))
    (T.m0.mul ((clip_bl hK.le).meas.comp measurable_snd)) hp (by positivity : 0 < ε / 6)
  refine ⟨3 * A, by positivity, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  obtain ⟨f1, f2, f3⟩ := four_law (π := π) hσ
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hσ.ball
  have g4 : Integrable (fun x : E => ⟪x, m⟫ ^ 4) (stdGaussian E) := by
    refine (Integrable.congr ?_ (Eventually.of_forall fun x => rfl))
    have hi : Integrable (fun b : ℝ => (‖m‖ * b) ^ 4) g1 := (m4_int.const_mul (‖m‖ ^ 4)).congr (Eventually.of_forall fun b => by simp only; ring)
    by_cases hz : m = 0
    · rw [hz]; simp
    · have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hu : ‖(‖m‖)⁻¹ • m‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      rw [g1, ← inner_law hu] at hi
      refine (hi.comp_measurable (by fun_prop)).congr (Eventually.of_forall fun x => ?_)
      simp only [Function.comp]
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  have g5 : ∫ x : E, ⟪x, m⟫ ^ 4 ∂(stdGaussian E) ≤ m4 := by
    rw [inner_any m (F := fun x => x ^ 4) (by fun_prop)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact mul_le_of_le_one_left n4 (pow_le_one₀ (norm_nonneg _) m1)
  have g6 : Integrable (fun y : S × E => C * ((C / c) ^ 2 * (8 / K ^ 2) * (⟪y.2, m⟫ ^ 4 + m4))) (π.prod (stdGaussian E)) :=
    (((g4.comp_snd π).fun_add (integrable_const m4)).const_mul _).const_mul _
  have g7 : ∫ y : S × E, C * ((C / c) ^ 2 * (8 / K ^ 2) * (⟪y.2, m⟫ ^ 4 + m4)) ∂(π.prod (stdGaussian E)) ≤ C * ((C / c) ^ 2 * (8 / K ^ 2) * (2 * m4)) := by
    rw [integral_const_mul, integral_const_mul, integral_add (g4.comp_snd π) (integrable_const m4)]
    have : ∫ y : S × E, ⟪y.2, m⟫ ^ 4 ∂(π.prod (stdGaussian E)) = ∫ x : E, ⟪x, m⟫ ^ 4 ∂(stdGaussian E) := by
      rw [integral_prod _ (g4.comp_snd π)]; simp
    rw [this]
    simp only [integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hC
  set G : S × E → ℝ := fun y => sv (h y.1) σ y.2 * (sv (fun g => h y.1 g * clip K g) σ y.2 / sv (h y.1) σ y.2 -
    gm (fun g => h y.1 g * clip K g) p ⟪y.2, m⟫ / gm (h y.1) p ⟪y.2, m⟫) ^ 2 with hG
  have mφ : Measurable (Function.uncurry fun m g => h m g * clip K g) := T.m0.mul ((clip_bl hK.le).meas.comp measurable_snd)
  have k1 := svm_meas (E := E) T.m0 σ
  have k2 := svm_meas (E := E) mφ σ
  have k3 : Measurable fun y : S × E => gm (h y.1) p ⟪y.2, m⟫ := (gmm_meas T.m0 p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, m⟫))
  have k4 : Measurable fun y : S × E => gm (fun g => h y.1 g * clip K g) p ⟪y.2, m⟫ := (gmm_meas mφ p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, m⟫))
  have mG : Measurable G := k1.mul (((k2.div k1).sub (k4.div k3)).pow_const 2)
  have iG : Integrable G (π.prod (stdGaussian E)) := by
    have b1 (y : S × E) : |sv (fun g => h y.1 g * clip K g) σ y.2 / sv (h y.1) σ y.2| ≤ C * K / c := by
      have s := T.sv_rng (σ := σ) y.1 y.2
      rw [abs_div, abs_of_pos (c0.trans_le s.1)]
      exact div_le_div₀ (by positivity) (avg_bd fun v => ((T.bl y.1).mul (clip_bl hK.le)).bd _) c0 s.1
    have b2 (y : S × E) : |gm (fun g => h y.1 g * clip K g) p ⟪y.2, m⟫ / gm (h y.1) p ⟪y.2, m⟫| ≤ C * K / c := by
      have s := T.gm_rng y.1 p ⟪y.2, m⟫
      rw [abs_div, abs_of_pos (c0.trans_le s.1)]
      exact div_le_div₀ (by positivity) (avg_bd fun v => ((T.bl y.1).mul (clip_bl hK.le)).bd _) c0 s.1
    refine Integrable.of_bound mG.aestronglyMeasurable (C * (C * K / c + C * K / c) ^ 2) (Eventually.of_forall fun y => ?_)
    have s := T.sv_rng (σ := σ) y.1 y.2
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (c0.le.trans s.1)]
    exact mul_le_mul s.2 (pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (b1 y) (b2 y))) 2) (by positivity) hC
  have pt : ∀ᵐ y : S × E ∂(π.prod (stdGaussian E)), (rw1 E ch).ev σ y * (⟪y.2, mn ((rw1 E ch).po σ y)⟫ - rg h h1 p y.1 ⟪y.2, m⟫) ^ 2 ≤
      3 * (C / K ^ 2 * ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ) + 3 * G y + 3 * (C * ((C / c) ^ 2 * (8 / K ^ 2) * (⟪y.2, m⟫ ^ 4 + m4))) := by
    filter_upwards [f3] with y hy
    have s := T.rev_rng ch hσ y
    have p0 := c0.trans_le s.1
    have r1 := T.po_clip ch hσ hy hK
    rw [T.po_avg ch hσ (clip K) y] at r1
    have r2 := mul_le_mul s.2 (T.rg_clip h0 hp y.1 ⟪y.2, m⟫ hK) (sq_nonneg _) hC
    have r3 : (rw1 E ch).ev σ y * (sv (fun g => h y.1 g * clip K g) σ y.2 / sv (h y.1) σ y.2 - gm (fun g => h y.1 g * clip K g) p ⟪y.2, m⟫ / gm (h y.1) p ⟪y.2, m⟫) ^ 2 = G y := rfl
    set a := ⟪y.2, mn ((rw1 E ch).po σ y)⟫
    set a' := sv (fun g => h y.1 g * clip K g) σ y.2 / sv (h y.1) σ y.2
    set b' := gm (fun g => h y.1 g * clip K g) p ⟪y.2, m⟫ / gm (h y.1) p ⟪y.2, m⟫
    set b := rg h h1 p y.1 ⟪y.2, m⟫
    have key : (a - b) ^ 2 ≤ 3 * (a - a') ^ 2 + 3 * (a' - b') ^ 2 + 3 * (b - b') ^ 2 := by
      nlinarith [sq_nonneg ((a - a') - (a' - b')), sq_nonneg ((a - a') + (b - b')), sq_nonneg ((a' - b') + (b - b'))]
    have := mul_le_mul_of_nonneg_left key p0.le
    linarith
  have fin := integral_mono_of_nonneg (μ := π.prod (stdGaussian E)) (Eventually.of_forall fun y => mul_nonneg (c0.le.trans (T.rev_rng ch hσ y).1) (sq_nonneg _))
    ((((f1.const_mul (C / K ^ 2)).const_mul 3).fun_add (iG.const_mul 3)).fun_add (g6.const_mul 3)) pt
  rw [integral_add (((f1.const_mul (C / K ^ 2)).const_mul 3).fun_add (iG.const_mul 3)) (g6.const_mul 3), integral_add ((f1.const_mul (C / K ^ 2)).const_mul 3) (iG.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, f2] at fin
  have h3 := hcav E σ hσ
  refine fin.trans ?_
  have e : 3 * (C / K ^ 2 * m4) + 3 * (C * ((C / c) ^ 2 * (8 / K ^ 2) * (2 * m4))) = Q / K ^ 2 := by rw [hQ]; ring
  have : ∫ y, G y ∂(π.prod (stdGaussian E)) ≤ ε / 6 + A * dv σ p := h3
  linarith

end Full
