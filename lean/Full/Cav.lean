import Full.Base
import Full.Step
/-! One fresh row: posterior averages after the row in terms of the mean direction before it. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {C Λ : ℝ}

theorem gm_q (h : BL f C Λ) {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) (u : ℝ) : |gm f q u - gm f p u| ≤ Λ * √|q - p| := by
  have mf := h.meas
  have i (r : ℝ) : Integrable (fun z => f (u + √(1 - r) * z)) g1 :=
    Integrable.of_bound (mf.comp (by fun_prop : Measurable fun z => u + √(1 - r) * z)).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)
  unfold gm
  rw [← integral_sub (i q) (i p)]
  have b (z : ℝ) : ‖f (u + √(1 - q) * z) - f (u + √(1 - p) * z)‖ ≤ Λ * √|q - p| * |z| := by
    refine (h.lip _ _).trans ?_
    have e : u + √(1 - q) * z - (u + √(1 - p) * z) = (√(1 - q) - √(1 - p)) * z := by ring
    rw [e, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.nn') (abs_nonneg _)
    refine (sqrt_diff (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [abs_sub_comm]; congr 2; ring
  refine (norm_integral_le_of_norm_le (abs_g1_int.const_mul _) (Eventually.of_forall b)).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (mul_nonneg h.nn' (Real.sqrt_nonneg _)) abs_g1

theorem gm_lip (h : BL f C Λ) (q u w : ℝ) : |gm f q u - gm f q w| ≤ Λ * |u - w| := by
  have mf := h.meas
  have i (r : ℝ) : Integrable (fun z => f (r + √(1 - q) * z)) g1 :=
    Integrable.of_bound (mf.comp (by fun_prop : Measurable fun z => r + √(1 - q) * z)).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)
  unfold gm
  rw [← integral_sub (i u) (i w)]
  refine avg_bd fun z => (h.lip _ _).trans (le_of_eq ?_)
  congr 2; ring

theorem gm_bl (h : BL f C Λ) (q : ℝ) : BL (gm f q) C Λ := ⟨fun _ => avg_bd fun _ => h.bd _, gm_lip h q⟩

/-- A constant for fourth moments. -/
def m4 : ℝ := ∫ x : ℝ, x ^ 4 ∂g1

theorem m4_int : Integrable (fun x : ℝ => x ^ 4) g1 := by
  refine (exp_quarter.const_mul 32).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4)
  nlinarith [sq_nonneg x]

theorem m4_nn : 0 ≤ m4 := integral_nonneg fun x => by positivity

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {σ : Measure E}

/-- Distance between posterior averages and their limit, for a fresh Gaussian row and any reference value `p`. -/
theorem gapp (h : BL f C Λ) (hσ : Sph σ) {p : ℝ} (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, (sv f σ x - gm f p ⟪x, mn σ⟫) ^ 2 ∂(stdGaussian E) ≤ 18 * (C * Λ) * (ε + dv σ p / (2 * ε)) + 2 * Λ ^ 2 * dv σ p := by
  have := hσ.prob
  have mf := h.meas
  have m1 : ‖mn σ‖ ≤ 1 := mn_norm hσ.ball
  have q1 : ‖mn σ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) m1
  have hd := hσ.ball.mn_dv p
  have hd2 : dv σ (‖mn σ‖ ^ 2) ≤ 2 * dv σ p := by
    have := hσ.ball.dv_tri (‖mn σ‖ ^ 2) p
    rw [abs_sub_comm] at this; linarith
  have sm := sv_meas mf σ
  have gmm (q : ℝ) : Measurable fun x : E => gm f q ⟪x, mn σ⟫ := (gm_meas' mf _).comp (by fun_prop)
  have sb (x : E) : |sv f σ x| ≤ C := avg_bd fun v => h.bd _
  have gb (q : ℝ) (x : E) : |gm f q ⟪x, mn σ⟫| ≤ C := avg_bd fun v => h.bd _
  have i : Integrable (fun x : E => (sv f σ x - gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2) (stdGaussian E) :=
    Integrable.of_bound ((sm.sub (gmm _)).pow_const 2).aestronglyMeasurable ((C + C) ^ 2) (Eventually.of_forall fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (sb x) (gb _ x))) 2)
  have key (x : E) : (sv f σ x - gm f p ⟪x, mn σ⟫) ^ 2 ≤ 2 * (sv f σ x - gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2 + 2 * (Λ ^ 2 * dv σ p) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (gm_q h hp1 q1 ⟪x, mn σ⟫) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
    have h2 := mul_le_mul_of_nonneg_left hd (sq_nonneg Λ)
    nlinarith [sq_nonneg (sv f σ x - gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫ - (gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫ - gm f p ⟪x, mn σ⟫))]
  have h3 := integral_mono_of_nonneg (μ := stdGaussian E) (Eventually.of_forall fun x => sq_nonneg _) ((i.const_mul 2).fun_add (integrable_const (2 * (Λ ^ 2 * dv σ p))))
    (Eventually.of_forall key)
  rw [integral_add (i.const_mul 2) (integrable_const _), integral_const_mul] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  refine h3.trans ?_
  have h4 := gap_le h hσ hε
  have h5 : dv σ (‖mn σ‖ ^ 2) / (4 * ε) ≤ dv σ p / (2 * ε) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have := mul_le_mul_of_nonneg_left (add_le_add_right h5 ε) (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (mul_nonneg h.nn h.nn'))
  linarith

theorem frac_diff {a b a' b' c K : ℝ} (hc : 0 < c) (hb : c ≤ b) (hb' : c ≤ b') (hK : |a'| ≤ K * b') :
    (a / b - a' / b') ^ 2 ≤ 2 / c ^ 2 * ((a - a') ^ 2 + K ^ 2 * (b - b') ^ 2) := by
  have b0 : 0 < b := hc.trans_le hb
  have b0' : 0 < b' := hc.trans_le hb'
  have e : a / b - a' / b' = ((a - a') - a' / b' * (b - b')) / b := by field_simp; ring
  have hr : (a' / b') ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs (a' / b')]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_div, abs_of_pos b0', div_le_iff₀ b0']; exact hK
  rw [e, div_pow, div_le_iff₀ (by positivity)]
  have h1 : ((a - a') - a' / b' * (b - b')) ^ 2 ≤ 2 * ((a - a') ^ 2 + K ^ 2 * (b - b') ^ 2) := by
    have := mul_le_mul_of_nonneg_right hr (sq_nonneg (b - b'))
    nlinarith [sq_nonneg ((a - a') + a' / b' * (b - b'))]
  refine h1.trans ?_
  have h2 : 1 ≤ b ^ 2 / c ^ 2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hc.le hb 2
  have h3 : 0 ≤ (a - a') ^ 2 + K ^ 2 * (b - b') ^ 2 := by positivity
  calc 2 * ((a - a') ^ 2 + K ^ 2 * (b - b') ^ 2) ≤ 2 * ((a - a') ^ 2 + K ^ 2 * (b - b') ^ 2) * (b ^ 2 / c ^ 2) := le_mul_of_one_le_right (by positivity) h2
    _ = _ := by ring

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {c : ℝ}

theorem svm_meas {φ : S → ℝ → ℝ} (mφ : Measurable (Function.uncurry φ)) (σ : Measure E) [SFinite σ] : Measurable fun y : S × E => sv (φ y.1) σ y.2 := by
  have : StronglyMeasurable fun q : (S × E) × E => φ q.1.1 ⟪q.1.2, q.2⟫ :=
    (mφ.comp (by fun_prop : Measurable fun q : (S × E) × E => (q.1.1, ⟪q.1.2, q.2⟫))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem gmm_meas {φ : S → ℝ → ℝ} (mφ : Measurable (Function.uncurry φ)) (p : ℝ) : Measurable fun y : S × ℝ => gm (φ y.1) p y.2 := by
  have : StronglyMeasurable fun q : (S × ℝ) × ℝ => φ q.1.1 (q.1.2 + √(1 - p) * q.2) :=
    (mφ.comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, q.1.2 + √(1 - p) * q.2))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem pair_int [IsProbabilityMeasure π] {F : S × E → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B) {K : ℝ}
    (h : ∀ m, ∫ x, F (m, x) ∂(stdGaussian E) ≤ K) : ∫ y, F y ∂(π.prod (stdGaussian E)) ≤ K := by
  have i : Integrable F (π.prod (stdGaussian E)) := Integrable.of_bound mF.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [integral_prod _ i]
  have := integral_mono i.integral_prod_left (integrable_const K) h
  simpa using this

/-- Posterior averages of a bounded Lipschitz family after one fresh row. -/
theorem Tam.cav (T : Tam h c C Λ) [IsProbabilityMeasure π] (hm : Measurable (Function.uncurry h)) {φ : S → ℝ → ℝ} {K L : ℝ}
    (hφ : ∀ m, BL (φ m) K L) (mφ : Measurable (Function.uncurry φ)) {p : ℝ} (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      ∫ y, sv (h y.1) σ y.2 * (sv (φ y.1) σ y.2 / sv (h y.1) σ y.2 - gm (φ y.1) p ⟪y.2, mn σ⟫ / gm (h y.1) p ⟪y.2, mn σ⟫) ^ 2 ∂(π.prod (stdGaussian E)) ≤
        ε + A * dv σ p := by
  by_cases hS : Nonempty S
  swap
  · exact absurd (⟨fun s => (hS ⟨s⟩).elim⟩ : IsEmpty S) (by
      intro hS'
      have := measure_univ (μ := π)
      rw [Set.univ_eq_empty_iff.mpr hS', measure_empty] at this; exact zero_ne_one this)
  obtain ⟨m₀⟩ := hS
  have c0 := T.pos
  have hK := (hφ m₀).nn
  have hL := (hφ m₀).nn'
  have hC := (T.bl m₀).nn
  have hΛ := (T.bl m₀).nn'
  set k := K / c with hk
  have k0 : 0 ≤ k := div_nonneg hK c0.le
  set Q := C * (2 / c ^ 2) with hQ
  have Q0 : 0 ≤ Q := by positivity
  set R := 18 * (K * L) + k ^ 2 * (18 * (C * Λ)) with hR
  have R0 : 0 ≤ R := by positivity
  set δ := ε / (Q * R + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have hδ1 : Q * R * δ ≤ ε := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨Q * (R / (2 * δ) + 2 * L ^ 2 + k ^ 2 * (2 * Λ ^ 2)), by positivity, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  have m1 := svm_meas (E := E) hm σ
  have m2 := svm_meas (E := E) mφ σ
  have m3 : Measurable fun y : S × E => gm (h y.1) p ⟪y.2, mn σ⟫ := (gmm_meas hm p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, mn σ⟫))
  have m4 : Measurable fun y : S × E => gm (φ y.1) p ⟪y.2, mn σ⟫ := (gmm_meas mφ p).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, mn σ⟫))
  have s1 (m : S) (x : E) := T.sv_rng (σ := σ) m x
  have s2 (m : S) (x : E) := T.gm_rng m p ⟪x, mn σ⟫
  have b1 (m : S) (x : E) : |sv (φ m) σ x| ≤ K := avg_bd fun v => (hφ m).bd _
  have b2 (m : S) (x : E) : |gm (φ m) p ⟪x, mn σ⟫| ≤ K := avg_bd fun v => (hφ m).bd _
  have b3 (m : S) (x : E) : |gm (φ m) p ⟪x, mn σ⟫| ≤ k * gm (h m) p ⟪x, mn σ⟫ := by
    refine (b2 m x).trans ?_
    rw [hk, div_mul_eq_mul_div, le_div_iff₀ c0]; exact mul_le_mul_of_nonneg_left (s2 m x).1 hK
  have pt (m : S) (x : E) : sv (h m) σ x * (sv (φ m) σ x / sv (h m) σ x - gm (φ m) p ⟪x, mn σ⟫ / gm (h m) p ⟪x, mn σ⟫) ^ 2 ≤
      Q * ((sv (φ m) σ x - gm (φ m) p ⟪x, mn σ⟫) ^ 2 + k ^ 2 * (sv (h m) σ x - gm (h m) p ⟪x, mn σ⟫) ^ 2) := by
    refine (mul_le_mul (s1 m x).2 (frac_diff c0 (s1 m x).1 (s2 m x).1 (b3 m x)) (sq_nonneg _) hC).trans (le_of_eq ?_)
    rw [hQ]; ring
  have n1 (m : S) (x : E) : 0 ≤ sv (h m) σ x * (sv (φ m) σ x / sv (h m) σ x - gm (φ m) p ⟪x, mn σ⟫ / gm (h m) p ⟪x, mn σ⟫) ^ 2 :=
    mul_nonneg (c0.le.trans (s1 m x).1) (sq_nonneg _)
  have q1 (m : S) (x : E) : (sv (φ m) σ x - gm (φ m) p ⟪x, mn σ⟫) ^ 2 ≤ (K + K) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (b1 m x) (b2 m x))) 2
  have q2 (m : S) (x : E) : (sv (h m) σ x - gm (h m) p ⟪x, mn σ⟫) ^ 2 ≤ (C + C) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (avg_bd fun v => (T.bl m).bd _) (avg_bd fun v => (T.bl m).bd _))) 2
  refine pair_int (m1.mul (((m2.div m1).sub (m4.div m3)).pow_const 2)) (B := Q * ((K + K) ^ 2 + k ^ 2 * (C + C) ^ 2)) (fun y => ?_) fun m => ?_
  · change |sv (h y.1) σ y.2 * (sv (φ y.1) σ y.2 / sv (h y.1) σ y.2 - gm (φ y.1) p ⟪y.2, mn σ⟫ / gm (h y.1) p ⟪y.2, mn σ⟫) ^ 2| ≤ _
    rw [abs_of_nonneg (n1 y.1 y.2)]
    exact (pt y.1 y.2).trans (mul_le_mul_of_nonneg_left (add_le_add (q1 _ _) (mul_le_mul_of_nonneg_left (q2 _ _) (sq_nonneg k))) Q0)
  · have mm1 : Measurable fun x : E => (sv (φ m) σ x - gm (φ m) p ⟪x, mn σ⟫) ^ 2 :=
      ((m2.comp measurable_prodMk_left).sub (m4.comp (measurable_prodMk_left (x := m)))).pow_const 2
    have mm2 : Measurable fun x : E => (sv (h m) σ x - gm (h m) p ⟪x, mn σ⟫) ^ 2 :=
      ((m1.comp measurable_prodMk_left).sub (m3.comp (measurable_prodMk_left (x := m)))).pow_const 2
    have i1 : Integrable (fun x : E => (sv (φ m) σ x - gm (φ m) p ⟪x, mn σ⟫) ^ 2) (stdGaussian E) :=
      Integrable.of_bound mm1.aestronglyMeasurable ((K + K) ^ 2) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact q1 m x)
    have i2 : Integrable (fun x : E => (sv (h m) σ x - gm (h m) p ⟪x, mn σ⟫) ^ 2) (stdGaussian E) :=
      Integrable.of_bound mm2.aestronglyMeasurable ((C + C) ^ 2) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact q2 m x)
    have h1 := integral_mono_of_nonneg (μ := stdGaussian E) (Eventually.of_forall (n1 m)) ((i1.fun_add (i2.const_mul (k ^ 2))).const_mul Q)
      (Eventually.of_forall (pt m))
    rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul] at h1
    refine h1.trans ?_
    have g1 := gapp (hφ m) hσ hp1 δ0
    have g2 := gapp (T.bl m) hσ hp1 δ0
    have g3 := mul_le_mul_of_nonneg_left (add_le_add g1 (mul_le_mul_of_nonneg_left g2 (sq_nonneg k))) Q0
    refine g3.trans ?_
    have : Q * (18 * (K * L) * (δ + dv σ p / (2 * δ)) + 2 * L ^ 2 * dv σ p + k ^ 2 * (18 * (C * Λ) * (δ + dv σ p / (2 * δ)) + 2 * Λ ^ 2 * dv σ p)) =
        Q * R * δ + Q * (R / (2 * δ) + 2 * L ^ 2 + k ^ 2 * (2 * Λ ^ 2)) * dv σ p := by rw [hR]; ring
    rw [this]; linarith

end Full
