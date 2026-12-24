import Full.Trans
/-! Transport inequality for the discrete cost. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Distance from one is controlled by the entropy integrand. -/
theorem kl_one {t δ : ℝ} (ht : 0 ≤ t) (h0 : 0 < δ) (h1 : δ ≤ 1) : max 0 (t - 1) ≤ δ⁻¹ * klFun t + δ := by
  have k0 := klFun_nonneg ht
  refine max_le (by positivity) ?_
  have h2 : t * δ - (Real.exp δ - 1) ≤ klFun t := by
    rcases ht.eq_or_lt with rfl | h
    · have := Real.add_one_le_exp δ
      simp [klFun]; linarith
    · have h3 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos δ) h)
      rw [Real.log_div (Real.exp_pos δ).ne' h.ne', Real.log_exp] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 h.le
      have h5 : t * (Real.exp δ / t - 1) = Real.exp δ - t := by field_simp
      rw [klFun]; linarith
  have h6 : Real.exp δ - 1 - δ ≤ δ ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_pos h0]; exact h1)
    exact (le_abs_self _).trans this
  have h7 : t - 1 ≤ δ⁻¹ * (klFun t + δ ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ h0]; nlinarith
  calc t - 1 ≤ δ⁻¹ * (klFun t + δ ^ 2) := h7
    _ = _ := by field_simp

/-- Discrete cost. -/
def dc {X : Type} (x y : X) : ℝ≥0∞ := by classical exact if x = y then 0 else 1

theorem dc_self {X : Type} (x : X) : dc x x = 0 := by simp [dc]
theorem dc_le {X : Type} (x y : X) : dc x y ≤ 1 := by unfold dc; split_ifs <;> simp

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem dc_meas [MeasurableEq X] : Measurable (Function.uncurry (dc (X := X))) := by
  classical
  have h : MeasurableSet {q : X × X | q.1 = q.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have e : Function.uncurry (dc (X := X)) = fun q : X × X => if q.1 = q.2 then (0:ℝ≥0∞) else 1 := by
    funext q; simp only [Function.uncurry, dc]
  rw [e]; exact Measurable.ite h measurable_const measurable_const

/-- **Transport inequality for the discrete cost.** -/
theorem tc_dis [MeasurableEq X] [IsProbabilityMeasure μ] {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : TC μ dc (ENNReal.ofReal δ⁻¹) (ENNReal.ofReal δ) := by
  classical
  intro A _ f mf f0 f1
  have mo : Measurable fun q : A × X => ENNReal.ofReal (f q.1 q.2) := mf.ennreal_ofReal
  have ma (a : A) : Measurable (f a) := mf.comp measurable_prodMk_left
  let pl (a : A) (y : X) : ℝ≥0∞ := ENNReal.ofReal (max 0 (1 - f a y))
  have mpl : Measurable fun q : A × X => pl q.1 q.2 := (measurable_const.max (measurable_const.sub mf)).ennreal_ofReal
  let θ (a : A) : ℝ≥0∞ := ∫⁻ y, pl a y ∂μ
  have mθ : Measurable θ := mpl.lintegral_prod_right'
  have pl1 (a : A) (y : X) : pl a y ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (max_le zero_le_one (by linarith [f0 a y]))
  have θ1 (a : A) : θ a ≠ ⊤ := ((lintegral_mono (pl1 a)).trans_lt (by simp)).ne
  let w (a : A) (y : X) : ℝ≥0∞ := if θ a = 0 then 1 else pl a y * (θ a)⁻¹
  have mw : Measurable fun q : A × X => w q.1 q.2 :=
    Measurable.ite ((mθ.comp measurable_fst) (measurableSet_singleton 0)) measurable_const (mpl.mul (mθ.comp measurable_fst).inv)
  have w1 (a : A) : ∫⁻ y, w a y ∂μ = 1 := by
    by_cases h : θ a = 0
    · simp [w, h]
    · simp only [w, h, if_false]
      have m1 : Measurable fun y => pl a y := mpl.comp measurable_prodMk_left
      rw [lintegral_mul_const _ m1]
      exact ENNReal.mul_inv_cancel h (θ1 a)
  have wθ (a : A) (G : X → ℝ≥0∞) : θ a * ∫⁻ y, w a y * G y ∂μ = ∫⁻ y, pl a y * G y ∂μ := by
    by_cases h : θ a = 0
    · rw [h, zero_mul]
      have h2 : (fun y => pl a y) =ᵐ[μ] 0 := (lintegral_eq_zero_iff (mpl.comp measurable_prodMk_left)).mp h
      symm
      rw [lintegral_eq_zero_of_ae_eq_zero]
      exact h2.mono fun y hy => by simp only [Pi.zero_apply] at hy ⊢; rw [hy, zero_mul]
    · simp only [w, h, if_false]
      rw [← lintegral_const_mul' _ _ (θ1 a)]
      refine lintegral_congr fun y => ?_
      rw [← mul_assoc, mul_comm (pl a y), ← mul_assoc, ENNReal.mul_inv_cancel h (θ1 a), one_mul]
  let g (q : A × X) : ℝ := min 1 (f q.1 q.2)⁻¹
  have mg : Measurable g := measurable_const.min mf.inv
  have g0 (q) : 0 ≤ g q := le_min zero_le_one (inv_nonneg.mpr (f0 _ _))
  have g1 (q) : g q ≤ 1 := min_le_left _ _
  have fg (a : A) (x : X) : ENNReal.ofReal (f a x) * ENNReal.ofReal (g (a, x)) = ENNReal.ofReal (min (f a x) 1) := by
    rw [← ENNReal.ofReal_mul (f0 _ _)]; congr 1
    rcases (f0 a x).eq_or_lt with h | h
    · simp [← h]
    · simp only [g]; rw [mul_min_of_nonneg _ _ h.le, mul_one, mul_inv_cancel₀ h.ne']
  have fg' (a : A) (x : X) : ENNReal.ofReal (f a x) * ENNReal.ofReal (1 - g (a, x)) = ENNReal.ofReal (max 0 (f a x - 1)) := by
    rw [← ENNReal.ofReal_mul (f0 _ _)]; congr 1
    rcases (f0 a x).eq_or_lt with h | h
    · simp [← h]
    · simp only [g]
      rw [mul_sub, mul_min_of_nonneg _ _ h.le, mul_one, mul_inv_cancel₀ h.ne']
      rcases le_total (f a x) 1 with h2 | h2
      · rw [min_eq_left h2, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h2, max_eq_right (by linarith)]
  have θ2 (a : A) : ∫⁻ x, ENNReal.ofReal (max 0 (f a x - 1)) ∂μ = θ a := by
    have i : Integrable (f a) μ := ⟨(ma a).aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (f0 a)), f1 a]; exact ENNReal.one_lt_top⟩
    have e1 : ∫ x, f a x ∂μ = 1 := by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (f0 a)) (ma a).aestronglyMeasurable, f1 a, ENNReal.toReal_one]
    have i1 : Integrable (fun x => max 0 (f a x - 1)) μ := (integrable_const (0:ℝ)).sup (i.sub (integrable_const 1))
    have i2 : Integrable (fun x => max 0 (1 - f a x)) μ := (integrable_const (0:ℝ)).sup ((integrable_const 1).sub i)
    have e2 : ∫ x, max 0 (f a x - 1) ∂μ = ∫ x, max 0 (1 - f a x) ∂μ := by
      rw [← sub_eq_zero, ← integral_sub i1 i2]
      have : (fun x => max 0 (f a x - 1) - max 0 (1 - f a x)) = fun x => f a x - 1 := by
        funext x
        rcases le_total (f a x) 1 with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [this, integral_sub i (integrable_const 1), e1]; simp
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun _ => le_max_left _ _), e2,
      ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun _ => le_max_left _ _)]
  let K1 : Kernel (A × X) X := (Kernel.deterministic Prod.snd measurable_snd).withDensity fun q _ => ENNReal.ofReal (g q)
  let K2 : Kernel (A × X) X := (Kernel.const _ μ).withDensity fun q y => ENNReal.ofReal (1 - g q) * w q.1 y
  have mk1 : Measurable (Function.uncurry fun (q : A × X) (_ : X) => ENNReal.ofReal (g q)) := mg.ennreal_ofReal.comp measurable_fst
  have mk2 : Measurable (Function.uncurry fun (q : A × X) (y : X) => ENNReal.ofReal (1 - g q) * w q.1 y) :=
    ((measurable_const.sub mg).ennreal_ofReal.comp measurable_fst).mul (mw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have L (q : A × X) {G : X → ℝ≥0∞} (mG : Measurable G) : ∫⁻ y, G y ∂((K1 + K2) q) = ENNReal.ofReal (g q) * G q.2 + ENNReal.ofReal (1 - g q) * ∫⁻ y, w q.1 y * G y ∂μ := by
    have m2 : Measurable fun y => ENNReal.ofReal (1 - g q) * w q.1 y := mk2.comp measurable_prodMk_left
    rw [add_apply, lintegral_add_measure]
    congr 1
    · rw [Kernel.withDensity_apply _ mk1, lintegral_withDensity_eq_lintegral_mul _ measurable_const mG, Kernel.deterministic_apply,
        lintegral_dirac' _ (measurable_const.mul mG)]; rfl
    · rw [Kernel.withDensity_apply _ mk2, lintegral_withDensity_eq_lintegral_mul _ m2 mG, Kernel.const_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun y => mul_assoc _ _ _
  have pt (a : A) {G : X → ℝ≥0∞} (mG : Measurable G) : ∫⁻ x, ENNReal.ofReal (f a x) * ∫⁻ y, G y ∂((K1 + K2) (a, x)) ∂μ =
      ∫⁻ x, ENNReal.ofReal (min (f a x) 1) * G x ∂μ + ∫⁻ y, pl a y * G y ∂μ := by
    have m1 : Measurable fun x => ENNReal.ofReal (min (f a x) 1) * G x := ((ma a).min measurable_const).ennreal_ofReal.mul mG
    have m3 : Measurable fun x => ENNReal.ofReal (max 0 (f a x - 1)) := (measurable_const.max ((ma a).sub measurable_const)).ennreal_ofReal
    rw [← wθ a G, ← θ2 a, ← lintegral_mul_const _ m3, ← lintegral_add_left m1]
    refine lintegral_congr fun x => ?_
    rw [L (a, x) mG, mul_add, ← mul_assoc, ← mul_assoc, fg, fg']
  refine ⟨K1 + K2, ⟨fun q => ⟨?_⟩⟩, fun a G mG => ?_, fun a => ?_⟩
  · have := L q (G := fun _ => 1) measurable_const
    rw [lintegral_one] at this
    simp only [mul_one, w1] at this
    rw [this, ← ENNReal.ofReal_add (g0 q) (by linarith [g1 q])]; simp
  · have m1 : Measurable fun x => ENNReal.ofReal (min (f a x) 1) * G x := ((ma a).min measurable_const).ennreal_ofReal.mul mG
    rw [pt a mG, ← lintegral_add_left m1]
    refine lintegral_congr fun x => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (le_min (f0 a x) zero_le_one) (le_max_left _ _)]
    have : min (f a x) 1 + max 0 (1 - f a x) = 1 := by
      rcases le_total (f a x) 1 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [this, ENNReal.ofReal_one, one_mul]
  · have md (x : X) : Measurable (dc x) := dc_meas.comp measurable_prodMk_left
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (max 0 (f a x - 1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          beta_reduce
          rw [L (a, x) (md x), dc_self, mul_zero, zero_add, ← mul_assoc, fg']
          refine mul_le_of_le_one_right' ?_
          rw [← w1 a]
          exact lintegral_mono fun y => mul_le_of_le_one_right' (dc_le x y)
      _ ≤ ∫⁻ x, (ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (klFun (f a x)) + ENNReal.ofReal δ) ∂μ := by
          refine lintegral_mono fun x => ?_
          beta_reduce
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (klFun_nonneg (f0 a x))) h0.le]
          exact ENNReal.ofReal_le_ofReal (kl_one (f0 a x) h0 h1)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]; rfl
end Full
