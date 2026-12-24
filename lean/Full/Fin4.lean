import Full.Fin3
/-! Moments under the reference law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Mean square operator norm of a Gaussian matrix. -/
theorem be_op (hl : 0 < l) : ∃ B : ℝ, 0 ≤ B ∧ ∀ d n : ℕ, 1 ≤ n → (d : ℝ) ≤ 2 * l * n → Mb (be (Ed d) n) (fun w => ‖rm w‖ ^ 2) (B * n) := by
  have g0 : 0 < g4 := one_pos.trans_le g4_one
  set a := Real.log g4 + 2 * l * Real.log 2 with ha
  have a0 : 0 ≤ a := add_nonneg (Real.log_nonneg g4_one) (by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity)
  refine ⟨16 * (2 * a + 2), by positivity, fun d n hn hd => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : g4 ^ n * 2 ^ Module.finrank ℝ (Ed d) ≤ Real.exp (a * n) := by
    have e1 : g4 ^ n = Real.exp (Real.log g4 * n) := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log g0]
    have e2 : (2:ℝ) ^ Module.finrank ℝ (Ed d) ≤ Real.exp (2 * l * Real.log 2 * n) := by
      rw [show Module.finrank ℝ (Ed d) = d by simp, ← Real.exp_log (pow_pos two_pos d), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hd (Real.log_nonneg (one_le_two (α := ℝ)))
      linarith
    rw [ha, add_mul, Real.exp_add, e1]
    exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
  have h3 : ∫⁻ w, ENNReal.ofReal (Real.exp (‖rm w‖ ^ 2 / 16)) ∂(be (Ed d) n) ≤ ENNReal.ofReal (Real.exp (a * n)) := op_null.trans (ENNReal.ofReal_le_ofReal h2)
  have mE : Measurable fun w : Fin n → Ed d => Real.exp (‖rm w‖ ^ 2 / 16) := Real.measurable_exp.comp ((rm_meas.pow_const 2).div_const 16)
  have i1 : Mb (be (Ed d) n) (fun w => Real.exp (‖rm w‖ ^ 2 / 16)) (Real.exp (a * n)) := Mb.of_lint mE (fun w => (Real.exp_pos _).le) (Real.exp_pos _).le h3
  have i2 := ((Mb.const (μ := be (Ed d) n) (2 * a * n)).add ((i1.cmul (a := Real.exp (-(a * n))) (Real.exp_pos _).le).cmul (a := 2) (by norm_num))).cmul (a := 16) (by norm_num)
  refine (i2.mono (rm_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun w => sq_nonneg _) (Eventually.of_forall fun w => ?_)).le ?_
  · have := pow_exp 1 (by positivity : 0 ≤ ‖rm w‖ ^ 2 / 16) (by positivity : 0 ≤ 2 * a * n)
    have e : -(2 * a * n / 2) = -(a * n) := by ring
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, e] at this
    linarith
  · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem Mb.snd {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : W → ℝ} {B : ℝ} (h : Mb ν F B) :
    Mb (μ.prod ν) (fun q => F q.2) B := h.map measurable_snd Measure.snd_prod
theorem Mb.fst {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : Z → ℝ} {B : ℝ} (h : Mb μ F B) :
    Mb (μ.prod ν) (fun q => F q.1) B := h.map measurable_fst Measure.fst_prod

theorem Mb.pi_sum {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {F : Z → ℝ} {B : ℝ} (h : Mb ν F B) (n : ℕ) : Mb (Measure.pi fun _ : Fin n => ν) (fun q => ∑ i, F (q i)) (B * n) := by
  have h1 := Mb.sum (s := Finset.univ) (F := fun (i : Fin n) (q : Fin n → Z) => F (q i)) (B := fun _ => B) fun i _ => h.map (measurable_pi_apply i) (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  refine h1.le (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 < p)
include T hp h0

include ch in
/-- Means under the law of a pair. -/
theorem nu_mb {ψ : S → ℝ → ℝ} (mψ : Measurable (Function.uncurry ψ)) (ψ0 : ∀ m u, 0 ≤ ψ m u) {A : ℝ} (hψ : ∀ m u, ψ m (rg h h1 p m u) ≤ A * (1 + u ^ 4)) :
    Mb (nu π h h1 h2 p) (fun q => ψ q.1 (√p * q.2)) (lm π h p fun m u => ψ m (rg h h1 p m u)) := by
  have := ch.prob
  have s0 : √p ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have m0 : Measurable (Function.uncurry fun m u => ψ m (rg h h1 p m u)) := mψ.comp (measurable_fst.prodMk (T.rg_meas p))
  have i1 := (lm_int (π := π) T.toTam ch.meas (B := A) m0 (fun m u => by rw [abs_of_nonneg (ψ0 _ _)]; exact hψ m u) hp.le).1
  have g0 (q : S × ℝ) : 0 ≤ gm (h q.1) p (√p * q.2) := integral_nonneg fun _ => ch.nn _ _
  have e1 (q : S × ℝ) : 0 ≤ gm (h q.1) p (√p * q.2) * ψ q.1 (rg h h1 p q.1 (√p * q.2)) := mul_nonneg (g0 q) (ψ0 _ _)
  have m1 : Measurable fun q : S × ℝ => ψ q.1 (√p * q.2) := mψ.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
  refine Mb.of_lint m1 (fun q => ψ0 _ _) (integral_nonneg e1) ?_
  rw [T.nu_lint hp h0 ch m1.ennreal_ofReal, lm, ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall e1)]
  refine lintegral_mono fun q => le_of_eq ?_
  rw [ENNReal.ofReal_mul (g0 q)]
  simp only
  rw [← mul_assoc, mul_inv_cancel₀ s0, one_mul]

include ch in
/-- Sums over the pairs of the reference law. -/
theorem ref_sum {F : S × ℝ → ℝ} {B a : ℝ} (hF : Mb (nu π h h1 h2 p) F B) : Mb ((ar π h h1 h2 p E n a).prod (be E n)) (fun q => ∑ i, F (q.1.2.1 i)) (B * n) := by
  have := T.nu_prob hp h0 ch
  have pa : IsProbabilityMeasure ((stdGaussian E).map fun x => a • x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure (ar π h h1 h2 p E n a) := by unfold ar; infer_instance
  have h1 : Mb (ar π h h1 h2 p E n a) (fun b => ∑ i, F (b.2.1 i)) (B * n) := ((hF.pi_sum n).fst (ν := stdGaussian E)).snd (μ := (stdGaussian E).map fun x => a • x)
  exact h1.fst

theorem rg_four : ∃ A : ℝ, 0 ≤ A ∧ ∀ m u, rg h h1 p m u ^ 4 ≤ A * (1 + u ^ 4) := by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  refine ⟨8 * (1 + K ^ 4), by positivity, fun m u => ?_⟩
  have b1 : |(1 - p) * sc h h1 p m u| ≤ K := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have := (hK p m).1.bd u
    have := abs_nonneg (sc h h1 p m u)
    nlinarith
  have b2 : ((1 - p) * sc h h1 p m u) ^ 4 ≤ K ^ 4 := by
    rw [← (by decide : Even 4).pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 4
  have b3 := four_add u ((1 - p) * sc h h1 p m u)
  have e : rg h h1 p m u = u + (1 - p) * sc h h1 p m u := rfl
  rw [e]
  have : 0 ≤ K ^ 4 * u ^ 4 := by positivity
  have : 0 ≤ u ^ 4 := by positivity
  nlinarith
end Smo
end
end Full
