import Full.Axs2
/-! Decomposition of two nearby channels into a common part and two small remainders. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h' c : S → ℝ → ℝ} {θ : ℝ}

/-- Positive part of the logarithm. -/
def lg (x : ℝ) : ℝ := max (Real.log x) 0
theorem lg_nn (x : ℝ) : 0 ≤ lg x := le_max_right _ _
theorem lg_meas : Measurable lg := Real.measurable_log.max measurable_const
theorem lg_le {x : ℝ} (hx : 0 ≤ x) : lg x ≤ x := max_le (Real.log_le_self hx) hx
theorem lg_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : lg x ≤ lg y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; simp [lg]
  · exact max_le_max (Real.log_le_log h0 h) le_rfl
theorem lg_kl {x : ℝ} (hx : 0 ≤ x) : x * lg x ≤ klFun x + x := by
  rcases le_total 0 (Real.log x) with h1 | h1
  · rw [lg, max_eq_left h1, klFun]; linarith
  · rw [lg, max_eq_right h1, mul_zero]; exact add_nonneg (klFun_nonneg hx) hx
/-- Young's inequality for the entropy. -/
theorem kl_young {x y : ℝ} (hx : 0 ≤ x) : x * y ≤ klFun x + Real.exp y - 1 := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; simp [klFun, (Real.exp_pos y).le]
  · have h1 := Real.add_one_le_exp (y - Real.log x)
    rw [Real.exp_sub, Real.exp_log h0, le_div_iff₀ h0] at h1
    unfold klFun; nlinarith

theorem Chan.sq_int (ch : Chan π h) : Integrable (fun p : S × ℝ => h p.1 p.2 * p.2 ^ 2) (π.prod g1) := by
  have := ch.prob
  have i1 : Integrable (fun p : S × ℝ => Real.exp (p.2 ^ 2 / 4)) (π.prod g1) := exp_quarter.comp_snd π
  refine Integrable.mono' ((ch.ent.add i1).const_mul 4) (ch.meas.mul (by fun_prop : Measurable fun p : S × ℝ => p.2 ^ 2)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ch.nn _ _) (sq_nonneg _))]
  have := kl_young (y := p.2 ^ 2 / 4) (ch.nn p.1 p.2)
  simp only [Pi.add_apply]
  linarith

theorem Chan.lg_int (ch : Chan π h) : Integrable (fun p : S × ℝ => h p.1 p.2 * lg (h p.1 p.2)) (π.prod g1) := by
  refine Integrable.mono' (ch.ent.add ch.int) (ch.meas.mul (lg_meas.comp ch.meas)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (ch.nn _ _) (lg_nn _))]
  exact lg_kl (ch.nn _ _)

/-- Remainder after removing a part of a density. -/
theorem kl_part {u x θ : ℝ} (hu : 0 ≤ u) (hx : u ≤ x) (h0 : 0 < θ) : θ * klFun (u / θ) ≤ u * lg x - u * Real.log θ + θ - u := by
  have e : θ * klFun (u / θ) = u * Real.log (u / θ) + θ - u := by unfold klFun; field_simp
  rw [e]
  rcases hu.eq_or_lt with h1 | h1
  · rw [← h1]; simp
  · rw [Real.log_div h1.ne' h0.ne']
    have h2 : Real.log u ≤ lg x := (Real.log_le_log h1 hx).trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left h2 hu]

/-- **The remainder is a channel with small entropy and small second moment.** -/
theorem part (ch : Chan π h) (mc : Measurable (Function.uncurry c)) (c0 : ∀ m x, 0 ≤ c m x) (c1 : ∀ m x, c m x ≤ h m x) (h0 : 0 < θ) (hθ : ∫ p : S × ℝ, c p.1 p.2 ∂(π.prod g1) = 1 - θ) :
    Chan π (fun m x => (h m x - c m x) / θ) ∧
      θ * ∫ p : S × ℝ, klFun ((h p.1 p.2 - c p.1 p.2) / θ) ∂(π.prod g1) ≤ ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) * lg (h p.1 p.2) ∂(π.prod g1) - θ * Real.log θ ∧
      Mb (markLaw π fun m x => (h m x - c m x) / θ) (fun p => p.2 ^ 2) (θ⁻¹ * ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) * p.2 ^ 2 ∂(π.prod g1)) := by
  have := ch.prob
  have ic : Integrable (fun p : S × ℝ => c p.1 p.2) (π.prod g1) := Integrable.mono' ch.int mc.aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (c0 _ _)]; exact c1 _ _)
  have iu := ch.int.sub ic
  have mu : Measurable fun p : S × ℝ => h p.1 p.2 - c p.1 p.2 := ch.meas.sub mc
  have u0 (p : S × ℝ) : 0 ≤ h p.1 p.2 - c p.1 p.2 := sub_nonneg.mpr (c1 _ _)
  have u1 (p : S × ℝ) : h p.1 p.2 - c p.1 p.2 ≤ h p.1 p.2 := sub_le_self _ (c0 _ _)
  have one : ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) ∂(π.prod g1) = θ := by
    rw [integral_sub ch.int ic, hθ, show ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 from ch.one]; ring
  have il : Integrable (fun p : S × ℝ => (h p.1 p.2 - c p.1 p.2) * lg (h p.1 p.2)) (π.prod g1) :=
    Integrable.mono' ch.lg_int (mu.mul (lg_meas.comp ch.meas)).aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (u0 _) (lg_nn _))]; exact mul_le_mul_of_nonneg_right (u1 _) (lg_nn _))
  have is : Integrable (fun p : S × ℝ => (h p.1 p.2 - c p.1 p.2) * p.2 ^ 2) (π.prod g1) :=
    Integrable.mono' ch.sq_int (mu.mul (by fun_prop : Measurable fun p : S × ℝ => p.2 ^ 2)).aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (u0 _) (sq_nonneg _))]; exact mul_le_mul_of_nonneg_right (u1 _) (sq_nonneg _))
  have R : Integrable (fun p : S × ℝ => (h p.1 p.2 - c p.1 p.2) * lg (h p.1 p.2) - (h p.1 p.2 - c p.1 p.2) * Real.log θ + θ - (h p.1 p.2 - c p.1 p.2)) (π.prod g1) :=
    ((il.sub (iu.mul_const _)).add (integrable_const θ)).sub iu
  have k0 (p : S × ℝ) : 0 ≤ klFun ((h p.1 p.2 - c p.1 p.2) / θ) := klFun_nonneg (div_nonneg (u0 _) h0.le)
  have mk : Measurable fun p : S × ℝ => klFun ((h p.1 p.2 - c p.1 p.2) / θ) := measurable_klFun.comp (mu.div_const θ)
  have ik : Integrable (fun p : S × ℝ => θ * klFun ((h p.1 p.2 - c p.1 p.2) / θ)) (π.prod g1) :=
    Integrable.mono' R (mk.const_mul θ).aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (mul_nonneg h0.le (k0 p))]; exact kl_part (u0 p) (u1 p) h0)
  have ik' : Integrable (fun p : S × ℝ => klFun ((h p.1 p.2 - c p.1 p.2) / θ)) (π.prod g1) := by
    have := ik.const_mul θ⁻¹
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only; field_simp
  have C : Chan π (fun m x => (h m x - c m x) / θ) := by
    refine ⟨ch.prob, mu.div_const θ, fun m x => div_nonneg (u0 (m, x)) h0.le, ?_, ik'⟩
    have := integral_div θ (μ := π.prod g1) fun p : S × ℝ => h p.1 p.2 - c p.1 p.2
    rw [one, div_self h0.ne'] at this
    exact this
  refine ⟨C, ?_, ?_⟩
  · rw [← integral_const_mul]
    refine (integral_mono ik R fun p => kl_part (u0 p) (u1 p) h0).trans (le_of_eq ?_)
    have e1 := integral_sub ((il.sub (iu.mul_const (Real.log θ))).add (integrable_const θ)) iu
    have e2 := integral_add (il.sub (iu.mul_const (Real.log θ))) (integrable_const (μ := π.prod g1) θ)
    have e3 := integral_sub il (iu.mul_const (Real.log θ))
    simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3
    rw [e1, e2, e3, integral_mul_const, one]; simp
  · refine ⟨(mark_intble C).mpr ?_, le_of_eq ?_⟩
    · refine (is.const_mul θ⁻¹).congr (Eventually.of_forall fun p => ?_)
      simp only; rw [div_eq_mul_inv]; ring
    · rw [mark_int C, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only; rw [div_eq_mul_inv]; ring
end Full
