import Full.Orc5
import Mathlib.Probability.CDF
/-! **Normal integrals**: the mean and the variance of `(x - N)₊`, tail bounds and the ratio of two tails. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {x y a b : ℝ}

/-- The variance of `(x - N)₊`. -/
def vK (x : ℝ) : ℝ := pV x - pK x ^ 2

theorem pP_neg (x : ℝ) : pP (-x) = 1 - pP x := by
  have a : g1.real (Iic (-x)) = g1.real (Ici x) := by
    have := (neg_mp.measureReal_preimage (measurableSet_Ici (a := x)).nullMeasurableSet)
    rw [← this]; congr 1; ext y; simp only [mem_Iic, mem_preimage, mem_Ici]; exact le_neg
  have b : g1.real (Ici x) = g1.real (Ioi x) := by
    have : NullSingletonClass g1 := by unfold g1; exact nullSingletonClass_gaussianReal one_ne_zero
    exact measureReal_congr Ioi_ae_eq_Ici.symm
  have c := prob_compl_eq_one_sub (μ := g1) (measurableSet_Iic (a := x))
  rw [pP, a, b, ← compl_Iic, measureReal_def, c, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]; rfl

theorem pK_sub (x : ℝ) : pK x - pK (-x) = x := by rw [pK_eq, pK_eq, pP_neg, gph_neg]; ring

/-- `V(x) = (1 + x²) Φ(x) + x φ(x) - K(x)²`. -/
theorem vK_eq (x : ℝ) : vK x = (1 + x ^ 2) * pP x + x * gph x - pK x ^ 2 := by
  rw [vK, pV_eq]; nth_rewrite 1 [pK_eq]; ring

theorem vK_der (x : ℝ) : HasDerivAt vK (2 * pK x * pP (-x)) x := by
  have := (pV_der x).sub ((pK_der x).pow 2)
  convert! this using 1
  rw [pP_neg]; norm_num; ring

theorem vK_cont : Continuous vK := continuous_iff_continuousAt.mpr fun x => (vK_der x).continuousAt
theorem vK_mono : StrictMono vK := strictMono_of_deriv_pos fun x => by
  rw [(vK_der x).deriv]; exact mul_pos (mul_pos two_pos (pK_pos x)) (pP_pos _)
theorem pK_mono : StrictMono pK := strictMono_of_deriv_pos fun x => by rw [(pK_der x).deriv]; exact pP_pos x

theorem gph_lim : Tendsto gph atTop (𝓝 0) := by
  have : gph = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by funext x; simp [gph, gaussianPDFReal_def]
  rw [this, ← mul_zero (√(2 * Real.pi))⁻¹]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  exact (tendsto_neg_atTop_atBot.comp this).congr fun x => by simp only [Function.comp]; ring

theorem pP_lim : Tendsto (fun y => pP (-y)) atTop (𝓝 0) := by
  have a := ProbabilityTheory.tendsto_cdf_atBot g1
  have b := a.comp tendsto_neg_atTop_atBot
  exact b.congr fun y => by simp [Function.comp, cdf_eq_real, pP]

/-- Comparison of functions that vanish at infinity. -/
theorem tail_cmp {G G' : ℝ → ℝ} (hd : ∀ y > 0, HasDerivAt G (G' y) y) (hs : ∀ y > 0, G' y ≤ 0) (hl : Tendsto G atTop (𝓝 0)) (hy : 0 < y) : 0 ≤ G y := by
  have an : AntitoneOn G (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (hd y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun y hy => (hd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; exact fun y hy => by rw [(hd y hy).deriv]; exact hs y hy
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop y] with z hz using an hy (hy.trans_le hz) hz

theorem ipw_lim (k : ℕ) (hk : k ≠ 0) : Tendsto (fun y : ℝ => 1 / y ^ k) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) hk)

theorem q_der (hy : 0 < y) (a b c : ℝ) : HasDerivAt (fun y => gph y * (1 / y + a / y ^ 3 + b / y ^ 5 + c / y ^ 7)) (gph y * (-1 / y ^ 2 - 3 * a / y ^ 4 - 5 * b / y ^ 6 - 7 * c / y ^ 8 - (1 + a / y ^ 2 + b / y ^ 4 + c / y ^ 6))) y := by
  have h0 := hy.ne'
  have p (n : ℕ) (c : ℝ) : HasDerivAt (fun y : ℝ => c / y ^ n) (-(c * (n * y ^ (n - 1))) / (y ^ n) ^ 2) y := by
    have := (hasDerivAt_const y c).fun_div (hasDerivAt_pow n y) (pow_ne_zero n h0)
    simpa using this
  have h1 : HasDerivAt (fun y : ℝ => 1 / y) (-1 / y ^ 2) y := by simpa [neg_div] using hasDerivAt_inv h0
  have := (gph_der y).mul (((h1.add (p 3 a)).add (p 5 b)).add (p 7 c))
  convert! this using 1
  simp only [Pi.add_apply]
  push_cast; field_simp; ring

theorem q_lim (a b c : ℝ) : Tendsto (fun y => pP (-y) - gph y * (1 / y + a / y ^ 3 + b / y ^ 5 + c / y ^ 7)) atTop (𝓝 0) := by
  have p (k : ℕ) (hk : k ≠ 0) (c : ℝ) : Tendsto (fun y : ℝ => c / y ^ k) atTop (𝓝 0) := by
    have := (ipw_lim k hk).const_mul c
    rw [mul_zero] at this; exact this.congr fun y => by ring
  have h1 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by simpa using p 1 one_ne_zero 1
  have := pP_lim.sub (gph_lim.mul (((h1.add (p 3 (by norm_num) a)).add (p 5 (by norm_num) b)).add (p 7 (by norm_num) c)))
  simpa using this

theorem nP_der (y : ℝ) : HasDerivAt (fun y => pP (-y)) (-gph y) y := by
  have := (pP_der (-y)).comp y (hasDerivAt_neg y)
  rw [gph_neg, mul_neg_one] at this; exact this

/-- **Tail expansion of the normal distribution**, upper bounds. -/
theorem mil_up (hy : 0 < y) : pP (-y) ≤ gph y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5) ∧ pP (-y) ≤ gph y * (1 / y) := by
  constructor
  · have := tail_cmp (G := fun y => -(pP (-y) - gph y * (1 / y + (-1) / y ^ 3 + 3 / y ^ 5 + 0 / y ^ 7))) (fun y hy => ((nP_der y).sub (q_der hy (-1) 3 0)).neg) (fun y hy => ?_) (by simpa using (q_lim (-1) 3 0).neg) hy
    · have e : 1 / y + (-1) / y ^ 3 + 3 / y ^ 5 + 0 / y ^ 7 = 1 / y - 1 / y ^ 3 + 3 / y ^ 5 := by ring
      rw [e] at this; linarith
    · have : -(-gph y - gph y * (-1 / y ^ 2 - 3 * (-1) / y ^ 4 - 5 * 3 / y ^ 6 - 7 * 0 / y ^ 8 - (1 + (-1) / y ^ 2 + 3 / y ^ 4 + 0 / y ^ 6))) = -(gph y * (15 / y ^ 6)) := by ring
      rw [this]; exact neg_nonpos.mpr (mul_nonneg (gph_pos y).le (by positivity))
  · have := tail_cmp (G := fun y => -(pP (-y) - gph y * (1 / y + 0 / y ^ 3 + 0 / y ^ 5 + 0 / y ^ 7))) (fun y hy => ((nP_der y).sub (q_der hy 0 0 0)).neg) (fun y hy => ?_) (by simpa using (q_lim 0 0 0).neg) hy
    · have e : 1 / y + 0 / y ^ 3 + 0 / y ^ 5 + 0 / y ^ 7 = 1 / y := by ring
      rw [e] at this; linarith
    · have : -(-gph y - gph y * (-1 / y ^ 2 - 3 * 0 / y ^ 4 - 5 * 0 / y ^ 6 - 7 * 0 / y ^ 8 - (1 + 0 / y ^ 2 + 0 / y ^ 4 + 0 / y ^ 6))) = -(gph y * (1 / y ^ 2)) := by ring
      rw [this]; exact neg_nonpos.mpr (mul_nonneg (gph_pos y).le (by positivity))

/-- **Tail expansion of the normal distribution**, lower bounds. -/
theorem mil_lo (hy : 0 < y) : gph y * (1 / y - 1 / y ^ 3) ≤ pP (-y) ∧ gph y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7) ≤ pP (-y) := by
  constructor
  · have := tail_cmp (G := fun y => pP (-y) - gph y * (1 / y + (-1) / y ^ 3 + 0 / y ^ 5 + 0 / y ^ 7)) (fun y hy => (nP_der y).sub (q_der hy (-1) 0 0)) (fun y hy => ?_) (q_lim (-1) 0 0) hy
    · have e : 1 / y + (-1) / y ^ 3 + 0 / y ^ 5 + 0 / y ^ 7 = 1 / y - 1 / y ^ 3 := by ring
      rw [e] at this; linarith
    · have : -gph y - gph y * (-1 / y ^ 2 - 3 * (-1) / y ^ 4 - 5 * 0 / y ^ 6 - 7 * 0 / y ^ 8 - (1 + (-1) / y ^ 2 + 0 / y ^ 4 + 0 / y ^ 6)) = -(gph y * (3 / y ^ 4)) := by ring
      rw [this]; exact neg_nonpos.mpr (mul_nonneg (gph_pos y).le (by positivity))
  · have := tail_cmp (G := fun y => pP (-y) - gph y * (1 / y + (-1) / y ^ 3 + 3 / y ^ 5 + (-15) / y ^ 7)) (fun y hy => (nP_der y).sub (q_der hy (-1) 3 (-15))) (fun y hy => ?_) (q_lim (-1) 3 (-15)) hy
    · have e : 1 / y + (-1) / y ^ 3 + 3 / y ^ 5 + (-15) / y ^ 7 = 1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7 := by ring
      rw [e] at this; linarith
    · have : -gph y - gph y * (-1 / y ^ 2 - 3 * (-1) / y ^ 4 - 5 * 3 / y ^ 6 - 7 * (-15) / y ^ 8 - (1 + (-1) / y ^ 2 + 3 / y ^ 4 + (-15) / y ^ 6)) = -(gph y * (105 / y ^ 8)) := by ring
      rw [this]; exact neg_nonpos.mpr (mul_nonneg (gph_pos y).le (by positivity))

/-- `K(-y)` is `φ(y)/y²` up to a relative error `3/y²`. -/
theorem K_tail (hy : 0 < y) : gph y * (1 / y ^ 2 - 3 / y ^ 4) ≤ pK (-y) ∧ pK (-y) ≤ gph y * (1 / y ^ 2) := by
  have e : pK (-y) = gph y - y * pP (-y) := by rw [pK_eq, gph_neg]; ring
  have a := mul_le_mul_of_nonneg_left (mil_up hy).1 hy.le
  have b := mul_le_mul_of_nonneg_left (mil_lo hy).1 hy.le
  have e1 : y * (gph y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5)) = gph y - gph y * (1 / y ^ 2 - 3 / y ^ 4) := by field_simp; ring
  have e2 : y * (gph y * (1 / y - 1 / y ^ 3)) = gph y - gph y * (1 / y ^ 2) := by field_simp
  rw [e]; constructor <;> linarith

/-- `V(-y)` is `2φ(y)/y³` up to explicit errors. -/
theorem V_tail (hy : 0 < y) : gph y * (2 / y ^ 3 - 12 / y ^ 5 - 15 / y ^ 7) - (gph y * (1 / y ^ 2)) ^ 2 ≤ vK (-y) ∧ vK (-y) ≤ gph y * (2 / y ^ 3 + 3 / y ^ 5) := by
  have e : pV (-y) = (1 + y ^ 2) * pP (-y) - y * gph y := by rw [pV_eq, pK_eq, gph_neg]; ring
  have a := mul_le_mul_of_nonneg_left (mil_up hy).1 (show 0 ≤ 1 + y ^ 2 by positivity)
  have b := mul_le_mul_of_nonneg_left (mil_lo hy).2 (show 0 ≤ 1 + y ^ 2 by positivity)
  have e1 : (1 + y ^ 2) * (gph y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5)) = y * gph y + gph y * (2 / y ^ 3 + 3 / y ^ 5) := by field_simp; ring
  have e2 : (1 + y ^ 2) * (gph y * (1 / y - 1 / y ^ 3 + 3 / y ^ 5 - 15 / y ^ 7)) = y * gph y + gph y * (2 / y ^ 3 - 12 / y ^ 5 - 15 / y ^ 7) := by field_simp; ring
  have c := pow_le_pow_left₀ (pK_nn (-y)) (K_tail hy).2 2
  have d := sq_nonneg (pK (-y))
  rw [vK, e]; constructor <;> linarith

/-- **Ratio of two normal tails.** -/
theorem tail_ratio (ha : 0 < a) (hab : a ≤ b) : (b ^ 2 - a ^ 2) / 2 ≤ Real.log (pP (-a) / pP (-b)) ∧ Real.log (pP (-a) / pP (-b)) ≤ (b ^ 2 - a ^ 2) / 2 + Real.log (b / a) := by
  have hb := ha.trans_le hab
  have L (y : ℝ) : HasDerivAt (fun y => Real.log (pP (-y))) (-gph y / pP (-y)) y := (nP_der y).log (pP_pos _).ne'
  have S (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by simpa using (hasDerivAt_pow 2 y).div_const 2
  rw [Real.log_div (pP_pos _).ne' (pP_pos _).ne', Real.log_div hb.ne' ha.ne']
  constructor
  · have an : AntitoneOn (fun y => Real.log (pP (-y)) + y ^ 2 / 2) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y _ => ((L y).fun_add (S y)).continuousAt.continuousWithinAt) (fun y _ => ((L y).fun_add (S y)).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Ioi]; intro y hy
      rw [((L y).fun_add (S y)).deriv]
      have := (mil_up hy).2
      rw [mul_one_div, le_div_iff₀ hy] at this
      rw [neg_div, neg_add_nonpos_iff, le_div_iff₀ (pP_pos _)]; linarith
    have := an (mem_Ioi.mpr ha) (mem_Ioi.mpr hb) hab
    simp only at this; linarith
  · have mo : MonotoneOn (fun y => Real.log (pP (-y)) + y ^ 2 / 2 + Real.log y) (Ioi 0) := by
      have D (y : ℝ) (hy : 0 < y) := ((L y).fun_add (S y)).fun_add (Real.hasDerivAt_log hy.ne')
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun y hy => (D y hy).continuousAt.continuousWithinAt) ?_ ?_
      · rw [interior_Ioi]; exact fun y hy => (D y hy).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi]; intro y (hy : 0 < y)
        rw [(D y hy).deriv]
        -- `φ ≤ (y + 1/y) Φ(-y)`
        have m : gph y * (y / (1 + y ^ 2)) ≤ pP (-y) := by
          have e : pV (-y) = (1 + y ^ 2) * pP (-y) - y * gph y := by rw [pV_eq, pK_eq, gph_neg]; ring
          have : 0 ≤ pV (-y) := integral_nonneg fun _ => sq_nonneg _
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
        have : gph y / pP (-y) ≤ y + y⁻¹ := by
          rw [div_le_iff₀ (pP_pos _)]
          have := mul_le_mul_of_nonneg_left m (show 0 ≤ y + y⁻¹ by positivity)
          have e : (y + y⁻¹) * (gph y * (y / (1 + y ^ 2))) = gph y := by field_simp; ring
          linarith
        rw [neg_div]; linarith
    have := mo (mem_Ioi.mpr ha) (mem_Ioi.mpr hb) hab
    simp only at this; linarith
end Full
