import Full.Fh1
import Full.Str1
/-! **The threshold and probit family**: the smoothed density is `1 + α (2 Φ(c b) - 1)`, and `(1 - s) I(s) / s` decreases strictly. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {s p u r α x y : ℝ} {c : ℝ → ℝ}

/-- `Φ(x) / φ(x)`. -/
def mll (x : ℝ) : ℝ := ∫ t in Ici 0, Real.exp (x * t - t ^ 2 / 2)

theorem mll_int (x : ℝ) : Integrable (fun t => Real.exp (x * t - t ^ 2 / 2)) (volume.restrict (Ici 0)) := by
  have h := (gph_int.mp (g1_exp_int x)).const_mul √(2 * Real.pi)
  refine (h.congr (Eventually.of_forall fun t => ?_)).restrict
  have : √(2 * Real.pi) ≠ 0 := by positivity
  simp only [gph_exp]
  rw [show x * t - t ^ 2 / 2 = -(t ^ 2 / 2) + x * t by ring, Real.exp_add]
  field_simp

theorem mll_eq (x : ℝ) : pP x = gph x * mll x := by
  have h1 : pP x = ∫ y, (Iic x).indicator gph y := by
    rw [pP_int, gph_set, integral_indicator measurableSet_Iic]; simp only [mul_one]
  rw [h1, ← integral_sub_left_eq_self _ volume x, mll, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : 0 ≤ t
  · simp only [indicator_of_mem (show t ∈ Ici (0:ℝ) from ht), indicator_of_mem (show x - t ∈ Iic x from sub_le_self _ ht)]
    have := gph_quot (x - t) x
    rw [div_eq_iff (gph_pos x).ne'] at this
    rw [this, mul_comm]; congr 2; ring
  · simp only [indicator_of_notMem (show t ∉ Ici (0:ℝ) from ht), indicator_of_notMem (show x - t ∉ Iic x from fun h => ht (by have : x - t ≤ x := h; linarith))]

/-- **The product `Φ(x) Φ(-x) / φ(x)²` increases with `|x|`.** -/
theorem mll_mono (h : |x| ≤ |y|) : mll x * mll (-x) ≤ mll y * mll (-y) := by
  set ν := (volume : Measure ℝ).restrict (Ici 0) with hν
  have pr (x : ℝ) : Integrable (fun p : ℝ × ℝ => Real.exp (x * p.1 - p.1 ^ 2 / 2) * Real.exp (-x * p.2 - p.2 ^ 2 / 2)) (ν.prod ν) ∧
      ∫ p : ℝ × ℝ, Real.exp (x * p.1 - p.1 ^ 2 / 2) * Real.exp (-x * p.2 - p.2 ^ 2 / 2) ∂(ν.prod ν) = mll x * mll (-x) :=
    ⟨(mll_int x).mul_prod (mll_int (-x)), integral_prod_mul (μ := ν) (ν := ν) (fun t => Real.exp (x * t - t ^ 2 / 2)) (fun t => Real.exp (-x * t - t ^ 2 / 2))⟩
  have e (x : ℝ) : Integrable (fun p : ℝ × ℝ => 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * Real.cosh (x * (p.1 - p.2))) (ν.prod ν) ∧
      ∫ p : ℝ × ℝ, 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * Real.cosh (x * (p.1 - p.2)) ∂(ν.prod ν) = 2 * (mll x * mll (-x)) := by
    have a := pr x
    have b := pr (-x)
    rw [neg_neg] at b
    have g (p : ℝ × ℝ) : Real.exp (x * p.1 - p.1 ^ 2 / 2) * Real.exp (-x * p.2 - p.2 ^ 2 / 2) + Real.exp (-x * p.1 - p.1 ^ 2 / 2) * Real.exp (x * p.2 - p.2 ^ 2 / 2) =
        2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * Real.cosh (x * (p.1 - p.2)) := by
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      have : 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * ((Real.exp (x * (p.1 - p.2)) + Real.exp (-(x * (p.1 - p.2)))) / 2) =
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * Real.exp (x * (p.1 - p.2)) + Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) * Real.exp (-(x * (p.1 - p.2))) := by ring
      rw [this, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    refine ⟨(a.1.add b.1).congr (Eventually.of_forall g), ?_⟩
    rw [← integral_congr_ae (Eventually.of_forall g), integral_add a.1 b.1, a.2, b.2]; ring
  have := integral_mono (e x).1 (e y).1 fun p => by
    refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (by positivity)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [(e x).2, (e y).2] at this
  linarith

/-- The integrand `φ(x)² / (1 - α² (2 Φ(x) - 1)²)`. -/
def ppa (α x : ℝ) : ℝ := gph x ^ 2 / (1 - α ^ 2 * (2 * pP x - 1) ^ 2)

theorem ppa_den (α x : ℝ) : 1 - α ^ 2 * (2 * pP x - 1) ^ 2 = gph x ^ 2 * ((1 - α ^ 2) / gph x ^ 2 + 4 * α ^ 2 * (mll x * mll (-x))) := by
  have g := (gph_pos x).ne'
  have a := mll_eq x
  have b := mll_eq (-x)
  rw [gph_neg, pP_neg] at b
  have h : pP x * (1 - pP x) = gph x ^ 2 * (mll x * mll (-x)) := by rw [b]; nth_rewrite 1 [a]; ring
  have : gph x ^ 2 * ((1 - α ^ 2) / gph x ^ 2 + 4 * α ^ 2 * (mll x * mll (-x))) = 1 - α ^ 2 + 4 * α ^ 2 * (gph x ^ 2 * (mll x * mll (-x))) := by field_simp
  rw [this, ← h]; ring

theorem mll_pos (x : ℝ) : 0 < mll x := by
  have := pP_pos x
  rw [mll_eq] at this
  exact pos_of_mul_pos_right this (gph_pos x).le

theorem ppa_eq (α x : ℝ) : ppa α x = ((1 - α ^ 2) / gph x ^ 2 + 4 * α ^ 2 * (mll x * mll (-x)))⁻¹ := by
  have g := (gph_pos x).ne'
  rw [ppa, ppa_den, div_mul_eq_div_div, div_self (pow_ne_zero 2 g), one_div]

theorem ppa_in (h0 : 0 < α) (h1 : α ≤ 1) (x : ℝ) : 0 < (1 - α ^ 2) / gph x ^ 2 + 4 * α ^ 2 * (mll x * mll (-x)) := by
  have a : 0 ≤ 1 - α ^ 2 := by nlinarith
  have := mll_pos x
  have := mll_pos (-x)
  have := gph_pos x
  positivity

theorem ppa_pos (h0 : 0 < α) (h1 : α ≤ 1) (x : ℝ) : 0 < ppa α x := by rw [ppa_eq]; exact inv_pos.mpr (ppa_in h0 h1 x)

theorem gph_abs (x : ℝ) : gph |x| = gph x := by rw [gph_exp, gph_exp, sq_abs]

/-- **The integrand decreases in `|x|`.** -/
theorem ppa_anti (h0 : 0 < α) (h1 : α ≤ 1) (h : |x| ≤ |y|) : ppa α y ≤ ppa α x := by
  have a : 0 ≤ 1 - α ^ 2 := by nlinarith
  have g := gph_anti (abs_nonneg x) h
  rw [gph_abs, gph_abs] at g
  have gy := gph_pos y
  rw [ppa_eq, ppa_eq]
  refine inv_anti₀ (ppa_in h0 h1 x) (add_le_add ?_ (mul_le_mul_of_nonneg_left (mll_mono h) (by positivity)))
  exact div_le_div_of_nonneg_left a (by positivity) (pow_le_pow_left₀ gy.le g 2)

theorem ppa_meas (α : ℝ) : Measurable (ppa α) := by
  have := pP_cont.measurable
  have := gph_cont.measurable
  unfold ppa; fun_prop

theorem ppa_int (h0 : 0 < α) (h1 : α ≤ 1) (c : ℝ) : Integrable (fun b => ppa α (c * b)) g1 :=
  Integrable.of_bound ((ppa_meas α).comp (measurable_const_mul c)).aestronglyMeasurable (ppa α 0) (Eventually.of_forall fun b => by
    rw [Real.norm_of_nonneg (ppa_pos h0 h1 _).le]; exact ppa_anti h0 h1 (by rw [abs_zero]; exact abs_nonneg _))

/-- **The formula for `I(s)`.** -/
theorem fmz_I (C : Cls f) (h0 : 0 < α) (h1 : α ≤ 1) (s0 : 0 < s) (s1 : s < 1) {c : ℝ} (h : ∀ b, hsd f s b = 1 + α * (2 * pP (c * b) - 1)) :
    Isd f s = 4 * α ^ 2 * c ^ 2 / s * ∫ b, ppa α (c * b) ∂g1 := by
  have P (b : ℝ) : 0 < 1 + α * (2 * pP b - 1) := by have := pP_pos b; nlinarith
  have F (b : ℝ) : fsd f s b = 2 * α * c * gph (c * b) / (1 + α * (2 * pP (c * b) - 1)) := by
    have d := ((((((pP_der (c * b)).comp b ((hasDerivAt_id' b).const_mul c)).const_mul 2).sub_const 1).const_mul α).const_add 1).log (P (c * b)).ne'
    rw [fsd, funext h]
    refine d.deriv.trans ?_
    simp only [Function.comp]; ring
  set q : ℝ → ℝ := fun b => gph (c * b) ^ 2 / (1 + α * (2 * pP (c * b) - 1)) with hq
  have mq : Measurable q := by
    have := pP_cont.measurable
    have := gph_cont.measurable
    fun_prop
  have e1 : ∫ b, hsd f s b * fsd f s b ^ 2 ∂g1 = 4 * α ^ 2 * c ^ 2 * ∫ b, q b ∂g1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    have := (P (c * b)).ne'
    simp only [F, h, hq]; field_simp; ring
  have e2 (b : ℝ) : q b + q (-b) = 2 * ppa α (c * b) := by
    have a := (P (c * b)).ne'
    have a' := (P (-(c * b))).ne'
    simp only [hq, ppa, mul_neg, gph_neg]
    rw [pP_neg] at a' ⊢
    have : 1 - α ^ 2 * (2 * pP (c * b) - 1) ^ 2 = (1 + α * (2 * pP (c * b) - 1)) * (1 + α * (2 * (1 - pP (c * b)) - 1)) := by ring
    rw [this]; field_simp; ring
  have q0 (b : ℝ) : 0 ≤ q b := div_nonneg (sq_nonneg _) (P _).le
  have iq : Integrable q g1 := (ppa_int h0 h1 c).const_mul 2 |>.mono' mq.aestronglyMeasurable (Eventually.of_forall fun b => by
    rw [Real.norm_of_nonneg (q0 b), ← e2]; linarith [q0 (-b)])
  have e3 : ∫ b, q (-b) ∂g1 = ∫ b, q b ∂g1 := (mpint neg_mp mq).2
  have iq' : Integrable (fun b => q (-b)) g1 := (mpint neg_mp mq).1.mp iq
  have e4 : 2 * ∫ b, q b ∂g1 = 2 * ∫ b, ppa α (c * b) ∂g1 := by
    rw [← integral_const_mul 2 fun b => ppa α (c * b), ← integral_congr_ae (Eventually.of_forall e2), integral_add iq iq', e3]; ring
  rw [Isd_dns C s0 s1, e1, mul_left_cancel₀ two_ne_zero e4]; ring

/-- **The curve decreases** for the whole family. -/
theorem fmz_dec (C : Cls f) (h0 : 0 < α) (h1 : α ≤ 1) (hc : ∀ s ∈ Ioo (0:ℝ) 1, 0 < c s) (mc : MonotoneOn c (Ioo 0 1)) (sc : StrictAntiOn (fun s => (1 - s) * c s ^ 2 / s ^ 2) (Ioo 0 1))
    (h : ∀ s ∈ Ioo (0:ℝ) 1, ∀ b, hsd f s b = 1 + α * (2 * pP (c s * b) - 1)) : Gdec f := by
  have e (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : (1 - s) * Isd f s / s = 4 * α ^ 2 * (((1 - s) * c s ^ 2 / s ^ 2) * ∫ b, ppa α (c s * b) ∂g1) := by
    have := hs.1.ne'
    rw [fmz_I C h0 h1 hs.1 hs.2 (h s hs)]; field_simp
  have ps (s : ℝ) : 0 < ∫ b, ppa α (c s * b) ∂g1 := by
    refine (integral_pos_iff_support_of_nonneg (fun b => (ppa_pos h0 h1 _).le) (ppa_int h0 h1 _)).mpr ?_
    have : Function.support (fun b => ppa α (c s * b)) = univ := eq_univ_of_forall fun b => (ppa_pos h0 h1 _).ne'
    rw [this]; simp
  intro s hs t ht hst
  have a := sc hs ht hst
  have a0 := hc s hs
  simp only at a ⊢
  rw [e s hs, e t ht]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have b : ∫ b, ppa α (c t * b) ∂g1 ≤ ∫ b, ppa α (c s * b) ∂g1 := integral_mono (ppa_int h0 h1 _) (ppa_int h0 h1 _) fun b => ppa_anti h0 h1 (by
    rw [abs_mul, abs_mul, abs_of_pos a0, abs_of_pos (hc t ht)]
    exact mul_le_mul_of_nonneg_right (mc hs ht hst.le) (abs_nonneg _))
  have t1 : 0 < 1 - t := by linarith [ht.2]
  exact mul_lt_mul a b (ps t) (by have := hs.2; have : 0 < 1 - s := by linarith
                                  positivity)
end Full
