import Full.Fa11
/-! **Gaussian mixtures.** The score of a mixture with common variance `q`, and growth bounds that depend only on `q` and the density at zero. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M : Measure ℝ} [IsProbabilityMeasure M] {q x : ℝ}

/-- Gaussian factor. -/
def gex (q u : ℝ) : ℝ := Real.exp (-(u ^ 2) / (2 * q))
/-- The mixture without normalization, and its two derivatives. -/
def zm0 (M : Measure ℝ) (q x : ℝ) : ℝ := ∫ a, gex q (x - a) ∂M
def zm1 (M : Measure ℝ) (q x : ℝ) : ℝ := ∫ a, -((x - a) / q) * gex q (x - a) ∂M
def zm2 (M : Measure ℝ) (q x : ℝ) : ℝ := ∫ a, (((x - a) / q) ^ 2 - 1 / q) * gex q (x - a) ∂M
/-- **The score** relative to a standard normal, and its derivative. -/
def msc (M : Measure ℝ) (q x : ℝ) : ℝ := x + zm1 M q x / zm0 M q x
def msd (M : Measure ℝ) (q x : ℝ) : ℝ := 1 + (zm2 M q x / zm0 M q x - (zm1 M q x / zm0 M q x) ^ 2)

theorem gex_pos (q u : ℝ) : 0 < gex q u := Real.exp_pos _
theorem gex_le (hq : 0 < q) (u : ℝ) : gex q u ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
theorem gex_meas (q : ℝ) : Measurable (gex q) := by unfold gex; fun_prop
theorem gex_cont (q : ℝ) : Continuous (gex q) := by unfold gex; fun_prop
theorem gex_der (q : ℝ) (u : ℝ) : HasDerivAt (gex q) (-(u / q) * gex q u) u := by
  have h : HasDerivAt (fun u : ℝ => -(u ^ 2) / (2 * q)) (-(u / q)) u := by
    have := ((hasDerivAt_pow 2 u).neg.div_const (2 * q))
    refine this.congr_deriv ?_
    field_simp; push_cast; ring
  exact h.exp.congr_deriv (by unfold gex; ring)

/-- `u² / (2q)` times the Gaussian factor is at most one. -/
theorem gex_sq (q : ℝ) (u : ℝ) : u ^ 2 / (2 * q) * gex q u ≤ 1 := by
  have h := Real.add_one_le_exp (u ^ 2 / (2 * q))
  have e : gex q u = (Real.exp (u ^ 2 / (2 * q)))⁻¹ := by rw [gex, neg_div, Real.exp_neg]
  rw [e, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith

theorem gex_b1 (hq : 0 < q) (u : ℝ) : |-(u / q) * gex q u| ≤ 1 + 2 / q := by
  have g0 := gex_pos q u
  have h1 := gex_le hq u
  have h2 := gex_sq q u
  rw [abs_mul, abs_neg, abs_of_pos g0]
  have h3 : |u / q| ≤ 1 + (u / q) ^ 2 := by nlinarith [sq_abs (u / q), sq_nonneg (|u / q| - 1), abs_nonneg (u / q)]
  have h4 : (u / q) ^ 2 * gex q u ≤ 2 / q := by
    have : (u / q) ^ 2 * gex q u = 2 / q * (u ^ 2 / (2 * q) * gex q u) := by field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) h2
  nlinarith [mul_le_mul_of_nonneg_right h3 g0.le]

theorem gex_b2 (hq : 0 < q) (u : ℝ) : |((u / q) ^ 2 - 1 / q) * gex q u| ≤ 3 / q := by
  have g0 := gex_pos q u
  have h1 := gex_le hq u
  have h2 := gex_sq q u
  have h4 : (u / q) ^ 2 * gex q u ≤ 2 / q := by
    have : (u / q) ^ 2 * gex q u = 2 / q * (u ^ 2 / (2 * q) * gex q u) := by field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) h2
  have h5 : 1 / q * gex q u ≤ 1 / q := mul_le_of_le_one_right (by positivity) h1
  have h6 : 0 ≤ 1 / q * gex q u := by positivity
  have h7 : 0 ≤ (u / q) ^ 2 * gex q u := by positivity
  have h8 : 3 / q = 2 / q + 1 / q := by ring
  rw [sub_mul, abs_le]; constructor <;> linarith

theorem gex_dd (q : ℝ) (u : ℝ) : HasDerivAt (fun u => -(u / q) * gex q u) (((u / q) ^ 2 - 1 / q) * gex q u) u := by
  have h := (((hasDerivAt_id u).div_const q).neg).mul (gex_der q u)
  refine h.congr_deriv ?_
  simp only [id, Pi.neg_apply]; ring

theorem gex_i0 (hq : 0 < q) (x : ℝ) : Integrable (fun a => gex q (x - a)) M :=
  Integrable.of_bound ((gex_meas q).comp (by fun_prop)).aestronglyMeasurable 1 (Eventually.of_forall fun a => by rw [Real.norm_of_nonneg (gex_pos _ _).le]; exact gex_le hq _)
theorem gex_i1 (hq : 0 < q) (x : ℝ) : Integrable (fun a => -((x - a) / q) * gex q (x - a)) M :=
  Integrable.of_bound (by have := gex_cont q; fun_prop) (1 + 2 / q) (Eventually.of_forall fun a => gex_b1 hq _)
theorem gex_i2 (hq : 0 < q) (x : ℝ) : Integrable (fun a => (((x - a) / q) ^ 2 - 1 / q) * gex q (x - a)) M :=
  Integrable.of_bound (by have := gex_cont q; fun_prop) (3 / q) (Eventually.of_forall fun a => gex_b2 hq _)

theorem zm0_der (hq : 0 < q) (x : ℝ) : HasDerivAt (zm0 M q) (zm1 M q x) x := by
  have mg := gex_cont q
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M) (F := fun x a => gex q (x - a)) (F' := fun x a => -((x - a) / q) * gex q (x - a)) (bound := fun _ => 1 + 2 / q) univ_mem
    (Eventually.of_forall fun x => by fun_prop) (gex_i0 hq x) (by fun_prop) (Eventually.of_forall fun a x _ => gex_b1 hq _) (integrable_const _) (Eventually.of_forall fun a x _ => ?_)).2
  exact ((gex_der q (x - a)).comp x ((hasDerivAt_id x).sub_const a)).congr_deriv (mul_one _)

theorem zm1_der (hq : 0 < q) (x : ℝ) : HasDerivAt (zm1 M q) (zm2 M q x) x := by
  have mg := gex_cont q
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M) (F := fun x a => -((x - a) / q) * gex q (x - a)) (F' := fun x a => (((x - a) / q) ^ 2 - 1 / q) * gex q (x - a)) (bound := fun _ => 3 / q) univ_mem
    (Eventually.of_forall fun x => by fun_prop) (gex_i1 hq x) (by fun_prop) (Eventually.of_forall fun a x _ => gex_b2 hq _) (integrable_const _) (Eventually.of_forall fun a x _ => ?_)).2
  exact ((gex_dd q (x - a)).comp x ((hasDerivAt_id x).sub_const a)).congr_deriv (mul_one _)

theorem zm0_pos (hq : 0 < q) (x : ℝ) : 0 < zm0 M q x := by
  refine (integral_pos_iff_support_of_nonneg (fun a => (gex_pos _ _).le) (gex_i0 hq x)).mpr ?_
  have : Function.support (fun a => gex q (x - a)) = univ := by ext a; simp [(gex_pos q (x - a)).ne']
  rw [this]; simp

theorem zm0_le (hq : 0 < q) (x : ℝ) : zm0 M q x ≤ 1 := by
  have := integral_mono (gex_i0 (M := M) hq x) (integrable_const 1) fun a => gex_le hq (x - a)
  simpa [zm0] using this

theorem msc_der (hq : 0 < q) (x : ℝ) : HasDerivAt (msc M q) (msd M q x) x := by
  have z := zm0_pos (M := M) hq x
  refine ((hasDerivAt_id x).add ((zm1_der hq x).div (zm0_der hq x) z.ne')).congr_deriv ?_
  unfold msd; field_simp

/-- **Posterior second moment** in terms of the density. -/
theorem post_two (hq : 0 < q) (x : ℝ) : Integrable (fun a => (x - a) ^ 2 / (2 * q) * gex q (x - a)) M ∧ ∫ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ∂M ≤ zm0 M q x * -Real.log (zm0 M q x) := by
  have z := zm0_pos (M := M) hq x
  have mg := gex_cont q
  have i1 : Integrable (fun a => (x - a) ^ 2 / (2 * q) * gex q (x - a)) M := Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun a => by
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gex_pos _ _).le)]; exact gex_sq q _)
  refine ⟨i1, ?_⟩
  have i0 := gex_i0 (M := M) hq x
  have h : ∀ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ≤ -Real.log (zm0 M q x) * gex q (x - a) + (zm0 M q x - gex q (x - a)) := fun a => by
    have g0 := gex_pos q (x - a)
    have e : (x - a) ^ 2 / (2 * q) = -Real.log (gex q (x - a)) := by rw [gex, Real.log_exp]; ring
    have l := Real.log_le_sub_one_of_pos (div_pos z g0)
    rw [Real.log_div z.ne' g0.ne'] at l
    have l2 := mul_le_mul_of_nonneg_right l g0.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ g0.ne'] at l2
    rw [e]; linarith
  have i3 : Integrable (fun a => zm0 M q x - gex q (x - a)) M := (integrable_const _).sub i0
  refine (integral_mono i1 ((i0.const_mul (-Real.log (zm0 M q x))).add i3) h).trans_eq ?_
  have e1 : ∫ a, gex q (x - a) ∂M = zm0 M q x := rfl
  refine (integral_add (i0.const_mul _) i3).trans ?_
  rw [integral_const_mul, integral_sub (integrable_const _) i0, e1]
  simp; ring

/-- The density at `x` is bounded below by the density at zero. -/
theorem zm0_low (hq : 0 < q) (x : ℝ) : -Real.log (zm0 M q x) ≤ x ^ 2 / q + 2 * -Real.log (zm0 M q 0) := by
  have z := zm0_pos (M := M) hq x
  have w := zm0_pos (M := M) hq 0
  have i0 := gex_i0 (M := M) hq 0
  have i2 : Integrable (fun a => gex q (0 - a) ^ 2) M := Integrable.of_bound (by have := gex_cont q; fun_prop) 1 (Eventually.of_forall fun a => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (gex_pos _ _).le (gex_le hq _))
  have a1 : zm0 M q 0 ^ 2 ≤ ∫ a, gex q (0 - a) ^ 2 ∂M := by
    have h := integral_mono ((i0.const_mul (2 * zm0 M q 0)).sub (integrable_const (zm0 M q 0 ^ 2))) i2 fun a => by
      change 2 * zm0 M q 0 * gex q (0 - a) - zm0 M q 0 ^ 2 ≤ gex q (0 - a) ^ 2
      nlinarith [sq_nonneg (zm0 M q 0 - gex q (0 - a))]
    simp only [Pi.sub_apply] at h
    rw [integral_sub (i0.const_mul _) (integrable_const _), integral_const_mul] at h
    have e1 : ∫ a, gex q (0 - a) ∂M = zm0 M q 0 := rfl
    have e2 : ∫ _a : ℝ, zm0 M q 0 ^ 2 ∂M = zm0 M q 0 ^ 2 := by simp
    rw [e1, e2] at h
    nlinarith
  have a2 : Real.exp (-(x ^ 2 / q)) * zm0 M q 0 ^ 2 ≤ zm0 M q x := by
    refine (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (i2.const_mul _) (gex_i0 hq x) fun a => ?_
    simp only [gex]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : -((x - a) ^ 2) / (2 * q) - (-(x ^ 2 / q) + ((2:ℕ):ℝ) * (-((0 - a) ^ 2) / (2 * q))) = (x + a) ^ 2 / (2 * q) := by push_cast; field_simp; ring
    have h0 : 0 ≤ (x + a) ^ 2 / (2 * q) := by positivity
    linarith
  have a3 := Real.log_le_log (by positivity) a2
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at a3
  push_cast at a3; linarith

/-- Growth of the score. -/
theorem msc_grow (hq : 0 < q) (x : ℝ) : (msc M q x - x) ^ 2 ≤ 2 / q * (x ^ 2 / q + 2 * -Real.log (zm0 M q 0)) := by
  have z := zm0_pos (M := M) hq x
  obtain ⟨i1, h1⟩ := post_two (M := M) hq x
  have cs : zm1 M q x ^ 2 ≤ zm0 M q x * ∫ a, ((x - a) / q) ^ 2 * gex q (x - a) ∂M := by
    have i2 : Integrable (fun a => ((x - a) / q) ^ 2 * gex q (x - a)) M := (i1.const_mul (2 / q)).congr (Eventually.of_forall fun a => by field_simp)
    have i3 := gex_i1 (M := M) hq x
    have i0 := gex_i0 (M := M) hq x
    set m := zm1 M q x / zm0 M q x
    have h : 0 ≤ ∫ a, (((x - a) / q) ^ 2 * gex q (x - a) - 2 * m * (-((x - a) / q) * gex q (x - a)) + m ^ 2 * gex q (x - a)) ∂M := integral_nonneg fun a => by
      have : ((x - a) / q) ^ 2 * gex q (x - a) - 2 * m * (-((x - a) / q) * gex q (x - a)) + m ^ 2 * gex q (x - a) = ((x - a) / q + m) ^ 2 * gex q (x - a) := by ring
      change 0 ≤ _
      rw [this]; exact mul_nonneg (sq_nonneg _) (gex_pos _ _).le
    rw [integral_add (f := fun a => ((x - a) / q) ^ 2 * gex q (x - a) - 2 * m * (-((x - a) / q) * gex q (x - a))) (i2.sub (i3.const_mul _)) (i0.const_mul _), integral_sub i2 (i3.const_mul _), integral_const_mul, integral_const_mul] at h
    have e0 : ∫ a, gex q (x - a) ∂M = zm0 M q x := rfl
    have e1 : ∫ a, -((x - a) / q) * gex q (x - a) ∂M = zm1 M q x := rfl
    rw [e0, e1] at h
    have e2 : zm1 M q x = m * zm0 M q x := (div_mul_cancel₀ _ z.ne').symm
    rw [e2] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h z.le]
  have e3 : ∫ a, ((x - a) / q) ^ 2 * gex q (x - a) ∂M = 2 / q * ∫ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ∂M := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun a => by field_simp)
  have e4 : msc M q x - x = zm1 M q x / zm0 M q x := by unfold msc; ring
  rw [e4, div_pow, div_le_iff₀ (by positivity)]
  refine cs.trans ?_
  rw [e3]
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (zm0_low hq x) z.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ zm0 M q x * (2 / q) by positivity)
  nlinarith

/-- Growth of the derivative. -/
theorem msd_grow (hq : 0 < q) (x : ℝ) : |msd M q x| ≤ 1 + 1 / q + 4 / q * (x ^ 2 / q + 2 * -Real.log (zm0 M q 0)) := by
  have z := zm0_pos (M := M) hq x
  obtain ⟨i1, h1⟩ := post_two (M := M) hq x
  have g := msc_grow (M := M) hq x
  have e4 : msc M q x - x = zm1 M q x / zm0 M q x := by unfold msc; ring
  rw [e4] at g
  have i0 := gex_i0 (M := M) hq x
  have e5 : zm2 M q x = 2 / q * (∫ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ∂M) - 1 / q * zm0 M q x := by
    have e0 : ∫ a, gex q (x - a) ∂M = zm0 M q x := rfl
    rw [← e0, ← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (i0.const_mul _), zm2]
    exact integral_congr_ae (Eventually.of_forall fun a => by field_simp)
  have h0 : 0 ≤ ∫ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ∂M := integral_nonneg fun a => mul_nonneg (by positivity) (gex_pos _ _).le
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (zm0_low hq x) z.le)
  set I := ∫ a, (x - a) ^ 2 / (2 * q) * gex q (x - a) ∂M
  set L := x ^ 2 / q + 2 * -Real.log (zm0 M q 0)
  have e6 : zm2 M q x / zm0 M q x = 2 / q * (I / zm0 M q x) - 1 / q := by rw [e5]; field_simp
  have h3 : I / zm0 M q x ≤ L := by rw [div_le_iff₀ z]; linarith
  have h4 : 0 ≤ I / zm0 M q x := div_nonneg h0 z.le
  have h5 : 2 / q * (I / zm0 M q x) ≤ 2 / q * L := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : 0 ≤ 2 / q * (I / zm0 M q x) := by positivity
  have h7 := sq_nonneg (zm1 M q x / zm0 M q x)
  have h8 : 4 / q * L = 2 / q * L + 2 / q * L := by ring
  have h9 : 0 < 1 / q := by positivity
  unfold msd
  rw [e6, abs_le, h8]; constructor <;> linarith
end Full
