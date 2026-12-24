import Full.Fe6
/-! **The scalar condition** of the fast rule in the terms of the paper, and its relation to the mixture score. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {s p u : ℝ}

/-- `h_s(b) = E f(√s b + √(1 - s) N)`, the density ratio of `B_s = √s G + √(1 - s) N`. -/
def hsd (f : ℝ → ℝ) (s b : ℝ) : ℝ := ∫ z, f (√s * b + √(1 - s) * z) ∂g1
/-- `f_s = ∂_b log h_s`. -/
def fsd (f : ℝ → ℝ) (s b : ℝ) : ℝ := deriv (fun b => Real.log (hsd f s b)) b
/-- `I(s) = E f_s(B_s)² / s` for `s > 0`, and `I(0) = (E G)²`. -/
def Isd (f : ℝ → ℝ) (s : ℝ) : ℝ := if s = 0 then (∫ x, x * f x ∂g1) ^ 2 else (∫ q, fsd f s (√s * q.1 + √(1 - s) * q.2) ^ 2 ∂((mlw f).prod g1)) / s
/-- `T(s) = I(s) / (I(s) + u²)`. -/
def Tsd (f : ℝ → ℝ) (u s : ℝ) : ℝ := Isd f s / (Isd f s + u ^ 2)
/-- **Condition (24)**: `T(s) > s` for `0 ≤ s < p`. -/
def Easy (f : ℝ → ℝ) (u p : ℝ) : Prop := ∀ s, 0 ≤ s → s < p → s < Tsd f u s

/-- Exchange of the observation and the variable in the Gaussian kernel. -/
theorem gm_chg (C : Cls f) (s0 : 0 ≤ s) (s1 : s < 1) {F : ℝ → ℝ} (mF : Measurable F) (b : ℝ) :
    ∫ z, F (√s * b + √(1 - s) * z) * f (√s * b + √(1 - s) * z) ∂g1 = kq (1 - s) / kq 1 * Real.exp (b ^ 2 / 2) * ∫ y, F y * gex (1 - s) (b - √s * y) ∂(mlw f) := by
  have mf := C.dns.meas
  have q0 : 0 < 1 - s := by linarith
  have mg := gex_cont (1 - s)
  have mg1 := gex_cont 1
  have k1 := kq_pos (q := 1) one_pos
  have l1 := g1_loc (q := 1 - s) q0 (√s * b)
  have l2 := g1_loc (q := 1) one_pos 0
  simp only [Real.sqrt_one, one_mul, zero_add, Measure.map_id', sub_zero] at l2
  rw [← integral_map (μ := g1) (φ := fun z => √s * b + √(1 - s) * z) (f := fun x => F x * f x) (by fun_prop) (by fun_prop), l1, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    C.mlw_int, l2, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_pos (kq_pos q0) (gex_pos _ _)).le, ENNReal.toReal_ofReal (mul_pos k1 (gex_pos _ _)).le]
  have e : gex (1 - s) (x - √s * b) = Real.exp (b ^ 2 / 2) * (gex 1 x * gex (1 - s) (b - √s * x)) := by
    unfold gex
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have := Real.sq_sqrt s0
    field_simp
    nlinarith
  rw [e]; field_simp

theorem zm_chg (f : ℝ → ℝ) (s b : ℝ) : zm0 ((mlw f).map fun x => √s * x) (1 - s) b = ∫ y, gex (1 - s) (b - √s * y) ∂(mlw f) := by
  have := gex_cont (1 - s)
  exact integral_map (by fun_prop) (by fun_prop)

/-- The density ratio in terms of the Gaussian mixture. -/
theorem hsd_eq (C : Cls f) (s0 : 0 ≤ s) (s1 : s < 1) (b : ℝ) : hsd f s b = kq (1 - s) / kq 1 * Real.exp (b ^ 2 / 2) * zm0 ((mlw f).map fun x => √s * x) (1 - s) b := by
  have h := gm_chg C s0 s1 (F := fun _ => 1) measurable_const b
  simp only [one_mul] at h
  rw [zm_chg, ← h]; rfl

/-- **The score of the paper is the score of the mixture.** -/
theorem fsd_eq (C : Cls f) (s0 : 0 ≤ s) (s1 : s < 1) (b : ℝ) : fsd f s b = phs (mlw f) √s b := by
  have := C.mlw_prob
  have := Measure.isProbabilityMeasure_map (μ := mlw f) (f := fun x => √s * x) (by fun_prop)
  have q0 : 0 < 1 - s := by linarith
  have K : 0 < kq (1 - s) / kq 1 := div_pos (kq_pos q0) (kq_pos one_pos)
  have e : (fun b => Real.log (hsd f s b)) = fun b => Real.log (kq (1 - s) / kq 1) + b ^ 2 / 2 + Real.log (zm0 ((mlw f).map fun x => √s * x) (1 - s) b) := by
    funext b
    have z := zm0_pos (M := (mlw f).map fun x => √s * x) q0 b
    rw [hsd_eq C s0 s1, Real.log_mul (mul_pos K (Real.exp_pos _)).ne' z.ne', Real.log_mul K.ne' (Real.exp_pos _).ne', Real.log_exp]
  have z := zm0_pos (M := (mlw f).map fun x => √s * x) q0 b
  have d := (((hasDerivAt_pow 2 b).div_const 2).const_add (Real.log (kq (1 - s) / kq 1))).add ((zm0_der (M := (mlw f).map fun x => √s * x) q0 b).log z.ne')
  rw [fsd, e, phs, Real.sq_sqrt s0, msc]
  refine d.deriv.trans ?_
  norm_num

/-- `E f_s(B_s)²` in the notation of the iteration. -/
theorem Isd_eq (C : Cls f) (s0 : 0 < s) (s1 : s < 1) : Isd f s = Ihc (mlw f) √s / s := by
  rw [Isd, if_neg s0.ne', Ihc, Real.sq_sqrt s0.le]
  simp only [fsd_eq C s0.le s1, Bsc]

theorem Cls.mlw_L2 (C : Cls f) : MemLp (fun x : ℝ => x) 2 (mlw f) := (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr (mlw_two C)

/-- **Condition (24) in the form used for the iteration.** -/
theorem Easy.esy (C : Cls f) (hu : 0 < u) (p1 : p ≤ 1) (E : Easy f u p) : Esy (mlw f) (u ^ 2) √p where
  L2 := C.mlw_L2
  m0 := by rw [C.mlw_int]; simpa only [mul_comm] using C.mean_pos
  r0 := by positivity
  P1 := Real.sqrt_le_one.mpr p1
  es c c0 c1 := by
    have cp : c ^ 2 < p := by
      have hp : 0 < p := Real.sqrt_pos.mp (c0.trans c1)
      have := pow_lt_pow_left₀ c1 c0.le two_ne_zero
      rwa [Real.sq_sqrt hp.le] at this
    have h := E (c ^ 2) (sq_nonneg _) cp
    rwa [Tsd, Isd_eq C (by positivity) (cp.trans_le p1), Real.sqrt_sq c0.le] at h
end Full
