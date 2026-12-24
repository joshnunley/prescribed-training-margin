import Full.Lab4
/-! **The cost of a training margin**, and the statement of Theorem 2. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

theorem g1_Ioo {a b : ℝ} (h : a < b) : g1 (Ioo a b) ≠ 0 := fun h0 => by
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

theorem ellE_lt {x y : EReal} (h : x < y) : ellE x < ellE y := by
  induction x using EReal.rec with
  | top => exact absurd h (by simp)
  | bot =>
    induction y using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => simp only [ellE]; norm_num
    | coe y => rw [ellE_coe]; simpa [ellE] using ell_gt y
  | coe x =>
    induction y using EReal.rec with
    | bot => exact absurd h (by simp)
    | top => rw [ellE_coe, ellE_top]; exact ell_lt x
    | coe y => rw [ellE_coe, ellE_coe]; exact ell_mono (EReal.coe_lt_coe_iff.mp h)

namespace Cls
variable (C : Cls f)
include C

/-- `P(G < 0) = 0` means that the density vanishes on the negative half-line. -/
theorem neg_iff : mlw f (Iio 0) = 0 ↔ ∀ x < 0, f x = 0 := by
  rw [mlw, withDensity_apply _ measurableSet_Iio, lintegral_eq_zero_iff C.meas.ennreal_ofReal]
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · by_contra h0
    have h1 : 0 < f x := lt_of_le_of_ne (C.nn x) (Ne.symm h0)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at h
    refine g1_Ioo hx (measure_mono_null (fun y hy => ?_) (ae_iff.mp h))
    change ¬ (y ∈ Iio 0 → ENNReal.ofReal (f y) = 0)
    intro hh
    exact absurd (ENNReal.ofReal_eq_zero.mp (hh hy.2)) (not_le.mpr (h1.trans_le (C.mono hy.1.le)))
  · refine (ae_restrict_iff' measurableSet_Iio).mpr (Eventually.of_forall fun x hx => ?_)
    simp [h x hx]

/-- Negative margins of the reference variables. -/
theorem low_zero (hp : 0 < p) (h1 : p < 1) (hn : mlw f (Iio 0) ≠ 0) : ¬ ∀ᵐ q ∂(zfl dU (U1 f) p), 0 ≤ q.1 := by
  have s0 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  refine C.no_low hp h1 fun h0 => ?_
  rw [Ne, C.neg_iff] at hn
  push Not at hn
  obtain ⟨x, hx, h2⟩ := hn
  have h2 := lt_of_le_of_ne (C.nn x) h2.symm
  refine g1_Ioo (show x / √(1 - p) < 0 from div_neg_of_neg_of_pos hx s0) (measure_mono_null (fun z hz => ?_) h0)
  have a := (div_lt_iff₀ s0).mp hz.1
  exact ⟨by rw [zero_mul]; exact mul_neg_of_pos_of_neg s0 hz.2, h2.trans_le (C.mono (by linarith))⟩

theorem nn_zero (hp : 0 < p) (h1 : p < 1) (hn : mlw f (Iio 0) = 0) : ∀ᵐ q ∂(zfl dU (U1 f) p), 0 ≤ q.1 := by
  have hn := C.neg_iff.mp hn
  refine (C.ae_z hp.le h1 (measurableSet_le measurable_const measurable_fst)).mpr (Eventually.of_forall fun b => ?_)
  refine div_nonneg (div_nonneg (integral_nonneg fun z => ?_) (integral_nonneg fun z => C.nn _)) (Real.sqrt_nonneg _)
  change 0 ≤ (√p * b + √(1 - p) * z) * f (√p * b + √(1 - p) * z)
  rcases lt_or_ge (√p * b + √(1 - p) * z) 0 with h | h
  · rw [hn _ h, mul_zero]
  · exact mul_nonneg h (C.nn _)

theorem opt_lt (H : Mx dU (U1 f) r p) {c c' : ℝ} (h0 : 0 ≤ c) (h : c < c') (h1 : c' ≤ 1) : risk f (√p * c') < risk f (√p * c) := by
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  have a := mul_nonneg sp.le h0
  exact C.risk_lt (by linarith) (mul_lt_mul_of_pos_left h sp) (by nlinarith)

/-- **The cost increases strictly within the range of margins.** -/
theorem cost_inc (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hκ' : κ < κ') (hk : κ' < kst (zfl dU (U1 f) p) r) : bopt f p r κ < bopt f p r κ' := by
  have hν := C.sc H.p0 H.uni.mem.2
  exact C.opt_lt H (hν.l_pos (hκ.trans hκ'.le) hk).le (ellE_lt (hν.tst_anti H.r0 hκ hκ' hk)) (ellE_le _)

/-- **Every positive margin has a cost**, and also the zero margin if `P(G < 0) > 0`. -/
theorem cost_pos (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (h : 0 < κ ∨ mlw f (Iio 0) ≠ 0) : risk f √p < bopt f p r κ := by
  have hν := C.sc H.p0 H.uni.mem.2
  have hz : ¬ ∀ᵐ q ∂(zfl dU (U1 f) p), κ ≤ q.1 := by
    rcases h with h | h
    · exact hν.low κ h
    · exact fun hh => C.low_zero H.p0 H.uni.mem.2 h (hh.mono fun q hq => hκ.trans hq)
  obtain ⟨T, e, -⟩ := hν.tst_fin H.r0 hκ hk hz
  have := C.opt_lt H (hν.l_pos hκ hk).le (show ellE (tst (zfl dU (U1 f) p) r κ) < 1 by rw [e, ellE_coe]; exact ell_lt T) le_rfl
  rwa [mul_one] at this

/-- **No cost at zero margin** if `P(G < 0) = 0`, as for the noiseless threshold. -/
theorem cost_zero (H : Mx dU (U1 f) r p) (h : mlw f (Iio 0) = 0) : 0 < kst (zfl dU (U1 f) p) r ∧ bopt f p r 0 = risk f √p := by
  obtain ⟨a, b⟩ := (C.sc H.p0 H.uni.mem.2).tst_top H.r0 (C.nn_zero H.p0 H.uni.mem.2 h)
  exact ⟨b, by rw [bopt, a, ellE_top, mul_one]⟩
end Cls
end Full
