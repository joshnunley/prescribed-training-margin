import Full.Fh2
/-! **Threshold, flipped threshold and probit links** have a unique maximizer and satisfy condition (24). -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {s η θ u τ : ℝ}

/-- `P(u + N > 0) = Φ(u)`. -/
theorem pP_thr (hτ : 0 < τ) (u : ℝ) : ∫ z, (if 0 < u + τ * z then (1:ℝ) else 0) ∂g1 = pP (τ⁻¹ * u) := by
  have e : (fun z => if 0 < u + τ * z then (1:ℝ) else 0) = (Ioi (-(τ⁻¹ * u))).indicator fun _ => 1 := by
    funext z
    have : 0 < u + τ * z ↔ z ∈ Ioi (-(τ⁻¹ * u)) := by
      have h : u + τ * z = τ * (z + τ⁻¹ * u) := by field_simp; ring
      rw [h, mul_pos_iff_of_pos_left hτ, mem_Ioi, neg_lt_iff_pos_add]
    by_cases h : 0 < u + τ * z
    · rw [if_pos h, indicator_of_mem (this.mp h)]
    · rw [if_neg h, indicator_of_notMem fun hh => h (this.mpr hh)]
  rw [e, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have := pP_neg (τ⁻¹ * u)
  rw [pP] at this
  rw [this]; ring

/-- `E Φ(u + τ N) = Φ(u / √(1 + τ²))`. -/
theorem pP_smo (u τ : ℝ) : ∫ z, pP (u + τ * z) ∂g1 = pP ((√(1 + τ ^ 2))⁻¹ * u) := by
  have r0 : 0 < √(1 + τ ^ 2) := by positivity
  have sq : (-τ) ^ 2 + 1 ^ 2 = √(1 + τ ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  have h := g1_sum sq (f := (Iic u).indicator fun _ => (1:ℝ)) (measurable_const.indicator measurableSet_Iic) (B := 1) fun x => by
    by_cases hx : x ∈ Iic u
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have a (z : ℝ) : ∫ y, (Iic u).indicator (fun _ => (1:ℝ)) (-τ * z + 1 * y) ∂g1 = pP (u + τ * z) := by
    rw [pP_int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : -τ * z + 1 * y ∈ Iic u ↔ y ∈ Iic (u + τ * z) := by rw [mem_Iic, mem_Iic]; constructor <;> intro h <;> linarith
    by_cases hy : y ∈ Iic (u + τ * z)
    · simp only [indicator_of_mem hy, indicator_of_mem (this.mpr hy)]
    · simp only [indicator_of_notMem hy, indicator_of_notMem fun hh => hy (this.mp hh)]
  simp only [a] at h
  rw [← h, pP_int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have : √(1 + τ ^ 2) * y ∈ Iic u ↔ y ∈ Iic ((√(1 + τ ^ 2))⁻¹ * u) := by rw [mem_Iic, mem_Iic, ← div_eq_inv_mul, le_div_iff₀ r0, mul_comm]
  by_cases hy : y ∈ Iic ((√(1 + τ ^ 2))⁻¹ * u)
  · simp only [indicator_of_mem hy, indicator_of_mem (this.mpr hy)]
  · simp only [indicator_of_notMem hy, indicator_of_notMem fun hh => hy (this.mp hh)]

theorem hsd_flipped (s1 : s < 1) (b : ℝ) : hsd (fun x => 2 * flipped η x) s b = 1 + (1 - 2 * η) * (2 * pP ((√(1 - s))⁻¹ * √s * b) - 1) := by
  have t := Real.sqrt_pos.mpr (show 0 < 1 - s by linarith)
  have h := pP_thr t (√s * b)
  have i : Integrable (fun z => if 0 < √s * b + √(1 - s) * z then (1:ℝ) else 0) g1 := Integrable.of_bound
    (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun z => by split_ifs <;> simp)
  have e (z : ℝ) : 2 * flipped η (√s * b + √(1 - s) * z) = 2 * η + 2 * (1 - 2 * η) * (if 0 < √s * b + √(1 - s) * z then (1:ℝ) else 0) := by unfold flipped; ring
  unfold hsd
  simp only [e]
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const, integral_const_mul, h, probReal_univ, one_smul, mul_assoc (√(1 - s))⁻¹ √s b]
  ring

/-- **Hard threshold with flips** (with `η = 0` the hard threshold itself). -/
theorem flipped_dec (h0 : 0 ≤ η) (h1 : η < 1 / 2) : Gdec fun x => 2 * flipped η x := by
  refine fmz_dec (flipped_link h0 h1).cls (α := 1 - 2 * η) (c := fun s => (√(1 - s))⁻¹ * √s) (by linarith) (by linarith) (fun s hs => ?_) (fun s hs t ht hst => ?_) (fun s hs t ht hst => ?_) (fun s hs b => hsd_flipped hs.2 b)
  · have := Real.sqrt_pos.mpr (show 0 < 1 - s by linarith [hs.2])
    have := Real.sqrt_pos.mpr hs.1
    positivity
  · have := Real.sqrt_pos.mpr (show 0 < 1 - t by linarith [ht.2])
    exact mul_le_mul (inv_anti₀ this (Real.sqrt_le_sqrt (by linarith))) (Real.sqrt_le_sqrt hst) (Real.sqrt_nonneg _) (by positivity)
  · have e (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : (1 - s) * ((√(1 - s))⁻¹ * √s) ^ 2 / s ^ 2 = s⁻¹ := by
      have a : 0 < 1 - s := by linarith [hs.2]
      have b := hs.1
      rw [mul_pow, inv_pow, Real.sq_sqrt a.le, Real.sq_sqrt b.le]; field_simp
    simp only
    rw [e s hs, e t ht]
    exact inv_strictAnti₀ hs.1 hst

theorem hsd_probit (s1 : s ≤ 1) (b : ℝ) : hsd (fun x => 2 * probit θ x) s b = 1 + 1 * (2 * pP ((√(1 + θ ^ 2 * (1 - s)))⁻¹ * (θ * √s) * b) - 1) := by
  have h := pP_smo (θ * √s * b) (θ * √(1 - s))
  have e (z : ℝ) : 2 * probit θ (√s * b + √(1 - s) * z) = 2 * pP (θ * √s * b + θ * √(1 - s) * z) := by
    have : θ * (√s * b + √(1 - s) * z) = θ * √s * b + θ * √(1 - s) * z := by ring
    unfold probit pP; rw [this]
  unfold hsd
  simp only [e]
  rw [integral_const_mul, h, mul_pow, Real.sq_sqrt (by linarith), mul_assoc _ (θ * √s) b]; ring

/-- **The probit link.** -/
theorem probit_dec (hθ : 0 < θ) : Gdec fun x => 2 * probit θ x := by
  have k (s : ℝ) (hs : s < 1) : 0 < 1 + θ ^ 2 * (1 - s) := by have : 0 < 1 - s := by linarith
                                                              positivity
  refine fmz_dec (probit_link hθ).cls (α := 1) (c := fun s => (√(1 + θ ^ 2 * (1 - s)))⁻¹ * (θ * √s)) one_pos le_rfl (fun s hs => ?_) (fun s hs t ht hst => ?_) (fun s hs t ht hst => ?_) (fun s hs b => hsd_probit hs.2.le b)
  · have := Real.sqrt_pos.mpr (k s hs.2)
    have := Real.sqrt_pos.mpr hs.1
    positivity
  · have := Real.sqrt_pos.mpr (k t ht.2)
    refine mul_le_mul (inv_anti₀ this (Real.sqrt_le_sqrt ?_)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst) hθ.le) (by positivity) (by positivity)
    nlinarith [sq_nonneg θ]
  · have e (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : (1 - s) * ((√(1 + θ ^ 2 * (1 - s)))⁻¹ * (θ * √s)) ^ 2 / s ^ 2 = θ ^ 2 * (s * ((1 - s)⁻¹ + θ ^ 2))⁻¹ := by
      have a : 0 < 1 - s := by linarith [hs.2]
      have b := hs.1
      have d := k s hs.2
      rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt d.le, Real.sq_sqrt b.le]; field_simp
    simp only
    rw [e s hs, e t ht]
    have a : 0 < 1 - t := by linarith [ht.2]
    have b := hs.1
    have b' : 0 < 1 - s := by linarith
    refine mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) ?_) (by positivity)
    exact mul_lt_mul hst (add_le_add (inv_anti₀ a (by linarith)) le_rfl) (by positivity) ht.1.le
end Full
