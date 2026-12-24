import Full.Fin1
/-! The distance between the data and the reference matrix on a good event. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Square of the part of a margin beyond a level. -/
def tsq (T w : ℝ) : ℝ := max (|w| - T) 0 ^ 2

theorem tsq_nn (T w : ℝ) : 0 ≤ tsq T w := sq_nonneg _
theorem tsq_sq (T w : ℝ) : w ^ 2 ≤ 2 * T ^ 2 + 2 * tsq T w := by
  have h1 : |w| ≤ T + max (|w| - T) 0 := by linarith [le_max_left (|w| - T) 0]
  have h2 := pow_le_pow_left₀ (abs_nonneg w) h1 2
  rw [sq_abs] at h2
  unfold tsq; nlinarith [sq_nonneg (T - max (|w| - T) 0)]
theorem tsq_four {T : ℝ} (hT : 0 < T) (w : ℝ) : tsq T w ≤ w ^ 4 / T ^ 2 := by
  unfold tsq
  rw [le_div_iff₀ (by positivity)]
  rcases le_total |w| T with h | h
  · rw [max_eq_right (by linarith), zero_pow two_ne_zero, zero_mul]; positivity
  · rw [max_eq_left (by linarith)]
    have e : w ^ 4 = |w| ^ 2 * |w| ^ 2 := by rw [sq_abs]; ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_le_pow_left₀ hT.le h 2) (by positivity) (by positivity)
theorem tsq_qd {T : ℝ} (hT : 0 ≤ T) : Qd (fun _ : S => tsq T) 0 1 := by
  refine ⟨le_rfl, zero_le_one, fun m => ?_, fun m u w => ?_, ?_⟩
  · simp [tsq, hT]
  · have a1 : 0 ≤ max (|u| - T) 0 := le_max_right _ _
    have a2 : 0 ≤ max (|w| - T) 0 := le_max_right _ _
    have b1 : max (|u| - T) 0 ≤ |u| := max_le (by linarith) (abs_nonneg _)
    have b2 : max (|w| - T) 0 ≤ |w| := max_le (by linarith) (abs_nonneg _)
    have h1 : |max (|u| - T) 0 - max (|w| - T) 0| ≤ |u - w| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_right]; exact abs_abs_sub_abs_le _ _
    have e : tsq T u - tsq T w = (max (|u| - T) 0 + max (|w| - T) 0) * (max (|u| - T) 0 - max (|w| - T) 0) := by unfold tsq; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
  · unfold Function.uncurry tsq; fun_prop

section
variable {n : ℕ}
/-- Normalised list. -/
def unv (F : Fin n → ℝ) (i : Fin n) : ℝ := (√(∑ j, F j ^ 2))⁻¹ * F i

theorem unv_le (F : Fin n → ℝ) : ∑ i, unv F i ^ 2 ≤ 1 := by
  have s0 : 0 ≤ ∑ j, F j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [unv, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt s0]
  exact inv_mul_le_one

theorem unv_sub (F G : Fin n → ℝ) (h : 0 < ∑ j, F j ^ 2) : ∑ i, (unv F i - unv G i) ^ 2 ≤ 4 * (∑ i, (F i - G i) ^ 2) / ∑ j, F j ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 F
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 G
  have nx (F : Fin n → ℝ) : ‖(WithLp.toLp 2 F : EuclideanSpace ℝ (Fin n))‖ = √(∑ j, F j ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have hx : x ≠ 0 := by
    rw [← norm_pos_iff, nx]; exact Real.sqrt_pos.mpr h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (unit_sub (y := y) hx) 2
  have e1 : ‖dr x - dr y‖ ^ 2 = ∑ i, (unv F i - unv G i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [dr, x, y, nx, unv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have e2 : ‖x - y‖ ^ 2 = ∑ i, (F i - G i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have e3 : ‖x‖ ^ 2 = ∑ j, F j ^ 2 := by rw [nx, Real.sq_sqrt h.le]
  rw [e1, div_pow, mul_pow, e2, e3] at h1
  refine h1.trans (le_of_eq (by norm_num))

theorem card_dc {X : Type} (x y : Fin n → X) {A : ℝ} (hA : 0 ≤ A) (h : ∑ i, dc (x i) (y i) ≤ ENNReal.ofReal A) :
    ∃ N : Finset (Fin n), (∀ i, i ∉ N → x i = y i) ∧ (N.card : ℝ) ≤ A := by
  classical
  refine ⟨Finset.univ.filter fun i => x i ≠ y i, fun i hi => by simpa using hi, ?_⟩
  have e : ∑ i, dc (x i) (y i) = ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = y i <;> simp [dc, hi]
  rw [e, ← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp h

/-- Sum over the mismatched rows of the squared difference of margins. -/
theorem mis_sq {z z' : Fin n → ℝ} {N : Finset (Fin n)} (hN : ∀ i, i ∉ N → z i = z' i) (hp : 0 < p) {T A D : ℝ} (hA : (N.card : ℝ) ≤ A)
    (h1 : ∑ i, tsq T (√p * z i) ≤ D) (h2 : ∑ i, tsq T (√p * z' i) ≤ D) : ∑ i, (z i - z' i) ^ 2 ≤ (8 * T ^ 2 * A + 8 * D) / p := by
  have e : ∑ i, (z i - z' i) ^ 2 = ∑ i ∈ N, (z i - z' i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ N) fun i _ hi => ?_).symm
    rw [hN i hi, sub_self, zero_pow two_ne_zero]
  rw [e, le_div_iff₀ hp, Finset.sum_mul]
  have b (i : Fin n) : (z i - z' i) ^ 2 * p ≤ 8 * T ^ 2 + (4 * tsq T (√p * z i) + 4 * tsq T (√p * z' i)) := by
    have a1 := tsq_sq T (√p * z i)
    have a2 := tsq_sq T (√p * z' i)
    rw [mul_pow, Real.sq_sqrt hp.le] at a1 a2
    nlinarith [mul_nonneg hp.le (sq_nonneg (z i + z' i))]
  refine (Finset.sum_le_sum fun i _ => b i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have c1 : ∑ i ∈ N, (4 * tsq T (√p * z i) + 4 * tsq T (√p * z' i)) ≤ ∑ i, (4 * tsq T (√p * z i) + 4 * tsq T (√p * z' i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) fun i _ _ => by have := tsq_nn T (√p * z i); have := tsq_nn T (√p * z' i); positivity
  have c3 : ∑ i, (4 * tsq T (√p * z i) + 4 * tsq T (√p * z' i)) = 4 * ∑ i, tsq T (√p * z i) + 4 * ∑ i, tsq T (√p * z' i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have c2 : (N.card : ℝ) * (8 * T ^ 2) ≤ A * (8 * T ^ 2) := mul_le_mul_of_nonneg_right hA (by positivity)
  linarith

/-- Difference of the scores. -/
theorem mis_ks {k : S → ℝ → ℝ} {K : ℝ} (hk : ∀ m, BL (k m) K K) {M M' : Fin n → S} {z z' : Fin n → ℝ} {N : Finset (Fin n)} (hN : ∀ i, i ∉ N → M i = M' i ∧ z i = z' i) (h0 : 0 ≤ p) {r τ A B : ℝ}
    (hr : 0 ≤ r) (hτ : |r ^ 2 - p| ≤ τ) (hA : (N.card : ℝ) ≤ A) (hB : ∑ i, z' i ^ 2 ≤ B) : ∑ i, (k (M i) (r * z i) - k (M' i) (√p * z' i)) ^ 2 ≤ K ^ 2 * (τ * B + 4 * A) := by
  classical
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans hτ
  have b (i : Fin n) : (k (M i) (r * z i) - k (M' i) (√p * z' i)) ^ 2 ≤ K ^ 2 * (τ * z' i ^ 2 + if i ∈ N then 4 else 0) := by
    by_cases hi : i ∈ N
    · rw [if_pos hi, ← sq_abs]
      have h1 : |k (M i) (r * z i) - k (M' i) (√p * z' i)| ≤ 2 * K := (abs_sub _ _).trans (by linarith [(hk (M i)).bd (r * z i), (hk (M' i)).bd (√p * z' i)])
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have : 0 ≤ K ^ 2 * (τ * z' i ^ 2) := by positivity
      nlinarith
    · obtain ⟨e1, e2⟩ := hN i hi
      rw [if_neg hi, add_zero, e1, e2, ← sq_abs]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) ((hk (M' i)).lip (r * z' i) (√p * z' i)) 2
      refine h1.trans ?_
      rw [mul_pow, sq_abs, ← sub_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_trans ?_ hτ) (sq_nonneg _)) (sq_nonneg _)
      have h4 : r ^ 2 - p = (r - √p) * (r + √p) := by
        calc r ^ 2 - p = r ^ 2 - √p ^ 2 := by rw [Real.sq_sqrt h0]
          _ = _ := by ring
      rw [h4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r + √p), ← sq_abs, sq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg p]
  refine (Finset.sum_le_sum fun i _ => b i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have e : ∑ i, (if i ∈ N then (4:ℝ) else 0) = N.card * 4 := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [e]
  have := mul_le_mul_of_nonneg_left hB τ0
  linarith
end

/-- Markov's inequality. -/
theorem Mb.mk {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F : Z → ℝ} {B τ : ℝ} (h0 : ∀ z, 0 ≤ F z) (hF : Mb μ F B) (hτ : 0 < τ) : μ {z | τ < F z} ≤ ENNReal.ofReal (B / τ) := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hF.1 τ
  have h2 : μ.real {z | τ ≤ F z} ≤ B / τ := by rw [le_div_iff₀ hτ]; linarith [hF.2]
  have h3 : μ {z | τ < F z} ≤ μ {z | τ ≤ F z} := measure_mono fun z (hz : τ < F z) => hz.le
  refine h3.trans ?_
  rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2
end Full
