import Full.Geo3
import Full.Over
/-! **Test vectors for the margin problem.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {n : ℕ} {κ c c' l ρ u : ℝ}

/-- Projection off `f`. -/
def pf (f y : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => y i - f i / (∑ j, f j ^ 2) * ∑ j, f j * y j

theorem pf_ip (f y g : Fin n → ℝ) : ∑ i, pf f y i * g i = ∑ i, y i * g i - (∑ i, f i * y i) * (∑ i, f i * g i) / ∑ i, f i ^ 2 := by
  have e (i : Fin n) : pf f y i * g i = y i * g i - (∑ j, f j * y j) / (∑ j, f j ^ 2) * (f i * g i) := by unfold pf; simp only; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

theorem pf_nm (f y : Fin n → ℝ) : ‖pf f y‖ ^ 2 = ∑ i, y i ^ 2 - (∑ i, f i * y i) ^ 2 / ∑ i, f i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  by_cases h0 : ∑ i, f i ^ 2 = 0
  · simp [pf, h0]
  have e (i : Fin n) : pf f y i ^ 2 = y i ^ 2 - 2 * ((∑ j, f j * y j) / (∑ j, f j ^ 2)) * (f i * y i) + ((∑ j, f j * y j) / (∑ j, f j ^ 2)) ^ 2 * f i ^ 2 := by unfold pf; simp only; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp; ring

theorem pf_le (f y : Fin n → ℝ) : ‖pf f y‖ ^ 2 ≤ ∑ i, y i ^ 2 := by
  rw [pf_nm]; have : 0 ≤ (∑ i, f i * y i) ^ 2 / ∑ i, f i ^ 2 := by positivity
  linarith

theorem pf_smul (f y : Fin n → ℝ) (a : ℝ) : pf f (fun i => a * y i) = a • pf f y := by
  ext i
  have : ∑ j, f j * (a * y j) = a * ∑ j, f j * y j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [pf, PiLp.smul_apply, smul_eq_mul, this]; ring

/-- Nonnegative test vectors of length at most one. -/
def Tv (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ^ 2 ≤ 1}

/-- Value of a test vector at the inner product `c`, for rows `((z_i, f_i), g_i)`. -/
def tval (κ c ρ : ℝ) (x : Fin n → (ℝ × ℝ) × ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, y i * (κ - c * (x i).1.1) - √(1 - c ^ 2) * ∑ i, pf (fun i => (x i).1.2) y i * (x i).2 - √(1 - c ^ 2) * (‖pf (fun i => (x i).1.2) y‖ * ρ)

theorem tval_smul (x : Fin n → (ℝ × ℝ) × ℝ) (y : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) : tval κ c ρ x (fun i => a * y i) = a * tval κ c ρ x y := by
  unfold tval
  rw [pf_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · ring

theorem cs_sum (a b : Fin n → ℝ) : |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The value changes little with `c`. -/
theorem tval_lip (hρ : 0 ≤ ρ) (x : Fin n → (ℝ × ℝ) × ℝ) {y : Fin n → ℝ} (hy : y ∈ Tv n) :
    tval κ c ρ x y - |c - c'| * √(∑ i, (x i).1.1 ^ 2) - |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√(∑ i, (x i).2 ^ 2) + ρ) ≤ tval κ c' ρ x y := by
  have y1 : √(∑ i, y i ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hy.2
  have p1 : ‖pf (fun i => (x i).1.2) y‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ((pf_le _ _).trans hy.2)
  have p2 : √(∑ i, pf (fun i => (x i).1.2) y i ^ 2) ≤ 1 := by rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]; exact p1
  have a1 : |∑ i, y i * (x i).1.1| ≤ √(∑ i, (x i).1.1 ^ 2) := (cs_sum _ _).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) y1)
  have a2 : |∑ i, pf (fun i => (x i).1.2) y i * (x i).2| ≤ √(∑ i, (x i).2 ^ 2) := (cs_sum _ _).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) p2)
  have a3 : |‖pf (fun i => (x i).1.2) y‖ * ρ| ≤ ρ := by rw [abs_mul, abs_of_nonneg hρ, abs_norm]; exact mul_le_of_le_one_left hρ p1
  have e (c : ℝ) : ∑ i, y i * (κ - c * (x i).1.1) = κ * ∑ i, y i - c * ∑ i, y i * (x i).1.1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have b1 : |(c - c') * ∑ i, y i * (x i).1.1| ≤ |c - c'| * √(∑ i, (x i).1.1 ^ 2) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
  have b2 : |(√(1 - c ^ 2) - √(1 - c' ^ 2)) * ((∑ i, pf (fun i => (x i).1.2) y i * (x i).2) + ‖pf (fun i => (x i).1.2) y‖ * ρ)| ≤ |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√(∑ i, (x i).2 ^ 2) + ρ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a2 a3)) (abs_nonneg _)
  unfold tval
  rw [e, e]
  linarith [(abs_le.mp b1).1, (abs_le.mp b2).1]

/-- Value of the test vector `m = (κ - c z - √(1-c²) g - l f)₊` in terms of averages. -/
theorem tval_m (hn : 0 < n) (x : Fin n → (ℝ × ℝ) × ℝ) :
    tval κ c ρ x (fun i => max 0 (dfc κ c l (x i))) = n * (avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x + l * avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x +
      √(1 - c ^ 2) * (avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x * avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x / avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x) -
      √(1 - c ^ 2) * (√(avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x - avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x ^ 2 / avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x) * (ρ / √n))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set m : Fin n → ℝ := fun i => max 0 (dfc κ c l (x i)) with hm
  have pt (i : Fin n) : m i * (κ - c * (x i).1.1) - √(1 - c ^ 2) * (m i * (x i).2) = m i ^ 2 + l * ((x i).1.2 * m i) := by
    have : m i * dfc κ c l (x i) = m i ^ 2 := by
      simp only [hm]
      rcases le_total 0 (dfc κ c l (x i)) with q | q
      · rw [max_eq_right q]; ring
      · rw [max_eq_left q]; ring
    unfold dfc at this; linarith
  have s1 : ∑ i, m i * (κ - c * (x i).1.1) - √(1 - c ^ 2) * ∑ i, m i * (x i).2 = ∑ i, m i ^ 2 + l * ∑ i, (x i).1.2 * m i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => pt i
  have nn : ‖pf (fun i => (x i).1.2) m‖ = √n * √((∑ i, m i ^ 2) / n - ((∑ i, (x i).1.2 * m i) / n) ^ 2 / ((∑ i, (x i).1.2 ^ 2) / n)) := by
    rw [← Real.sqrt_mul n0.le, ← Real.sqrt_sq (norm_nonneg (pf (fun i => (x i).1.2) m)), pf_nm]
    congr 1
    by_cases h0 : ∑ i, (x i).1.2 ^ 2 = 0
    · rw [h0]; field_simp
    · field_simp
  have sn := Real.sqrt_pos.mpr n0
  have ss := Real.sq_sqrt n0.le
  unfold tval avr
  simp only
  change ∑ i, m i * (κ - c * (x i).1.1) - √(1 - c ^ 2) * ∑ i, pf (fun i => (x i).1.2) m i * (x i).2 - √(1 - c ^ 2) * (‖pf (fun i => (x i).1.2) m‖ * ρ) =
    n * ((∑ i, m i ^ 2) / n + l * ((∑ i, (x i).1.2 * m i) / n) + √(1 - c ^ 2) * ((∑ i, (x i).1.2 * m i) / n * ((∑ i, (x i).1.2 * (x i).2) / n) / ((∑ i, (x i).1.2 ^ 2) / n)) -
      √(1 - c ^ 2) * (√((∑ i, m i ^ 2) / n - ((∑ i, (x i).1.2 * m i) / n) ^ 2 / ((∑ i, (x i).1.2 ^ 2) / n)) * (ρ / √n)))
  rw [pf_ip, nn]
  set R := √((∑ i, m i ^ 2) / n - ((∑ i, (x i).1.2 * m i) / n) ^ 2 / ((∑ i, (x i).1.2 ^ 2) / n))
  have e1 : (n:ℝ) * (√(1 - c ^ 2) * (R * (ρ / √n))) = √(1 - c ^ 2) * (√n * R * ρ) := by
    have : (n:ℝ) / √n = √n := by rw [div_eq_iff sn.ne', ← sq, ss]
    calc (n:ℝ) * (√(1 - c ^ 2) * (R * (ρ / √n))) = √(1 - c ^ 2) * ((n:ℝ) / √n * R * ρ) := by ring
      _ = _ := by rw [this]
  have e2 : (n:ℝ) * (√(1 - c ^ 2) * ((∑ i, (x i).1.2 * m i) / n * ((∑ i, (x i).1.2 * (x i).2) / n) / ((∑ i, (x i).1.2 ^ 2) / n))) =
      √(1 - c ^ 2) * ((∑ i, (x i).1.2 * m i) * (∑ i, (x i).1.2 * (x i).2) / ∑ i, (x i).1.2 ^ 2) := by
    by_cases h0 : ∑ i, (x i).1.2 ^ 2 = 0
    · rw [h0]; simp
    · field_simp
  have e3 : (n:ℝ) * ((∑ i, m i ^ 2) / n) = ∑ i, m i ^ 2 := mul_div_cancel₀ _ n0.ne'
  have e4 : (n:ℝ) * (l * ((∑ i, (x i).1.2 * m i) / n)) = l * ∑ i, (x i).1.2 * m i := by rw [mul_left_comm, mul_div_cancel₀ _ n0.ne']
  generalize (∑ i, (x i).1.2 * m i) / n * ((∑ i, (x i).1.2 * (x i).2) / n) / ((∑ i, (x i).1.2 ^ 2) / n) = X at e2 ⊢
  linear_combination s1 - e3 - e4 - e2 + e1

/-- The limiting value is positive. -/
theorem lim_pos {A B a s : ℝ} (ha : 0 < a) (hB : B ^ 2 ≤ a * A) (hf : s ^ 2 * u ^ 2 + l ^ 2 * a < A) : 0 < A + l * B - s * (√(A - B ^ 2 / a) * u) := by
  have A0 : 0 < A := lt_of_le_of_lt (by positivity) hf
  have d0 : 0 ≤ A - B ^ 2 / a := by rw [sub_nonneg, div_le_iff₀ ha]; linarith
  have q := Real.sq_sqrt d0
  have w0 := Real.sqrt_nonneg (A - B ^ 2 / a)
  set w := √(A - B ^ 2 / a)
  have e : a * w ^ 2 = a * A - B ^ 2 := by rw [q]; field_simp
  -- sign of the linear part
  have lB : (l * B) ^ 2 < A ^ 2 := by
    have : l ^ 2 * a < A := by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg u)]
    calc (l * B) ^ 2 = l ^ 2 * B ^ 2 := by ring
      _ ≤ l ^ 2 * (a * A) := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ = l ^ 2 * a * A := by ring
      _ < A * A := mul_lt_mul_of_pos_right this A0
      _ = _ := by ring
  have p1 : 0 < A + l * B := by have := abs_lt_of_sq_lt_sq lB A0.le; linarith [(abs_lt.mp this).1]
  have key : (s * u * w) ^ 2 < (A + l * B) ^ 2 := by
    have h1 : a * ((A + l * B) ^ 2 - (A - l ^ 2 * a) * w ^ 2) = A * (l * a + B) ^ 2 := by linear_combination (-(A - l ^ 2 * a)) * e
    have h2 : 0 ≤ (A + l * B) ^ 2 - (A - l ^ 2 * a) * w ^ 2 := by
      by_contra hc
      have := mul_neg_of_pos_of_neg ha (not_le.mp hc)
      rw [h1] at this; have : 0 ≤ A * (l * a + B) ^ 2 := by positivity
      linarith
    rcases eq_or_lt_of_le w0 with z | z
    · rw [← z]; simp only [mul_zero, zero_pow two_ne_zero]; positivity
    · have : s ^ 2 * u ^ 2 * w ^ 2 < (A - l ^ 2 * a) * w ^ 2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      calc (s * u * w) ^ 2 = s ^ 2 * u ^ 2 * w ^ 2 := by ring
        _ < _ := by linarith
  have := abs_lt_of_sq_lt_sq key p1.le
  linarith [(abs_lt.mp this).2]
end Full
