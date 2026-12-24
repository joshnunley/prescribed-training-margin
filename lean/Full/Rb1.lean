import Full.Ra4
import MarginSlack
/-! **Slack of the reference matrix**: the deterministic bound for the two Gaussian vectors. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {n : ℕ} {ρ : ℝ}

/-- Nonnegative unit test vectors. -/
def Sv (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {y | (∀ i, 0 ≤ y i) ∧ ‖y‖ = 1}

/-- Value of a nonnegative unit vector for the Gaussian vectors `g` and `h`, with `ρ` the length of `h` off the axis. -/
def gvl (f g b : Fin n → ℝ) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, pf f y i * g i + ‖pf f y‖ * ρ - ∑ i, y i * b i

theorem eip (a b : EuclideanSpace ℝ (Fin n)) : ⟪a, b⟫ = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; ring

/-- The normalized vector `f`. -/
def f0 (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => f i / √(∑ j, f j ^ 2)

theorem f0_nm {f : Fin n → ℝ} (hf : 0 < ∑ j, f j ^ 2) : ‖f0 f‖ = 1 := by
  have q := Real.sqrt_pos.mpr hf
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  simp only [f0, div_pow, Real.sq_sqrt hf.le]
  rw [← Finset.sum_div, div_self hf.ne', one_pow]

theorem f0_ip (f : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ⟪y, f0 f⟫ = (∑ i, f i * y i) / √(∑ j, f j ^ 2) := by
  rw [eip, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [f0]; ring

theorem pf_eq {f : Fin n → ℝ} (hf : 0 < ∑ j, f j ^ 2) (y : EuclideanSpace ℝ (Fin n)) : pf f y = y - ⟪y, f0 f⟫ • f0 f := by
  have q := Real.sqrt_pos.mpr hf
  have qs := Real.sq_sqrt hf.le
  ext i
  rw [f0_ip]
  simp only [pf, f0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  calc f i / (∑ j, f j ^ 2) * ∑ j, f j * y j = f i / √(∑ j, f j ^ 2) ^ 2 * ∑ j, f j * y j := by rw [qs]
    _ = _ := by field_simp

theorem pf_f0 {f : Fin n → ℝ} (hf : 0 < ∑ j, f j ^ 2) : pf f (f0 f) = 0 := by
  rw [pf_eq hf, real_inner_self_eq_norm_sq, f0_nm hf]; simp

theorem pf_sub (f : Fin n → ℝ) (y y' : EuclideanSpace ℝ (Fin n)) : pf f y - pf f y' = pf f (y - y') := by
  ext i
  have h : ∑ j, f j * (y j - y' j) = ∑ j, f j * y j - ∑ j, f j * y' j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  change y i - f i / (∑ j, f j ^ 2) * ∑ j, f j * y j - (y' i - f i / (∑ j, f j ^ 2) * ∑ j, f j * y' j) = (y i - y' i) - f i / (∑ j, f j ^ 2) * ∑ j, f j * (y j - y' j)
  rw [h]; ring

theorem pf_le' (f : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ‖pf f y‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq ((pf_le f y).trans (EuclideanSpace.real_norm_sq_eq y).ge) (norm_nonneg _)

theorem sum_nm (y : EuclideanSpace ℝ (Fin n)) (b : Fin n → ℝ) : |∑ i, y i * b i| ≤ ‖y‖ * √(∑ i, b i ^ 2) := by
  have := cs_sum (fun i => y i) b
  rwa [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)] at this

theorem gvl_lip (hρ : 0 ≤ ρ) (f g b : Fin n → ℝ) (y y' : EuclideanSpace ℝ (Fin n)) : gvl f g b ρ y' - gvl f g b ρ y ≤ (√(∑ i, g i ^ 2) + ρ + √(∑ i, b i ^ 2)) * ‖y - y'‖ := by
  have a1 : |∑ i, pf f y' i * g i - ∑ i, pf f y i * g i| ≤ ‖y - y'‖ * √(∑ i, g i ^ 2) := by
    have e : ∑ i, pf f y' i * g i - ∑ i, pf f y i * g i = ∑ i, pf f (y' - y) i * g i := by
      rw [← pf_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply]; ring
    rw [e, norm_sub_rev]
    exact (sum_nm _ _).trans (mul_le_mul_of_nonneg_right (pf_le' _ _) (Real.sqrt_nonneg _))
  have a2 : ‖pf f y'‖ - ‖pf f y‖ ≤ ‖y - y'‖ := (norm_sub_norm_le _ _).trans (by rw [pf_sub, norm_sub_rev y]; exact pf_le' _ _)
  have a3 : |∑ i, y i * b i - ∑ i, y' i * b i| ≤ ‖y - y'‖ * √(∑ i, b i ^ 2) := by
    have e : ∑ i, y i * b i - ∑ i, y' i * b i = ∑ i, (y - y') i * b i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply]; ring
    rw [e]; exact sum_nm _ _
  unfold gvl
  have := mul_le_mul_of_nonneg_right a2 hρ
  linarith [(abs_le.mp a1).2, (abs_le.mp a3).2]

/-- Far from `f`, a displacement `D ≥ b - g` bounds the value. -/
theorem gvl_far {f g b D : Fin n → ℝ} (hf : 0 < ∑ j, f j ^ 2) (hD : ∀ i, b i - g i ≤ D i) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Sv n) :
    (ρ - √(∑ i, D i ^ 2)) * ‖pf f y‖ - (|∑ i, f i * g i| + |∑ i, f i * D i|) / √(∑ i, f i ^ 2) ≤ gvl f g b ρ y := by
  have q := Real.sqrt_pos.mpr hf
  have a1 : ∑ i, y i * b i ≤ ∑ i, y i * D i + ∑ i, y i * g i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hD i) (hy.1 i)]
  have a2 := (abs_le.mp (sum_nm (pf f y) D)).2
  have a3 : |∑ i, f i * y i| ≤ √(∑ i, f i ^ 2) := by
    have := sum_nm y f
    rw [hy.2, one_mul] at this
    simpa only [mul_comm] using this
  have a4 (v : Fin n → ℝ) : |(∑ i, f i * y i) * (∑ i, f i * v i) / ∑ i, f i ^ 2| ≤ |∑ i, f i * v i| / √(∑ i, f i ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos hf, div_le_div_iff₀ hf q]
    calc |∑ i, f i * y i| * |∑ i, f i * v i| * √(∑ i, f i ^ 2) ≤ √(∑ i, f i ^ 2) * |∑ i, f i * v i| * √(∑ i, f i ^ 2) := by gcongr
      _ = |∑ i, f i * v i| * √(∑ i, f i ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hf.le]
  have a5 := pf_ip f y g
  have a6 := pf_ip f y D
  have b1 := (abs_le.mp (a4 g)).2
  have b2 := (abs_le.mp (a4 D)).2
  unfold gvl
  rw [add_div]
  linarith

theorem gvl_f0 {f g b : Fin n → ℝ} (hf : 0 < ∑ j, f j ^ 2) : gvl f g b ρ (f0 f) = -(∑ i, f i * b i) / √(∑ i, f i ^ 2) := by
  unfold gvl
  rw [pf_f0 hf, neg_div, Finset.sum_div]
  simp only [f0, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, norm_zero, zero_add, zero_sub, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lower bound for the value** in terms of averages. -/
theorem gvl_low (hn : 0 < n) {f g b D : Fin n → ℝ} (hpos : ∀ i, 0 < f i) (hD : ∀ i, b i - g i ≤ D i) (hρ : 0 ≤ ρ) {α k L r : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (h1 : √((∑ i, D i ^ 2) / n) + α ≤ ρ / √n) (h2 : k ≤ -((∑ i, f i * b i) / n) / √((∑ i, f i ^ 2) / n)) (h3 : √((∑ i, g i ^ 2) / n) + ρ / √n + √((∑ i, b i ^ 2) / n) ≤ L)
    (h4 : (|(∑ i, f i * g i) / n| + |(∑ i, f i * D i) / n|) / √((∑ i, f i ^ 2) / n) ≤ α * r / 2) (h5 : 2 * L * r ≤ k / 2) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Sv n) :
    min (α * r / 2) (k / 2) * √n ≤ gvl f g b ρ y := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hf : 0 < ∑ j, f j ^ 2 := Finset.sum_pos (fun i _ => pow_pos (hpos i) 2) Finset.univ_nonempty
  have q := Real.sqrt_pos.mpr hf
  have sn := Real.sqrt_pos.mpr n0
  have ss := Real.sq_sqrt n0.le
  have sd (x : ℝ) (hx : 0 ≤ x) : √(x / n) = √x / √n := Real.sqrt_div hx _
  have nn (v : Fin n → ℝ) : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sd _ (nn _)] at h1 h2 h4
  rw [sd _ (nn _), sd _ (nn _)] at h3
  rw [← le_div_iff₀ sn]
  have nq (A : ℝ) : A / n / (√(∑ i, f i ^ 2) / √n) = A / √(∑ i, f i ^ 2) / √n := by
    have hh : (n:ℝ) = √n * √n := by rw [← sq, ss]
    calc _ = A / (√n * √n) / (√(∑ i, f i ^ 2) / √n) := by rw [← hh]
      _ = _ := by field_simp
  have far := gvl_far (ρ := ρ) hf hD hy
  have lip := gvl_lip hρ f g b y (f0 f)
  refine TrainingMargin.Correction.two_cases (G := fun y => gvl f g b ρ y / √n) (f := f0 f) (a := α) (k := k) (L := L) (r := r) (ε := α * r / 2) hy.2 (f0_nm hf) ?_ ?_ ?_ ?_ hα hL hr h5 le_rfl
  · rw [f0_ip]; exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (hy.1 i)) q.le
  · rw [← sub_div, div_le_iff₀ sn]
    refine lip.trans ?_
    have : √(∑ i, g i ^ 2) + ρ + √(∑ i, b i ^ 2) ≤ L * √n := by
      rw [← div_le_iff₀ sn, add_div, add_div]; exact h3
    calc _ ≤ L * √n * ‖y - f0 f‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring
  · rw [← pf_eq hf, le_div_iff₀ sn]
    refine le_trans ?_ far
    have e1 : (|∑ i, f i * g i| + |∑ i, f i * D i|) / √(∑ i, f i ^ 2) ≤ α * r / 2 * √n := by
      rw [abs_div, abs_div, abs_of_pos n0, ← add_div] at h4
      rwa [nq, div_le_iff₀ sn] at h4
    have e2 : α * √n ≤ ρ - √(∑ i, D i ^ 2) := by
      have : (√(∑ i, D i ^ 2) / √n + α) * √n ≤ ρ / √n * √n := mul_le_mul_of_nonneg_right h1 sn.le
      rw [add_mul, div_mul_cancel₀ _ sn.ne', div_mul_cancel₀ _ sn.ne'] at this; linarith
    have := mul_le_mul_of_nonneg_right e2 (norm_nonneg (pf f y))
    linarith
  · rw [gvl_f0 hf]
    refine h2.trans (le_of_eq ?_)
    rw [← neg_div, nq]
end Full
