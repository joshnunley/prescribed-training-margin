import Full.Fd3
import MarginBall
import MarginAdaptive
/-! **The primal-dual stage of the margin correction**, deterministic part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (ball inside closest)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {τ M B : ℝ}

/-- Projection onto the ball of radius `M`. -/
def rbl {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : ℝ) (y : F) : F := if ‖y‖ ≤ M then y else (M / ‖y‖) • y

/-- Positive parts of the coordinates. -/
def psp (y : Ed n) : Ed n := WithLp.toLp 2 fun i => max 0 (y i)

theorem psp_app (y : Ed n) (i : Fin n) : psp y i = max 0 (y i) := rfl
theorem psp_nn (y : Ed n) (i : Fin n) : 0 ≤ psp y i := le_max_left _ _

theorem rbl_le (hM : 0 ≤ M) (y : E) : ‖rbl M y‖ ≤ M := by
  unfold rbl; split_ifs with h
  · exact h
  · have h0 : 0 < ‖y‖ := hM.trans_lt (not_le.mp h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']

/-- The projection moves `y` closer to every point of the ball. -/
theorem rbl_near (y : E) {z : E} (hz : ‖z‖ ≤ M) : ‖rbl M y - z‖ ≤ ‖y - z‖ := by
  unfold rbl; split_ifs with h
  · exact le_rfl
  · have hM : 0 ≤ M := (norm_nonneg _).trans hz
    have h1 := not_le.mp h
    have h0 : 0 < ‖y‖ := hM.trans_lt h1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have c := (le_abs_self _).trans (abs_real_inner_le_norm y z)
    have c2 := c.trans (mul_le_mul_of_nonneg_left hz h0.le)
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    have l1 : 0 ≤ 1 - M / ‖y‖ := by rw [sub_nonneg, div_le_one h0]; exact h1.le
    have e : M / ‖y‖ * (M * ‖y‖) = M ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left c2 l1, sq_nonneg (‖y‖ - M)]

theorem ball_eq (x : E) : ball x = rbl 1 x := by unfold ball rbl TrainingMargin.unit; rw [one_div]

theorem psp_near (y : Ed n) {z : Ed n} (hz : ∀ i, 0 ≤ z i) : ‖psp y - z‖ ≤ ‖y - z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, psp_app]
  rcases le_total 0 (y i) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]; nlinarith [hz i]

theorem rbl_nn (hM : 0 ≤ M) {y : Ed n} (hy : ∀ i, 0 ≤ y i) (i : Fin n) : 0 ≤ rbl M y i := by
  unfold rbl; split_ifs
  · exact hy i
  · exact mul_nonneg (by positivity) (hy i)

/-- One simultaneous projected step for `⟪e, w⟫ + ⟪y, A w - b⟫`: ascent in `w` and descent in `y`. `T` is the transpose of `A`. -/
def pdu (A : E → Ed n) (T : Ed n → E) (e : E) (b : Ed n) (τ M : ℝ) (z : E × Ed n) : E × Ed n :=
  (ball (z.1 + τ • (e + T z.2)), rbl M (psp (z.2 + τ • (b - A z.1))))

/-- **The primal-dual iteration**, started at zero. -/
def pit (A : E → Ed n) (T : Ed n → E) (e : E) (b : Ed n) (τ M : ℝ) : ℕ → E × Ed n
  | 0 => 0
  | j + 1 => pdu A T e b τ M (pit A T e b τ M j)

/-- Average of the first `J` vectors `w`. -/
def pav (A : E → Ed n) (T : Ed n → E) (e : E) (b : Ed n) (M : ℝ) (J : ℕ) : E := (J:ℝ)⁻¹ • ∑ j ∈ Finset.range J, (pit A T e b (√(J:ℝ))⁻¹ M j).1

variable {A : E →ₗ[ℝ] Ed n} {T : Ed n → E} {e : E} {b : Ed n}

theorem pit_in (hM : 0 ≤ M) (j : ℕ) : ‖(pit A T e b τ M j).1‖ ≤ 1 ∧ ‖(pit A T e b τ M j).2‖ ≤ M ∧ ∀ i, 0 ≤ (pit A T e b τ M j).2 i := by
  cases j with
  | zero => exact ⟨by change ‖(0:E)‖ ≤ 1; simp, by change ‖(0 : Ed n)‖ ≤ M; simpa using hM, fun i => le_rfl⟩
  | succ j => exact ⟨inside _, rbl_le hM _, rbl_nn hM (psp_nn _)⟩

/-- One step against a comparator. -/
theorem pdu_one (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (z : E × Ed n) {w : E} (hw : ‖w‖ ≤ 1) {y : Ed n} (hy : ∀ i, 0 ≤ y i) (hy2 : ‖y‖ ≤ M) :
    2 * τ * ((⟪e, w⟫ + ⟪z.2, A w - b⟫) - (⟪e, z.1⟫ + ⟪y, A z.1 - b⟫)) ≤ (‖z.1 - w‖ ^ 2 + ‖z.2 - y‖ ^ 2) - (‖(pdu A T e b τ M z).1 - w‖ ^ 2 + ‖(pdu A T e b τ M z).2 - y‖ ^ 2) +
      τ ^ 2 * (‖e + T z.2‖ ^ 2 + ‖b - A z.1‖ ^ 2) := by
  obtain ⟨u, v⟩ := z
  simp only [pdu]
  have h1 : ‖ball (u + τ • (e + T v)) - w‖ ^ 2 ≤ ‖(u - w) + τ • (e + T v)‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [ball_eq]
    exact (rbl_near _ hw).trans_eq (by congr 1; abel)
  have h2 : ‖rbl M (psp (v + τ • (b - A u))) - y‖ ^ 2 ≤ ‖(v - y) + τ • (b - A u)‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact ((rbl_near _ hy2).trans (psp_near _ hy)).trans_eq (by congr 1; abel)
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right] at h1 h2
  have e1 : ⟪u - w, e + T v⟫ = ⟪e, u⟫ - ⟪e, w⟫ + (⟪v, A u⟫ - ⟪v, A w⟫) := by
    rw [real_inner_comm, inner_add_left, hT, map_sub, inner_sub_right, inner_sub_right]
  have e2 : ⟪v - y, b - A u⟫ = ⟪v, b⟫ - ⟪v, A u⟫ - (⟪y, b⟫ - ⟪y, A u⟫) := by rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [e1] at h1; rw [e2] at h2
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- **Regret** of the first `J` steps. -/
theorem pit_sum (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (hM : 0 ≤ M) {w : E} (hw : ‖w‖ ≤ 1) {y : Ed n} (hy : ∀ i, 0 ≤ y i) (hy2 : ‖y‖ ≤ M) {G : ℝ}
    (hG : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ M → ‖e + T v‖ ^ 2 + ‖b - A u‖ ^ 2 ≤ G) (J : ℕ) :
    2 * τ * ∑ j ∈ Finset.range J, ((⟪e, w⟫ + ⟪(pit A T e b τ M j).2, A w - b⟫) - (⟪e, (pit A T e b τ M j).1⟫ + ⟪y, A (pit A T e b τ M j).1 - b⟫)) ≤
      (‖w‖ ^ 2 + ‖y‖ ^ 2) - (‖(pit A T e b τ M J).1 - w‖ ^ 2 + ‖(pit A T e b τ M J).2 - y‖ ^ 2) + J * (τ ^ 2 * G) := by
  induction J with
  | zero =>
    have a1 : ‖(pit A T e b τ M 0).1 - w‖ = ‖w‖ := by change ‖(0:E) - w‖ = _; rw [zero_sub, norm_neg]
    have a2 : ‖(pit A T e b τ M 0).2 - y‖ = ‖y‖ := by change ‖(0 : Ed n) - y‖ = _; rw [zero_sub, norm_neg]
    rw [a1, a2]; simp
  | succ J ih =>
    have h := pdu_one (τ := τ) (e := e) (b := b) hT (pit A T e b τ M J) hw hy hy2
    have q := mul_le_mul_of_nonneg_left (hG _ _ (pit_in (A := A) (T := T) (e := e) (b := b) (τ := τ) hM J).1 (pit_in (A := A) (T := T) (e := e) (b := b) (τ := τ) hM J).2.1) (sq_nonneg τ)
    change _ ≤ _ - (‖(pdu A T e b τ M (pit A T e b τ M J)).1 - w‖ ^ 2 + ‖(pdu A T e b τ M (pit A T e b τ M J)).2 - y‖ ^ 2) + _
    rw [Finset.sum_range_succ, mul_add, Nat.cast_succ, add_mul, one_mul]
    linarith

theorem pav_in (hM : 0 ≤ M) (J : ℕ) : ‖pav A T e b M J‖ ≤ 1 := by
  rw [pav, norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos J with h | h
  · subst h; simp
  have h0 : (0:ℝ) < J := Nat.cast_pos.mpr h
  rw [inv_mul_le_iff₀ h0, mul_one]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (pit_in hM j).1).trans_eq ?_)
  simp

/-- **Gap of the averages**, against a feasible vector `w`. -/
theorem pav_gap (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (hM : 0 ≤ M) {J : ℕ} (hJ : 0 < J) {w : E} (hw : ‖w‖ ≤ 1) (hf : ∀ i, b i ≤ A w i) {y : Ed n} (hy : ∀ i, 0 ≤ y i) (hy2 : ‖y‖ ≤ M) {G : ℝ}
    (hG : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ M → ‖e + T v‖ ^ 2 + ‖b - A u‖ ^ 2 ≤ G) :
    ⟪e, w⟫ + ⟪y, b - A (pav A T e b M J)⟫ ≤ ⟪e, pav A T e b M J⟫ + (1 + M ^ 2 + G) / (2 * √(J:ℝ)) := by
  have h0 : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have s0 := Real.sqrt_pos.mpr h0
  have ss := Real.mul_self_sqrt h0.le
  set τ := (√(J:ℝ))⁻¹ with hτ
  have H := pit_sum (τ := τ) (e := e) (b := b) hT hM hw hy hy2 hG J
  have low (j : ℕ) : 0 ≤ ⟪(pit A T e b τ M j).2, A w - b⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (sub_nonneg.mpr (hf i)) ((pit_in hM j).2.2 i)
  have e1 : ∑ j ∈ Finset.range J, (⟪e, (pit A T e b τ M j).1⟫ + ⟪y, A (pit A T e b τ M j).1 - b⟫) = J * (⟪e, pav A T e b M J⟫ + ⟪y, A (pav A T e b M J) - b⟫) := by
    have : (J:ℝ) • pav A T e b M J = ∑ j ∈ Finset.range J, (pit A T e b τ M j).1 := by rw [pav, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rw [mul_add, inner_sub_right, mul_sub, ← real_inner_smul_right, ← real_inner_smul_right, ← map_smul, this, map_sum, inner_sum, inner_sum, Finset.sum_add_distrib]
    simp only [inner_sub_right]
    rw [Finset.sum_sub_distrib]; simp
  have e2 : (J:ℝ) * ⟪e, w⟫ ≤ ∑ j ∈ Finset.range J, (⟪e, w⟫ + ⟪(pit A T e b τ M j).2, A w - b⟫) := by
    calc (J:ℝ) * ⟪e, w⟫ = ∑ j ∈ Finset.range J, ⟪e, w⟫ := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (low j)
  rw [Finset.sum_sub_distrib, e1] at H
  have n1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have n2 : ‖y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy2 2
  have t0 : 0 < τ := inv_pos.mpr s0
  have t1 : (J:ℝ) * (τ ^ 2 * G) = G := by rw [hτ, inv_pow, Real.sq_sqrt h0.le]; field_simp
  have t2 : τ * J = √(J:ℝ) := by rw [hτ, inv_mul_eq_iff_eq_mul₀ s0.ne', ss]
  rw [t1] at H
  have key : 2 * √(J:ℝ) * (⟪e, w⟫ - (⟪e, pav A T e b M J⟫ + ⟪y, A (pav A T e b M J) - b⟫)) ≤ 1 + M ^ 2 + G := by
    rw [← t2]
    have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * τ)
    nlinarith [sq_nonneg ‖(pit A T e b τ M J).1 - w‖, sq_nonneg ‖(pit A T e b τ M J).2 - y‖]
  have k2 := (le_div_iff₀' (by positivity : 0 < 2 * √(J:ℝ))).mpr key
  have e3 : ⟪y, b - A (pav A T e b M J)⟫ = -⟪y, A (pav A T e b M J) - b⟫ := by rw [← inner_neg_right, neg_sub]
  rw [e3]; linarith

/-- **Output of the first stage**: nearly the best alignment and a small residual. -/
theorem pav_out (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (hM : 0 < M) {J : ℕ} (hJ : 0 < J) (he : ‖e‖ ≤ 1) {w : E} (hw : ‖w‖ ≤ 1) (hf : ∀ i, b i ≤ A w i) {G : ℝ}
    (hG : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ M → ‖e + T v‖ ^ 2 + ‖b - A u‖ ^ 2 ≤ G) :
    ⟪e, w⟫ - (1 + M ^ 2 + G) / (2 * √(J:ℝ)) ≤ ⟪e, pav A T e b M J⟫ ∧ ‖psp (b - A (pav A T e b M J))‖ ≤ (2 + (1 + M ^ 2 + G) / (2 * √(J:ℝ))) / M := by
  have a := pav_gap (e := e) (b := b) hT hM.le hJ hw hf (y := 0) (fun _ => le_rfl) (by simpa using hM.le) hG
  rw [inner_zero_left, add_zero] at a
  refine ⟨by linarith, ?_⟩
  set v := pav A T e b M J with hv
  set r := psp (b - A v) with hr
  by_cases r0 : ‖r‖ = 0
  · rw [r0]
    have : 0 ≤ G := le_trans (by positivity) (hG 0 0 (by simp) (by simpa using hM.le))
    positivity
  have r1 : 0 < ‖r‖ := (norm_nonneg _).lt_of_ne (Ne.symm r0)
  have c := pav_gap (e := e) (b := b) hT hM.le hJ hw hf (y := (M / ‖r‖) • r) (fun i => mul_nonneg (by positivity) (psp_nn _ i)) (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ r0]) hG
  have sq : ⟪r, b - A v⟫ = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, hr, psp_app]
    rcases le_total 0 ((b - A v) i) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, mul_zero, mul_zero]
  rw [real_inner_smul_left, sq, show M / ‖r‖ * ‖r‖ ^ 2 = M * ‖r‖ by field_simp] at c
  have b1 := abs_le.mp ((abs_real_inner_le_norm e w).trans (mul_le_one₀ he (norm_nonneg _) hw))
  have b2 := abs_le.mp ((abs_real_inner_le_norm e v).trans (mul_le_one₀ he (norm_nonneg _) (pav_in hM.le J)))
  rw [le_div_iff₀' hM]
  linarith [b1.1, b2.2]
end Full
