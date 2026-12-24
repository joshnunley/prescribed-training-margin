import Full.Fe1
/-! **The correction of every coordinate**: projected gradient steps with backtracking, deterministic part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (ball inside closest Slack contract backtrack minimizes step_length)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {B c β ε : ℝ}

/-- Positive part of the residual `b - A w`. -/
def rsd (A : E → Ed n) (b : Ed n) (w : E) : Ed n := psp (b - A w)

open Classical in
/-- **One trial** from the vector `w` with the curvature `K`: the step that minimizes the quadratic model is accepted if its loss is at most the prediction, and otherwise the curvature is doubled. -/
def trl (A : E → Ed n) (T : Ed n → E) (b : Ed n) (s : E × ℝ) : E × ℝ :=
  if ‖rsd A b (ball (s.1 + s.2⁻¹ • T (rsd A b s.1)))‖ ^ 2 ≤ ‖rsd A b s.1‖ ^ 2 - 2 * ⟪rsd A b s.1, A (ball (s.1 + s.2⁻¹ • T (rsd A b s.1))) - A s.1⟫ + s.2 * ‖ball (s.1 + s.2⁻¹ • T (rsd A b s.1)) - s.1‖ ^ 2
  then (ball (s.1 + s.2⁻¹ • T (rsd A b s.1)), s.2) else (s.1, 2 * s.2)

open Classical in
/-- A trial, unless the residual is already below `ε`. -/
def trs (A : E → Ed n) (T : Ed n → E) (b : Ed n) (ε : ℝ) (s : E × ℝ) : E × ℝ := if ‖rsd A b s.1‖ < ε then s else trl A T b s

/-- The first `N` trials from `w` with curvature one, stopped when the residual is below `ε`. -/
def crn (A : E → Ed n) (T : Ed n → E) (b : Ed n) (ε : ℝ) (w : E) : ℕ → E × ℝ
  | 0 => (w, 1)
  | j + 1 => trs A T b ε (crn A T b ε w j)

/-- The trials without the stopping test. -/
def crt (A : E → Ed n) (T : Ed n → E) (b : Ed n) (w : E) : ℕ → E × ℝ
  | 0 => (w, 1)
  | j + 1 => trl A T b (crt A T b w j)

variable {A : E →ₗ[ℝ] Ed n} {T : Ed n → E} {b : Ed n}

theorem rsd_le (hA : ∀ x, ‖A x‖ ≤ B * ‖x‖) (hB : 0 ≤ B) {w : E} (hw : ‖w‖ ≤ 1) : ‖rsd A b w‖ ≤ ‖b‖ + B := by
  have h := psp_near (b - A w) (z := 0) fun _ => le_rfl
  rw [sub_zero, sub_zero] at h
  refine h.trans ((norm_sub_le _ _).trans (add_le_add le_rfl ((hA w).trans (mul_le_of_le_one_right hB hw))))

theorem tr_le (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (hA : ∀ x, ‖A x‖ ≤ B * ‖x‖) (hB : 0 ≤ B) (y : Ed n) : ‖T y‖ ≤ B * ‖y‖ := by
  by_cases h : ‖T y‖ = 0
  · rw [h]; positivity
  · have h0 : 0 < ‖T y‖ := (norm_nonneg _).lt_of_ne (Ne.symm h)
    have a := hT y (T y)
    rw [real_inner_self_eq_norm_sq] at a
    have b1 := (le_abs_self _).trans (abs_real_inner_le_norm y (A (T y)))
    have b2 := mul_le_mul_of_nonneg_left (hA (T y)) (norm_nonneg y)
    have : ‖T y‖ * ‖T y‖ ≤ B * ‖y‖ * ‖T y‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- **One trial**: the vector stays in the ball, the curvature stays bounded, the residual divided by the curvature decreases by a fixed factor, and the step is short. -/
theorem trl_ok (hT : ∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) (hA : ∀ x, ‖A x‖ ≤ B * ‖x‖) (hB : 1 ≤ B) (hβ : ‖b‖ ≤ β) (sl : Slack A b c) {α ρ : ℝ} (a0 : 0 ≤ α) (a1 : 4 * (2 * B ^ 2) * α ≤ c)
    (a2 : α * (β + B) ≤ 1) (r1 : √(1 - α * c) ≤ ρ) (r2 : 1 / 2 ≤ ρ) {s : E × ℝ} (h1 : ‖s.1‖ ≤ 1) (h2 : 1 ≤ s.2) (h3 : s.2 ≤ 2 * B ^ 2) :
    ‖(trl A T b s).1‖ ≤ 1 ∧ 1 ≤ (trl A T b s).2 ∧ (trl A T b s).2 ≤ 2 * B ^ 2 ∧ ‖rsd A b (trl A T b s).1‖ / (trl A T b s).2 ≤ ρ * (‖rsd A b s.1‖ / s.2) ∧ ‖(trl A T b s).1 - s.1‖ ≤ B * ‖rsd A b s.1‖ := by
  obtain ⟨w, K⟩ := s
  simp only at h1 h2 h3
  have B0 : 0 ≤ B := by linarith
  have K0 : 0 < K := by linarith
  unfold trl
  simp only
  set y := rsd A b w with hy
  set v := ball (w + K⁻¹ • T y) with hv
  have y0 := norm_nonneg y
  split_ifs with h
  · refine ⟨inside _, h2, h3, ?_, (step_length h2 h1).trans (tr_le hT hA B0 y)⟩
    simp only
    have yb : ‖y‖ ≤ β + B := (rsd_le hA B0 h1).trans (by linarith)
    have test (x : E) (hx : ‖x‖ ≤ 1) : ‖rsd A b v‖ ^ 2 ≤ ‖y‖ ^ 2 - 2 * ⟪y, A (x - w)⟫ + K * ‖x - w‖ ^ 2 := by
      have m := minimizes (w := w) (g := T y) K0 hx
      simp only [← hv, hT] at m
      rw [← map_sub] at h
      linarith
    have q := contract (z := rsd A b v) (y := y) (α := α) h1 sl (fun i => by rw [hy]; rfl) test K0.le a0 (by nlinarith) ((mul_le_mul_of_nonneg_left yb a0).trans a2)
    have q2 : ‖rsd A b v‖ ≤ ρ * ‖y‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right r1 y0)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt']
      exact q.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right q2 K0.le
  · have KB : K < B ^ 2 := by
      by_contra hK
      refine h ?_
      have := backtrack (A := A) (b := b) (w := w) (y := y) (K := K) v (fun i => by rw [hy]; rfl) (rsd A b v) (fun i => rfl) fun x => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hA x) 2
        rw [mul_pow] at this
        exact this.trans (mul_le_mul_of_nonneg_right (not_lt.mp hK) (sq_nonneg _))
      rwa [map_sub] at this
    refine ⟨h1, by simp only; linarith, by simp only; linarith, ?_, by simp only [sub_self, norm_zero]; positivity⟩
    simp only
    have : ‖y‖ / (2 * K) = 1 / 2 * (‖y‖ / K) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right r2 (by positivity)

/-- The stopped trials are among the trials. -/
theorem cor_crt (A : E → Ed n) (T : Ed n → E) (b : Ed n) (ε : ℝ) (w : E) (j : ℕ) : ∃ i ≤ j, crn A T b ε w j = crt A T b w i ∧ (‖rsd A b (crn A T b ε w j).1‖ < ε ∨ i = j) := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, Or.inr rfl⟩
  | succ j ih =>
    obtain ⟨i, hi, e, h⟩ := ih
    by_cases hs : ‖rsd A b (crn A T b ε w j).1‖ < ε
    · have q : crn A T b ε w (j + 1) = crn A T b ε w j := if_pos hs
      rw [q]; exact ⟨i, hi.trans (Nat.le_succ j), e, Or.inl hs⟩
    · have q : crn A T b ε w (j + 1) = trl A T b (crn A T b ε w j) := if_neg hs
      obtain rfl := h.resolve_left hs
      exact ⟨i + 1, le_rfl, by rw [q, e]; rfl, Or.inr rfl⟩

/-- **The correction succeeds**, with constants that depend only on the operator norm, the slack and the length of `b`. -/
theorem cor_ok (hB : 1 ≤ B) (hc : 0 < c) (hβ : 0 ≤ β) : ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (A : E →ₗ[ℝ] Ed n) (T : Ed n → E) (b : Ed n) (w : E) (ε : ℝ) (N : ℕ),
    (∀ y w, ⟪T y, w⟫ = ⟪y, A w⟫) → (∀ x, ‖A x‖ ≤ B * ‖x‖) → ‖b‖ ≤ β → Slack A b c → ‖w‖ ≤ 1 → C * ρ ^ N < ε →
    ‖rsd A b (crn A T b ε w N).1‖ < ε ∧ ‖(crn A T b ε w N).1‖ ≤ 1 ∧ ‖(crn A T b ε w N).1 - w‖ ≤ C * ‖rsd A b w‖ := by
  have B2 : 0 < 2 * B ^ 2 := by positivity
  set α := min (c / (4 * (2 * B ^ 2))) (1 / (β + B)) with hα
  have bB : 0 < β + B := by linarith
  have a0 : 0 < α := lt_min (by positivity) (by positivity)
  have a1 : 4 * (2 * B ^ 2) * α ≤ c := by
    have := (le_div_iff₀' (by positivity : 0 < 4 * (2 * B ^ 2))).mp (min_le_left (c / (4 * (2 * B ^ 2))) (1 / (β + B)))
    exact this
  have a2 : α * (β + B) ≤ 1 := (le_div_iff₀ bB).mp (min_le_right _ _)
  set ρ := max √(1 - α * c) (1 / 2) with hρ
  have r0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have r1 : ρ < 1 := max_lt ((Real.sqrt_lt' one_pos).mpr (by have := mul_pos a0 hc; linarith)) (by norm_num)
  have r2 : 0 < 1 - ρ := by linarith
  refine ⟨ρ, 2 * B ^ 2 * (β + B) + B * (2 * B ^ 2) / (1 - ρ), r0, r1, by positivity, ?_⟩
  intro E _ _ n A T b w ε N hT hA hb sl hw hN
  have B0 : 0 ≤ B := by linarith
  have inv (j : ℕ) : ‖(crt A T b w j).1‖ ≤ 1 ∧ 1 ≤ (crt A T b w j).2 ∧ (crt A T b w j).2 ≤ 2 * B ^ 2 := by
    induction j with
    | zero => exact ⟨hw, le_rfl, by change (1:ℝ) ≤ _; nlinarith⟩
    | succ j ih =>
      obtain ⟨i1, i2, i3, -⟩ := trl_ok hT hA hB hb sl a0.le a1 a2 (le_max_left _ (1 / 2)) (le_max_right _ _) ih.1 ih.2.1 ih.2.2
      exact ⟨i1, i2, i3⟩
  have st (j : ℕ) := trl_ok hT hA hB hb sl a0.le a1 a2 (le_max_left _ (1 / 2)) (le_max_right _ _) (inv j).1 (inv j).2.1 (inv j).2.2
  let Φ (j : ℕ) : ℝ := ‖rsd A b (crt A T b w j).1‖ / (crt A T b w j).2
  have Φ0 (j : ℕ) : 0 ≤ Φ j := div_nonneg (norm_nonneg _) (zero_le_one.trans (inv j).2.1)
  have Φs (j : ℕ) : Φ (j + 1) ≤ ρ * Φ j := (st j).2.2.2.1
  have Φp (j : ℕ) : Φ j ≤ ρ ^ j * Φ 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc]; exact (Φs j).trans (mul_le_mul_of_nonneg_left ih r0.le)
  have Φz : Φ 0 = ‖rsd A b w‖ := div_one _
  have back (j : ℕ) : ‖rsd A b (crt A T b w j).1‖ ≤ 2 * B ^ 2 * Φ j := by
    have k0 : 0 < (crt A T b w j).2 := zero_lt_one.trans_le (inv j).2.1
    have : ‖rsd A b (crt A T b w j).1‖ = (crt A T b w j).2 * Φ j := by simp only [Φ]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right (inv j).2.2 (Φ0 j)
  have mv (j : ℕ) : ‖(crt A T b w (j + 1)).1 - (crt A T b w j).1‖ ≤ B * (2 * B ^ 2) * Φ j := by
    rw [mul_assoc]; exact (st j).2.2.2.2.trans (mul_le_mul_of_nonneg_left (back j) B0)
  have far (j : ℕ) : ‖(crt A T b w j).1 - w‖ ≤ B * (2 * B ^ 2) * Φ 0 / (1 - ρ) := TrainingMargin.Adaptive.path (w := fun j => (crt A T b w j).1) (by positivity) r1 Φ0 mv Φs j
  obtain ⟨i, _, e, h⟩ := cor_crt A T b ε w N
  refine ⟨?_, by rw [e]; exact (inv i).1, ?_⟩
  · rcases h with h | rfl
    · exact h
    · rw [e]
      refine (back i).trans_lt (lt_of_le_of_lt ?_ hN)
      have : Φ 0 ≤ β + B := by rw [Φz]; exact (rsd_le hA B0 hw).trans (by linarith)
      have h1 := mul_le_mul_of_nonneg_left ((Φp i).trans (mul_le_mul_of_nonneg_left this (by positivity))) B2.le
      have h2 : 0 ≤ B * (2 * B ^ 2) / (1 - ρ) * ρ ^ i := by positivity
      linarith
  · rw [e]
    refine (far i).trans ?_
    rw [Φz]
    have : 0 ≤ 2 * B ^ 2 * (β + B) * ‖rsd A b w‖ := by positivity
    have e2 : B * (2 * B ^ 2) * ‖rsd A b w‖ / (1 - ρ) = B * (2 * B ^ 2) / (1 - ρ) * ‖rsd A b w‖ := by ring
    rw [e2]; linarith
end Full
