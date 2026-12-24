import Full.Fa2
/-! **Exact replies** of the matrix built from fresh vectors, to the vectors in its construction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- `u` is the orthonormal sequence of `x`, with zero for a vector in the span of the earlier ones. -/
def GSo (x u : ℕ → E) (N : ℕ) : Prop := ∀ i < N, u i = dr (x i - ∑ j ∈ Finset.range i, ⟪x i, u j⟫ • u j)

theorem dr_zo (x : E) : ‖dr x‖ = 1 ∨ dr x = 0 := by
  by_cases h : x = 0
  · right; rw [h, dr, smul_zero]
  · left; exact dr_norm h

theorem sum_in {u : ℕ → E} {i j : ℕ} (hj : j < i) (c : ℕ → ℝ) (ho : ∀ k < i, k ≠ j → ⟪u k, u j⟫ = (0:ℝ)) : ⟪∑ k ∈ Finset.range i, c k • u k, u j⟫ = c j * ⟪u j, u j⟫ := by
  rw [sum_inner, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), real_inner_smul_left]
  intro k hk hkj
  rw [real_inner_smul_left, ho k (Finset.mem_range.mp hk) hkj, mul_zero]

namespace GSo
variable {x u : ℕ → E} {N : ℕ} (H : GSo x u N)
include H

theorem zo {i : ℕ} (hi : i < N) : ‖u i‖ = 1 ∨ u i = 0 := by rw [H i hi]; exact dr_zo _

theorem self_mul {i : ℕ} (hi : i < N) (y : E) : (⟪y, u i⟫ * ⟪u i, u i⟫ : ℝ) = ⟪y, u i⟫ := by
  rcases H.zo hi with h | h
  · rw [real_inner_self_eq_norm_sq, h, one_pow, mul_one]
  · rw [h, inner_zero_right, zero_mul]

theorem orth_lt : ∀ i < N, ∀ j < i, ⟪u i, u j⟫ = (0:ℝ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi j hj
    have ho : ∀ k < i, k ≠ j → ⟪u k, u j⟫ = (0:ℝ) := fun k hk hkj => by
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [real_inner_comm]; exact ih j hj (hj.trans hi) k h
      · exact ih k hk (hk.trans hi) j h
    rw [H i hi, dr, real_inner_smul_left, inner_sub_left, sum_in hj (fun k => ⟪x i, u k⟫) ho, H.self_mul (hj.trans hi), sub_self, mul_zero]

theorem orth {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) : ⟪u i, u j⟫ = (0:ℝ) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [real_inner_comm]; exact H.orth_lt j hj i h
  · exact H.orth_lt i hi j h

/-- The residual is orthogonal to the earlier vectors. -/
theorem res_orth {i j : ℕ} (hj : j < i) (hi : i ≤ N) (y : E) : ⟪y - ∑ k ∈ Finset.range i, ⟪y, u k⟫ • u k, u j⟫ = (0:ℝ) := by
  rw [inner_sub_left, sum_in hj (fun k => ⟪y, u k⟫) fun k hk hkj => H.orth (hk.trans_le hi) (hj.trans_le hi) hkj, H.self_mul (hj.trans_le hi), sub_self]

theorem coef {i : ℕ} (hi : i < N) : ⟪x i, u i⟫ = ‖x i - ∑ j ∈ Finset.range i, ⟪x i, u j⟫ • u j‖ := by
  set r := x i - ∑ j ∈ Finset.range i, ⟪x i, u j⟫ • u j with hr
  have e : x i = r + ∑ j ∈ Finset.range i, ⟪x i, u j⟫ • u j := by rw [hr]; abel
  have e2 : ⟪∑ j ∈ Finset.range i, ⟪x i, u j⟫ • u j, u i⟫ = (0:ℝ) := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [real_inner_smul_left, H.orth (hj.trans hi) hi hj.ne, mul_zero]
  conv_lhs => rw [e]
  rw [inner_add_left, e2, add_zero, H i hi, ← hr]
  by_cases h : r = 0
  · simp [h]
  · rw [dr, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]

/-- Every vector of the sequence is the combination of the orthonormal vectors. -/
theorem span {i : ℕ} (hi : i < N) : x i = ∑ j ∈ Finset.range (i + 1), ⟪x i, u j⟫ • u j := by
  rw [Finset.sum_range_succ, H.coef hi]
  conv_rhs => rw [H i hi, norm_dr]
  abel
end GSo

/-- A column as a vector. -/
abbrev cvc (b : Fin n → ℝ) : Ed n := WithLp.toLp 2 b

theorem bk_add (x : Fin n → E) (p q : Ed n) : bk x (p + q) = bk x p + bk x q := by simp [bk, add_smul, Finset.sum_add_distrib]
theorem bk_smul (x : Fin n → E) (a : ℝ) (p : Ed n) : bk x (a • p) = a • bk x p := by simp [bk, mul_smul, Finset.smul_sum]
theorem bk_sum {ι : Type} (s : Finset ι) (x : Fin n → E) (p : ι → Ed n) : bk x (∑ i ∈ s, p i) = ∑ i ∈ s, bk x (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bk]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bk_add, ih]

theorem cvc_inner (b : Fin n → ℝ) (p : Ed n) : ⟪cvc b, p⟫ = ∑ i, b i * p i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem en_inner (p q : Ed n) : ⟪p, q⟫ = ∑ i, p i * q i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem bk_rpb (q : Ed n) (g : E) (x : Fin n → E) (p : Ed n) : bk (rpb q g x) p = ⟪p, q⟫ • g + (bk x p - ⟪p, q⟫ • bk x q) := by
  have e : bk (rpb q g x) p = ∑ i, ((p i * q i) • g + (p i • x i - (p i * q i) • bk x q)) := by
    rw [bk]; exact Finset.sum_congr rfl fun i _ => by rw [rpb]; module
  rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← en_inner]; rfl

theorem bk_rpf (e : E) (b : Fin n → ℝ) (x : Fin n → E) (p : Ed n) : bk (rpf e b x) p = ⟪cvc b, p⟫ • e + (bk x p - ⟪bk x p, e⟫ • e) := by
  have h : bk (rpf e b x) p = ∑ i, ((b i * p i) • e + (p i • x i - ⟪p i • x i, e⟫ • e)) := by
    rw [bk]; exact Finset.sum_congr rfl fun i _ => by rw [rpf, real_inner_smul_left]; module
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← cvc_inner, ← sum_inner]; rfl

theorem rm_rpb (q : Ed n) (g : E) (x : Fin n → E) (w : E) : rm (rpb q g x) w = ⟪g, w⟫ • q + (rm x w - ⟪rm x w, q⟫ • q) := by
  ext i
  rw [rm_apply, rpb, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, bk_rm, real_inner_comm q (rm x w)]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rm_apply]; ring

theorem rm_rpf (e : E) (b : Fin n → ℝ) (x : Fin n → E) (w : E) : rm (rpf e b x) w = ⟪e, w⟫ • cvc b + rm x (w - ⟪w, e⟫ • e) := by
  ext i
  rw [rm_apply, rpf, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rm_apply, inner_sub_right, real_inner_smul_right, real_inner_comm e w]; ring

section
variable {q : ℕ → Ed n} {e : ℕ → E} {A : ℕ → E} {B : ℕ → Fin n → ℝ} {N : ℕ}

/-- **Reply on the left** to one of the vectors `q j`. -/
theorem bk_rpz (oq : ∀ i < N, ∀ j < N, i ≠ j → ⟪q i, q j⟫ = (0:ℝ)) (oe : ∀ i < N, ∀ j < N, i ≠ j → ⟪e i, e j⟫ = (0:ℝ)) (m : Fin n → E) (r k j : ℕ) (hr : k + r ≤ N) (h1 : k ≤ j) (h2 : j < k + r) (hj : ‖q j‖ = 1) :
    bk (rpz q e A B k r m) (q j) = ∑ l ∈ Finset.Ico k j, ⟪cvc (B l), q j⟫ • e l + (A j - ∑ l ∈ Finset.Ico k j, ⟪A j, e l⟫ • e l) := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [rpz, bk_rpb]
    rcases h1.eq_or_lt with h | h
    · subst h
      rw [real_inner_self_eq_norm_sq, hj]; simp
    · rw [oq j (by omega) k (by omega) h.ne', bk_rpf, ih (k + 1) (by omega) h (by omega), Finset.sum_eq_sum_Ico_succ_bot h, Finset.sum_eq_sum_Ico_succ_bot h]
      have z (c : ℕ → ℝ) : ⟪∑ l ∈ Finset.Ico (k + 1) j, c l • e l, e k⟫ = (0:ℝ) := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl := Finset.mem_Ico.mp hl
        rw [real_inner_smul_left, oe l (by omega) k (by omega) (by omega), mul_zero]
      rw [inner_add_left, inner_sub_left, z, z]
      module

/-- **Reply on the right** to one of the vectors `e j`. -/
theorem rm_rpz (oq : ∀ i < N, ∀ j < N, i ≠ j → ⟪q i, q j⟫ = (0:ℝ)) (oe : ∀ i < N, ∀ j < N, i ≠ j → ⟪e i, e j⟫ = (0:ℝ)) (m : Fin n → E) (r k j : ℕ) (hr : k + r ≤ N) (h1 : k ≤ j) (h2 : j < k + r) (hj : ‖e j‖ = 1) :
    rm (rpz q e A B k r m) (e j) = ∑ l ∈ Finset.Ico k (j + 1), ⟪A l, e j⟫ • q l + (cvc (B j) - ∑ l ∈ Finset.Ico k (j + 1), ⟪cvc (B j), q l⟫ • q l) := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    rw [rpz, rm_rpb, rm_rpf]
    rcases h1.eq_or_lt with h | h
    · subst h
      rw [real_inner_self_eq_norm_sq, hj]; simp
    · rw [oe k (by omega) j (by omega) h.ne, oe j (by omega) k (by omega) h.ne', zero_smul, zero_smul, sub_zero, zero_add, ih (k + 1) (by omega) h (by omega), Finset.sum_eq_sum_Ico_succ_bot (show k < j + 1 by omega),
        Finset.sum_eq_sum_Ico_succ_bot (show k < j + 1 by omega)]
      have z (c : ℕ → ℝ) : ⟪∑ l ∈ Finset.Ico (k + 1) (j + 1), c l • q l, q k⟫ = (0:ℝ) := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl := Finset.mem_Ico.mp hl
        rw [real_inner_smul_left, oq l (by omega) k (by omega) (by omega), mul_zero]
      rw [inner_add_left, inner_sub_left, z, z]
      module
end

theorem bk_sgw (v : E) (a : Fin n → ℝ) (z : Fin n → E) (p : Ed n) : bk (sgw v a z) p = ⟪cvc a, p⟫ • v + (bk z p - ⟪bk z p, v⟫ • v) := bk_rpf v a z p
theorem rm_sgw (v : E) (a : Fin n → ℝ) (z : Fin n → E) (w : E) : rm (sgw v a z) w = ⟪v, w⟫ • cvc a + rm z (w - ⟪w, v⟫ • v) := rm_rpf v a z w
end Full
