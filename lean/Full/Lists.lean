import Full.Val4
/-! Lists with close averages of finitely many test functions are close after a permutation. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The ramp from `j` to `j + 1`. -/
def rp (j : ℕ) (y : ℝ) : ℝ := max 0 (min 1 (y - j))

/-- Indicator of the points above `j`. -/
def ab (j : ℕ) (y : ℝ) : ℝ := if (j : ℝ) < y then 1 else 0

theorem rp_ab (j : ℕ) (y : ℝ) : rp j y ≤ ab j y := by
  unfold rp ab
  split_ifs with h
  · exact max_le zero_le_one (min_le_left _ _)
  · exact max_le le_rfl ((min_le_right _ _).trans (by linarith))

theorem ab_rp (j : ℕ) (y : ℝ) : ab (j + 1) y ≤ rp j y := by
  unfold rp ab
  split_ifs with h
  · push_cast at h
    rw [min_eq_left (by linarith)]; exact le_max_right _ _
  · exact le_max_left _ _

theorem ab_nn (j : ℕ) (y : ℝ) : 0 ≤ ab j y := by unfold ab; split_ifs <;> norm_num
theorem ab_le (j : ℕ) (y : ℝ) : ab j y ≤ 1 := by unfold ab; split_ifs <;> norm_num

theorem rp_sum (J : ℕ) (y : ℝ) : ∑ j ∈ Finset.range J, rp j y = max 0 (min (J:ℝ) y) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, rp]
    push_cast
    have : (0:ℝ) ≤ J := Nat.cast_nonneg J
    rcases le_total y 0 with h | h
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left h, max_eq_left (by linarith)]; ring
    rcases le_total y J with h1 | h1
    · rw [min_eq_right h1, min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right h, max_eq_left (by linarith)]; ring
    rcases le_total y (J + 1) with h2 | h2
    · rw [min_eq_left h1, min_eq_right (by linarith), min_eq_right h2, max_eq_right this, max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [min_eq_left h1, min_eq_left (by linarith), min_eq_left h2, max_eq_right this, max_eq_right zero_le_one, max_eq_right (by linarith)]

theorem ab_low {J : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ J) : y ≤ ∑ j ∈ Finset.range J, ab j y := by
  have := rp_sum J y
  rw [min_eq_right h1, max_eq_right h0] at this
  conv_lhs => rw [← this]
  exact Finset.sum_le_sum fun j _ => rp_ab j y

theorem ab_up {J : ℕ} {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ J) : ∑ j ∈ Finset.range J, ab j y ≤ y + 1 := by
  have := rp_sum J y
  rw [min_eq_right h1, max_eq_right h0] at this
  conv_rhs => rw [← this]
  have h2 : ∑ j ∈ Finset.range J, ab j y ≤ ∑ j ∈ Finset.range (J + 1), ab j y := by
    rw [Finset.sum_range_succ]; linarith [ab_nn J y]
  refine h2.trans ?_
  rw [Finset.sum_range_succ']
  exact add_le_add (Finset.sum_le_sum fun j _ => ab_rp j y) (ab_le _ _)

variable {n : ℕ}

/-- For increasing lists the indicators are ordered. -/
theorem ab_mono {A B : Fin n → ℝ} (hA : Monotone A) (hB : Monotone B) (j : ℕ) :
    ∑ i, |ab j (A i) - ab j (B i)| = |∑ i, ab j (A i) - ∑ i, ab j (B i)| := by
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∀ i, ab j (B i) ≤ ab j (A i)
  · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i))]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (h i))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have a1 : A i ≤ j ∧ (j : ℝ) < B i := by
      unfold ab at hi
      split_ifs at hi with p1 p2 p2
      · exact absurd hi (lt_irrefl _)
      · norm_num at hi
      · exact ⟨not_lt.mp p1, p2⟩
      · exact absurd hi (lt_irrefl _)
    have h' : ∀ i', ab j (A i') ≤ ab j (B i') := fun i' => by
      unfold ab
      split_ifs with p1 p2 p2
      · exact le_rfl
      · rcases le_total i i' with q | q
        · exact absurd (a1.2.trans_le (hB q)) p2
        · exact absurd p1 (not_lt.mpr ((hA q).trans a1.1))
      · exact zero_le_one
      · exact le_rfl
    rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => sub_nonpos.mpr (h' i)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => abs_of_nonpos (sub_nonpos.mpr (h' i))

/-- **Increasing lists** with close averages of the ramps are close. -/
theorem sorted_close {A B : Fin n → ℝ} (hA : Monotone A) (hB : Monotone B) {J : ℕ} (a1 : ∀ i, 0 ≤ A i ∧ A i ≤ J) (b1 : ∀ i, 0 ≤ B i ∧ B i ≤ J) {η : ℝ}
    (h : ∀ j < J, |∑ i, rp j (A i) - ∑ i, rp j (B i)| ≤ η) : ∑ i, |A i - B i| ≤ 4 * n + J * η := by
  set NA : ℕ → ℝ := fun j => ∑ i, ab j (A i) with hNA
  set NB : ℕ → ℝ := fun j => ∑ i, ab j (B i) with hNB
  have p1 (i) : |A i - B i| ≤ 1 + ∑ j ∈ Finset.range J, |ab j (A i) - ab j (B i)| := by
    have h1 := ab_low (a1 i).1 (a1 i).2
    have h2 := ab_up (a1 i).1 (a1 i).2
    have h3 := ab_low (b1 i).1 (b1 i).2
    have h4 := ab_up (b1 i).1 (b1 i).2
    have h5 := Finset.abs_sum_le_sum_abs (fun j => ab j (A i) - ab j (B i)) (Finset.range J)
    rw [Finset.sum_sub_distrib] at h5
    have h6 := abs_le.mp h5
    rw [abs_le]; constructor <;> linarith [h6.1, h6.2]
  have sum1 {C : Fin n → ℝ} (j : ℕ) : 0 ≤ ∑ i, ab j (C i) ∧ ∑ i, ab j (C i) ≤ n := by
    refine ⟨Finset.sum_nonneg fun i _ => ab_nn _ _, ?_⟩
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ab_le j (C i)
    simpa using this
  have s1 {C : Fin n → ℝ} (j : ℕ) : ∑ i, ab (j + 1) (C i) ≤ ∑ i, rp j (C i) := Finset.sum_le_sum fun i _ => ab_rp j _
  have s2 {C : Fin n → ℝ} (j : ℕ) : ∑ i, rp j (C i) ≤ ∑ i, ab j (C i) := Finset.sum_le_sum fun i _ => rp_ab j _
  have p2 (m : ℕ) (hm : m ≤ J) : ∑ j ∈ Finset.range m, |NA (j + 1) - NB (j + 1)| ≤ (NA 0 - NA m) + (NB 0 - NB m) + m * η := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := abs_le.mp (h m (by omega))
      have x1 := s1 (C := A) m
      have x2 := s1 (C := B) m
      have x3 := s2 (C := A) m
      have x4 := s2 (C := B) m
      have h3 : |NA (m + 1) - NB (m + 1)| ≤ (NA m - NA (m + 1)) + (NB m - NB (m + 1)) + η := by
        simp only [hNA, hNB]
        rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
      push_cast; linarith
  have p3 : ∑ j ∈ Finset.range J, |NA j - NB j| ≤ 3 * n + J * η := by
    have h1 : ∑ j ∈ Finset.range J, |NA j - NB j| ≤ ∑ j ∈ Finset.range (J + 1), |NA j - NB j| := by
      rw [Finset.sum_range_succ]; linarith [abs_nonneg (NA J - NB J)]
    rw [Finset.sum_range_succ'] at h1
    have h2 := p2 J le_rfl
    have a2 := sum1 (C := A) 0
    have a3 := sum1 (C := B) 0
    have a4 := sum1 (C := A) J
    have a5 := sum1 (C := B) J
    have h3 : |NA 0 - NB 0| ≤ n := by rw [abs_le]; constructor <;> simp only [hNA, hNB] <;> linarith
    simp only [hNA, hNB] at h1 h2 h3 ⊢
    linarith
  calc ∑ i, |A i - B i| ≤ ∑ i, (1 + ∑ j ∈ Finset.range J, |ab j (A i) - ab j (B i)|) := Finset.sum_le_sum fun i _ => p1 i
    _ = n + ∑ j ∈ Finset.range J, |NA j - NB j| := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_congr rfl fun j _ => ab_mono hA hB j]; simp [hNA, hNB]
    _ ≤ _ := by linarith

/-- **Lists with close averages** are close after a permutation. -/
theorem lists_close {a b : Fin n → ℝ} {lo h : ℝ} (hh : 0 < h) {J : ℕ} (a1 : ∀ i, lo ≤ a i ∧ a i ≤ lo + J * h) (b1 : ∀ i, lo ≤ b i ∧ b i ≤ lo + J * h) {η : ℝ}
    (hr : ∀ j < J, |∑ i, rp j ((a i - lo) / h) - ∑ i, rp j ((b i - lo) / h)| ≤ η) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, |a i - b (σ i)| ≤ h * (4 * n + J * η) := by
  set A : Fin n → ℝ := fun i => (a i - lo) / h with hA
  set B : Fin n → ℝ := fun i => (b i - lo) / h with hB
  set α := Tuple.sort A
  set β := Tuple.sort B
  have r (C : Fin n → ℝ) (c1 : ∀ i, lo ≤ C i ∧ C i ≤ lo + J * h) (i) : 0 ≤ (C i - lo) / h ∧ (C i - lo) / h ≤ J := by
    refine ⟨div_nonneg (by linarith [(c1 i).1]) hh.le, ?_⟩
    rw [div_le_iff₀ hh]; linarith [(c1 i).2]
  have h1 := sorted_close (Tuple.monotone_sort A) (Tuple.monotone_sort B) (J := J) (fun i => r a a1 _) (fun i => r b b1 _) fun j hj => by
    have e1 : ∑ i, rp j ((A ∘ Tuple.sort A) i) = ∑ i, rp j (A i) := Equiv.sum_comp (Tuple.sort A) fun i => rp j (A i)
    have e2 : ∑ i, rp j ((B ∘ Tuple.sort B) i) = ∑ i, rp j (B i) := Equiv.sum_comp (Tuple.sort B) fun i => rp j (B i)
    rw [e1, e2]; exact hr j hj
  refine ⟨α.symm.trans β, ?_⟩
  have e3 : ∑ i, |a i - b ((α.symm.trans β) i)| = ∑ i, |a (α i) - b (β i)| := by
    rw [← Equiv.sum_comp α fun i => |a i - b ((α.symm.trans β) i)|]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [e3]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hh.le)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (A ∘ Tuple.sort A) i - (B ∘ Tuple.sort B) i = (a (α i) - b (β i)) / h := by
    change (a (α i) - lo) / h - (b (β i) - lo) / h = _
    ring
  rw [this, abs_div, abs_of_pos hh]; field_simp

end Full
