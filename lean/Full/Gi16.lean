import Full.Gi15
import Full.Lln
/-! **Quadratic transport cost** between an empirical law of marks and numbers and a law with a second moment, bounded by cell frequencies and tails. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {n : ℕ}

open Classical in
/-- `1{m ≠ m'} + |z - z'|²`. -/
def rcost (x x' : S × ℝ) : ℝ := (if x.1 = x'.1 then 0 else 1) + (x.2 - x'.2) ^ 2

theorem rcost_nn (x x' : S × ℝ) : 0 ≤ rcost x x' := add_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)

theorem rcost_tri (x y z : S × ℝ) : rcost x z ≤ 2 * rcost x y + 2 * rcost y z := by
  classical
  have h1 : (x.2 - z.2) ^ 2 ≤ 2 * (x.2 - y.2) ^ 2 + 2 * (y.2 - z.2) ^ 2 := by nlinarith [sq_nonneg ((x.2 - y.2) - (y.2 - z.2))]
  have h2 : (if x.1 = z.1 then (0:ℝ) else 1) ≤ 2 * (if x.1 = y.1 then 0 else 1) + 2 * (if y.1 = z.1 then 0 else 1) := by
    by_cases a : x.1 = y.1
    · rw [a]; split_ifs <;> norm_num
    · rw [if_neg a]; split_ifs <;> norm_num
  unfold rcost; linarith

/-- Squares beyond `R`. -/
def tlr (R z : ℝ) : ℝ := if R < |z| then z ^ 2 else 0

theorem tlr_nn (R z : ℝ) : 0 ≤ tlr R z := by unfold tlr; split_ifs; exacts [sq_nonneg _, le_rfl]
theorem tlr_meas (R : ℝ) : Measurable (tlr R) := by
  unfold tlr; exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
theorem tlr_ge {R : ℝ} (z : ℝ) : z ^ 2 ≤ R ^ 2 + tlr R z := by
  unfold tlr; split_ifs with h
  · linarith [sq_nonneg R]
  · rw [add_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp h) 2

/-- Cells of length `δ` in `[-R, R]` and one cell for the rest. -/
def cellj (R δ : ℝ) (L : ℕ) (z : ℝ) : Fin (L + 2) := if |z| ≤ R then ⟨min (⌊(z + R) / δ⌋₊ + 1) (L + 1), by omega⟩ else 0

theorem cellj_meas (R δ : ℝ) (L : ℕ) : Measurable (cellj R δ L) := by
  unfold cellj
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
  have a : Measurable fun z : ℝ => ⌊(z + R) / δ⌋₊ := Nat.measurable_floor.comp (by fun_prop)
  exact (measurable_from_nat (f := fun k : ℕ => (⟨min (k + 1) (L + 1), by omega⟩ : Fin (L + 2)))).comp a

theorem cell_same {R δ : ℝ} {L : ℕ} (hδ : 0 < δ) (hL : 2 * R / δ ≤ L) {z z' : ℝ} (H : cellj R δ L z = cellj R δ L z') : (R < |z| ∧ R < |z'|) ∨ |z - z'| ≤ δ := by
  have fl {z : ℝ} (hz : |z| ≤ R) : 0 ≤ (z + R) / δ ∧ ⌊(z + R) / δ⌋₊ ≤ L := by
    have := abs_le.mp hz
    have a : 0 ≤ (z + R) / δ := div_nonneg (by linarith) hδ.le
    refine ⟨a, ?_⟩
    have b : (z + R) / δ ≤ L := (div_le_div_of_nonneg_right (by linarith) hδ.le).trans hL
    exact_mod_cast (Nat.floor_le a).trans b
  by_cases h1 : |z| ≤ R <;> by_cases h2 : |z'| ≤ R
  · right
    obtain ⟨a1, a2⟩ := fl h1
    obtain ⟨b1, b2⟩ := fl h2
    rw [cellj, cellj, if_pos h1, if_pos h2, Fin.mk.injEq] at H
    have e : ⌊(z + R) / δ⌋₊ = ⌊(z' + R) / δ⌋₊ := by omega
    have c1 := Nat.floor_le a1
    have c2 := Nat.lt_floor_add_one ((z + R) / δ)
    have c3 := Nat.floor_le b1
    have c4 := Nat.lt_floor_add_one ((z' + R) / δ)
    rw [e] at c1 c2
    have d : |(z + R) / δ - (z' + R) / δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ, div_le_one hδ] at d
    rwa [show z + R - (z' + R) = z - z' by ring] at d
  · rw [cellj, cellj, if_pos h1, if_neg h2, Fin.ext_iff] at H
    simp at H
  · rw [cellj, cellj, if_neg h1, if_pos h2, Fin.ext_iff] at H
    simp at H
  · exact Or.inl ⟨not_le.mp h1, not_le.mp h2⟩

/-- **Cost by cells and tails.** -/
theorem grid_le {R δ : ℝ} {L : ℕ} (hδ : 0 < δ) (hL : 2 * R / δ ≤ L) (x x' : S × ℝ) :
    ENNReal.ofReal (rcost x x') ≤ ENNReal.ofReal (δ ^ 2) + {q : (S × ℝ) × (S × ℝ) | (q.1.1, cellj R δ L q.1.2) ≠ (q.2.1, cellj R δ L q.2.2)}.indicator (fun _ => ENNReal.ofReal (1 + 4 * R ^ 2)) (x, x') +
      ENNReal.ofReal (4 * tlr R x.2) + ENNReal.ofReal (4 * tlr R x'.2) := by
  classical
  have t1 := tlr_nn R x.2
  have t2 := tlr_nn R x'.2
  have s := sq_nonneg (x.2 + x'.2)
  by_cases h : (x.1, cellj R δ L x.2) = (x'.1, cellj R δ L x'.2)
  · rw [Set.indicator_of_notMem (by simp only [mem_ofPred_eq, not_not]; exact h), add_zero, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.mk.injEq] at h
    rw [rcost, if_pos h.1, zero_add]
    rcases cell_same hδ hL h.2 with ⟨a, b⟩ | a
    · rw [tlr, tlr, if_pos a, if_pos b]; nlinarith [sq_nonneg x.2, sq_nonneg x'.2, sq_nonneg δ]
    · have := pow_le_pow_left₀ (abs_nonneg _) a 2
      rw [sq_abs] at this; linarith
  · rw [Set.indicator_of_mem (by exact h), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : (if x.1 = x'.1 then (0:ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    have b := tlr_ge (R := R) x.2
    have c := tlr_ge (R := R) x'.2
    rw [rcost]; nlinarith [sq_nonneg δ]

/-- Uniform law on the indices. -/
def unif (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i
/-- **Empirical law** of a list. -/
def emp {T : Type} [MeasurableSpace T] (Y : Fin n → T) : Measure T := (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (Y i)

theorem unif_lint (hn : 0 < n) {f : Fin n → ℝ} (f0 : ∀ i, 0 ≤ f i) : ∫⁻ i, ENNReal.ofReal (f i) ∂(unif n) = ENNReal.ofReal ((∑ i, f i) / n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [unif, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => f0 i, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr n0.le), ENNReal.ofReal_inv_of_pos n0, ENNReal.ofReal_natCast]

theorem unif_prob (hn : 0 < n) : IsProbabilityMeasure (unif n) := ⟨by
  have n0 : (n:ℝ) ≠ 0 := by positivity
  have := unif_lint hn (f := fun _ => 1) fun _ => zero_le_one
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  rw [this, div_self n0, ENNReal.ofReal_one]⟩

theorem unif_real (hn : 0 < n) (s : Set (Fin n)) : (unif n).real s = (∑ i, s.indicator (fun _ => (1:ℝ)) i) / n := by
  have a := unif_lint hn (f := s.indicator fun _ => (1:ℝ)) fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) i
  have b : ∫⁻ i, ENNReal.ofReal (s.indicator (fun _ => (1:ℝ)) i) ∂(unif n) = unif n s := by
    rw [← lintegral_indicator_one (Set.toFinite s).measurableSet]
    refine lintegral_congr fun i => ?_
    by_cases h : i ∈ s <;> simp [h]
  rw [Measure.real, ← b, a, ENNReal.toReal_ofReal]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) i) (Nat.cast_nonneg _)

theorem emp_map {T : Type} [MeasurableSpace T] (Y : Fin n → T) : (unif n).map Y = emp Y := by
  have mY : Measurable Y := measurable_of_finite Y
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  rw [lintegral_map mF mY, unif, emp, lintegral_smul_measure, lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_finsetSum_measure]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [lintegral_dirac, lintegral_dirac' _ mF]
end Full
