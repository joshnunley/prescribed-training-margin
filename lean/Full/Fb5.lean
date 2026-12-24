import Full.Fb4
/-! **The scalar recursion** and its orthonormal sequence. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ} {i j : ℕ}

/-- The score of `c G + √(1 - c²) N` relative to a standard normal, and its derivative. -/
def phs (ν : Measure ℝ) (c : ℝ) : ℝ → ℝ := msc (ν.map fun x => c * x) (1 - c ^ 2)
def phd (ν : Measure ℝ) (c : ℝ) : ℝ → ℝ := msd (ν.map fun x => c * x) (1 - c ^ 2)

/-- State of the scalar recursion. -/
structure Rst where
  a : ℝ
  l : ℝ
  g : ℕ → ℝ
  Φ : Src → ℝ
  Q : ℕ → Src → ℝ

/-- Residual of the score after projection on the first `i` functions. -/
def rrs (ν : Measure ℝ) (i : ℕ) (s : Rst) (x : Src) : ℝ := s.Φ x - ∑ j ∈ Finset.range i, (∫ y, s.Φ y * s.Q j y ∂(rwm ν)) * s.Q j x
/-- The orthonormal functions with the new one. -/
def rqs (ν : Measure ℝ) (i : ℕ) (s : Rst) : ℕ → Src → ℝ := Function.update s.Q i fun x => (√(∫ y, rrs ν i s y * rrs ν i s y ∂(rwm ν)))⁻¹ * rrs ν i s x
def rds (ν : Measure ℝ) (s : Rst) : ℝ := ∫ x : Src, x.1 * s.Φ x ∂(rwm ν) - s.l * s.a
def rDs (ν : Measure ℝ) (r : ℝ) (i : ℕ) (s : Rst) : ℝ := √(rds ν s ^ 2 + r * ∑ j ∈ Finset.range (i + 1), (∫ y, s.Φ y * rqs ν i s j y ∂(rwm ν)) ^ 2)
def rgs (ν : Measure ℝ) (r : ℝ) (i : ℕ) (s : Rst) (k : ℕ) : ℝ := √r * (∫ y, s.Φ y * rqs ν i s k y ∂(rwm ν)) / rDs ν r i s

/-- One step. -/
def rstp (ν : Measure ℝ) (r : ℝ) (i : ℕ) (s : Rst) : Rst where
  a := rds ν s / rDs ν r i s
  l := ∫ x, phd ν (rds ν s / rDs ν r i s) (rds ν s / rDs ν r i s * x.1 + ∑ k ∈ Finset.range (i + 1), rgs ν r i s k * x.2 k) ∂(rwm ν)
  g := rgs ν r i s
  Φ := fun x => phs ν (rds ν s / rDs ν r i s) (rds ν s / rDs ν r i s * x.1 + ∑ k ∈ Finset.range (i + 1), rgs ν r i s k * x.2 k)
  Q := rqs ν i s

/-- **The scalar recursion.** -/
def rsq (ν : Measure ℝ) (r : ℝ) : ℕ → Rst
  | 0 => ⟨0, 0, fun _ => 0, fun _ => 1, fun _ _ => 0⟩
  | i + 1 => rstp ν r i (rsq ν r i)

def azz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : ℝ := (rsq ν r i).a
def lzz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : ℝ := (rsq ν r i).l
def gzz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : ℕ → ℝ := (rsq ν r i).g
def Phz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : Src → ℝ := (rsq ν r i).Φ
def Qzz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : Src → ℝ := (rsq ν r (i + 1)).Q i
def Dzz (ν : Measure ℝ) (r : ℝ) (i : ℕ) : ℝ := rDs ν r i (rsq ν r i)

theorem rsq_Q {i j : ℕ} (h : j < i) : (rsq ν r i).Q j = Qzz ν r j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [← ih h]
      change Function.update _ i _ j = _
      rw [Function.update_of_ne h.ne]
    · subst h; rfl

theorem rqs_eq {i j : ℕ} (h : j ≤ i) : rqs ν i (rsq ν r i) j = Qzz ν r j := rsq_Q (ν := ν) (r := r) (Nat.lt_succ_of_le h)

/-- The residual in terms of the sequences. -/
def Rzz (ν : Measure ℝ) (r : ℝ) (i : ℕ) (x : Src) : ℝ := Phz ν r i x - ∑ j ∈ Finset.range i, cq ν (Phz ν r) (Qzz ν r) i j * Qzz ν r j x

theorem rrs_eq (i : ℕ) : rrs ν i (rsq ν r i) = Rzz ν r i := funext fun x => by
  unfold rrs Rzz
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [rsq_Q (Finset.mem_range.mp hj)]; rfl

theorem Qzz_eq (i : ℕ) (x : Src) : Qzz ν r i x = (√(∫ y, Rzz ν r i y * Rzz ν r i y ∂(rwm ν)))⁻¹ * Rzz ν r i x := by
  rw [← rqs_eq le_rfl, rqs, Function.update_self, rrs_eq]

theorem Dzz_eq (i : ℕ) : Dzz ν r i = √((∫ x : Src, x.1 * Phz ν r i x ∂(rwm ν) - lzz ν r i * azz ν r i) ^ 2 + r * ∑ j ∈ Finset.range (i + 1), cq ν (Phz ν r) (Qzz ν r) i j ^ 2) := by
  unfold Dzz rDs
  congr 3
  exact Finset.sum_congr rfl fun j hj => by rw [rqs_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; rfl

theorem azz_succ (i : ℕ) : azz ν r (i + 1) = (∫ x : Src, x.1 * Phz ν r i x ∂(rwm ν) - lzz ν r i * azz ν r i) / Dzz ν r i := rfl
theorem gzz_succ {i k : ℕ} (h : k ≤ i) : gzz ν r (i + 1) k = √r * cq ν (Phz ν r) (Qzz ν r) i k / Dzz ν r i := by
  change √r * (∫ y, (rsq ν r i).Φ y * rqs ν i (rsq ν r i) k y ∂(rwm ν)) / _ = _
  rw [rqs_eq h]; rfl
theorem Phz_succ (i : ℕ) : Phz ν r (i + 1) = fun x => phs ν (azz ν r (i + 1)) (Bfi (azz ν r) (gzz ν r) (i + 1) x) := rfl
theorem lzz_succ (i : ℕ) : lzz ν r (i + 1) = ∫ x, phd ν (azz ν r (i + 1)) (Bfi (azz ν r) (gzz ν r) (i + 1) x) ∂(rwm ν) := rfl
theorem Phz_zero : Phz ν r 0 = fun _ => 1 := rfl
theorem lzz_zero : lzz ν r 0 = 0 := rfl
theorem azz_zero : azz ν r 0 = 0 := rfl
end Full
