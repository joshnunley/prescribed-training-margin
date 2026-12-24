import Full.Fb5
/-! **Orthonormalization of the scores** in the space of square integrable functions. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}

/-- What is known about the score and the orthonormal function with index `i`. -/
structure Gsl (ν : Measure ℝ) (Φ Q : ℕ → Src → ℝ) (i : ℕ) : Prop where
  mΦ : Measurable (Φ i)
  LΦ : MemLp (Φ i) 2 (rwm ν)
  uΦ : ∀ k, i ≤ k → ∀ x z, Φ i (upS k x z) = Φ i x
  mQ : Measurable (Q i)
  LQ : MemLp (Q i) 2 (rwm ν)
  uQ : ∀ k, i ≤ k → ∀ x z, Q i (upS k x z) = Q i x
  on : ∀ m < i, ∫ x, Q i x * Q m x ∂(rwm ν) = 0
  nq : ∫ x, Q i x * Q i x ∂(rwm ν) = 1
  cp : 0 < cq ν Φ Q i i
  ex : ∀ x, Φ i x = ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * Q j x
  pr : ∫ x, Φ i x * Φ i x ∂(rwm ν) = ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j ^ 2

/-- Integral of a finite combination against a function. -/
theorem int_lin2 {F : Src → ℝ} (hF : MemLp F 2 (rwm ν)) (s : Finset ℕ) (c : ℕ → ℝ) {G : ℕ → Src → ℝ} (hG : ∀ j ∈ s, MemLp (G j) 2 (rwm ν)) :
    ∫ x, (∑ j ∈ s, c j * G j x) * F x ∂(rwm ν) = ∑ j ∈ s, c j * ∫ x, G j x * F x ∂(rwm ν) := by
  have e (x : Src) : (∑ j ∈ s, c j * G j x) * F x = ∑ j ∈ s, c j * (G j x * F x) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  have i1 (j : ℕ) (hj : j ∈ s) : Integrable (fun x : Src => c j * (G j x * F x)) (rwm ν) := ((hG j hj).integrable_mul hF).const_mul (c j)
  rw [integral_finsetSum _ i1]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

variable {Φ Q : ℕ → Src → ℝ} {i : ℕ}

theorem Gsl.step (H : ∀ m < i, Gsl ν Φ Q m) (mΦ : Measurable (Φ i)) (LΦ : MemLp (Φ i) 2 (rwm ν)) (uΦ : ∀ k, i ≤ k → ∀ x z, Φ i (upS k x z) = Φ i x) {R : Src → ℝ}
    (hR : ∀ x, R x = Φ i x - ∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) (hQ : ∀ x, Q i x = (√(∫ y, R y * R y ∂(rwm ν)))⁻¹ * R x) (hp : 0 < ∫ y, R y * R y ∂(rwm ν)) : Gsl ν Φ Q i := by
  have hR' : R = fun x => Φ i x - ∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x := funext hR
  have lt (j : ℕ) (hj : j ∈ Finset.range i) : j < i := Finset.mem_range.mp hj
  have mR : Measurable R := by
    rw [hR']; exact mΦ.sub (Finset.measurable_fun_sum _ fun j hj => ((H j (lt j hj)).mQ).const_mul _)
  have LS : MemLp (fun x => ∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) 2 (rwm ν) := memLp_finsetSum _ fun j hj => (H j (lt j hj)).LQ.const_mul _
  have LR : MemLp R 2 (rwm ν) := by rw [hR']; exact LΦ.sub LS
  have uR (k : ℕ) (hk : i ≤ k) (x : Src) (z : ℝ) : R (upS k x z) = R x := by
    rw [hR, hR, uΦ k hk]; congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [(H j (lt j hj)).uQ k ((lt j hj).le.trans hk)]
  set n := √(∫ y, R y * R y ∂(rwm ν)) with hn
  have n0 : 0 < n := Real.sqrt_pos.mpr hp
  have nn : n * n = ∫ y, R y * R y ∂(rwm ν) := Real.mul_self_sqrt hp.le
  have hQ' : Q i = fun x => n⁻¹ * R x := funext hQ
  have onq (j m : ℕ) (hj : j < i) (hm : m < i) : ∫ x, Q j x * Q m x ∂(rwm ν) = if j = m then 1 else 0 := by
    rcases lt_trichotomy j m with h | h | h
    · rw [if_neg h.ne, ← (H m hm).on j h]; exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    · subst h; rw [if_pos rfl]; exact (H j hj).nq
    · rw [if_neg h.ne']; exact (H j hj).on m h
  have RQ (m : ℕ) (hm : m < i) : ∫ x, R x * Q m x ∂(rwm ν) = 0 := by
    have Lm := (H m hm).LQ
    have e (x : Src) : R x * Q m x = Φ i x * Q m x - (∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) * Q m x := by rw [hR]; ring
    simp only [e]
    have i1 : Integrable (fun x : Src => Φ i x * Q m x) (rwm ν) := LΦ.integrable_mul Lm
    have i2 : Integrable (fun x : Src => (∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) * Q m x) (rwm ν) := LS.integrable_mul Lm
    rw [integral_sub i1 i2, int_lin2 Lm _ _ fun j hj => (H j (lt j hj)).LQ, Finset.sum_congr rfl fun j hj => by rw [onq j m (lt j hj) hm]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hm, if_true]
    exact sub_self _
  have cii : cq ν Φ Q i i = n := by
    have e (x : Src) : Φ i x * Q i x = n⁻¹ * (R x * R x + (∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) * R x) := by rw [hQ x, hR]; ring
    unfold cq
    simp only [e]
    have i1 : Integrable (fun x : Src => R x * R x) (rwm ν) := LR.integrable_mul LR
    have i2 : Integrable (fun x : Src => (∑ j ∈ Finset.range i, cq ν Φ Q i j * Q j x) * R x) (rwm ν) := LS.integrable_mul LR
    rw [integral_const_mul, integral_add i1 i2, int_lin2 LR _ _ fun j hj => (H j (lt j hj)).LQ, Finset.sum_eq_zero, add_zero, ← nn, inv_mul_cancel_left₀ n0.ne']
    intro j hj
    have : ∫ x, Q j x * R x ∂(rwm ν) = 0 := by rw [← RQ j (lt j hj)]; exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [this, mul_zero]
  have LQ : MemLp (Q i) 2 (rwm ν) := by rw [hQ']; exact LR.const_mul _
  have ex (x : Src) : Φ i x = ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * Q j x := by
    rw [Finset.sum_range_succ, cii, hQ', mul_inv_cancel_left₀ n0.ne', hR]; ring
  have LA (j : ℕ) (hj : j ∈ Finset.range (i + 1)) : MemLp (Q j) 2 (rwm ν) := by
    rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).lt_or_eq with h | h
    · exact (H j h).LQ
    · subst h; exact LQ
  refine ⟨mΦ, LΦ, uΦ, by rw [hQ']; exact mR.const_mul _, LQ, fun k hk x z => by rw [hQ']; simp only [uR k hk], fun m hm => ?_, ?_, cii ▸ n0, ex, ?_⟩
  · have e (x : Src) : Q i x * Q m x = n⁻¹ * (R x * Q m x) := by rw [hQ']; ring
    simp only [e]
    rw [integral_const_mul, RQ m hm, mul_zero]
  · have e (x : Src) : Q i x * Q i x = (n * n)⁻¹ * (R x * R x) := by rw [hQ', mul_inv]; ring
    simp only [e]
    rw [integral_const_mul, ← nn, inv_mul_cancel₀ (mul_pos n0 n0).ne']
  · have e (x : Src) : Φ i x * Φ i x = (∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * Q j x) * Φ i x := by rw [← ex]
    simp only [e]
    rw [int_lin2 LΦ _ _ LA]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
end Full
