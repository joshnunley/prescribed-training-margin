import Full.Fc11
/-! **Consistency of the learned score** and the alignment of the iteration without any model input. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}

/-- **The learned score rule is consistent** for every alignment. -/
theorem Smx_cons (hν : MemLp (fun x : ℝ => x) 2 ν) : Scons ν r Smx := by
  intro c c0 c1 B mB hB b y t hy ht
  have pM := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have h0 : 0 < 1 - c ^ 2 := by nlinarith
  have h1 : 1 - c ^ 2 ≤ 1 := by nlinarith
  have B2 := Bsc_L2 hν c (1 - c ^ 2)
  have mBs := Bsc_meas hν c (1 - c ^ 2)
  have iB : Integrable (fun x => B x ^ 2) (rwm ν) := (hB (fun u => u ^ 2) (by fun_prop)).1.mpr B2.integrable_sq
  have hy' : TP (Rg r) (lP ν) (fun k ω => (∑ j, (y k ω j - B (ω.1 j)) ^ 2) / k.2) 0 := by
    have a := TP.mul hy hy
    rw [zero_mul] at a
    refine a.congr fun k ω => ?_
    rw [sqn_near (y k ω) fun j => B (ω.1 j), sq]; rfl
  obtain ⟨q1, q2⟩ := smx_tr hν h0 h1 mB (fun F mF => (hB F mF).2) hy' ht
  obtain ⟨C, C0, hC⟩ := fit_close (ν.map fun x => c * x) h0
  have w0 (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) := fww_wts (gmn k.2) (qhx k (b k ω, t k ω, y k ω)) (fun i => y k ω i) (gmn k.2 ^ 3)
  -- the fitted functions are close to the limit on compact sets, outside events of small probability
  have good (K ε : ℝ) (hε : 0 < ε) : ∃ A : ∀ k : ℕ × ℕ, Set (Lz (Ed k.1) k.2), Sm (Rg r) (lP ν) A ∧ ∀ k ω, ω ∉ A k →
      (∀ x, |x| ≤ K → |fsv (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) x - phs ν c x| ≤ ε ∧ |fsg (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) x - phd ν c x| ≤ ε) ∧
      ∀ x, |fsv (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) x| ^ 2 ≤ C * (1 + x ^ 2) ∧ |fsg (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) x| ≤ C * (1 + x ^ 2) := by
    obtain ⟨δ, δ0, hδ⟩ := hC K ε hε
    have e2 := (q2.mul q2)
    rw [zero_mul] at e2
    refine ⟨_, (q1.near δ0).union (e2.near δ0), fun k ω hω => ?_⟩
    simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not] at hω
    obtain ⟨o1, o2⟩ := hω
    have pw : IsProbabilityMeasure (mixw (gmn k.2) (whx k (b k ω, t k ω, y k ω))) := mixw_prob (w0 k ω).1 (w0 k ω).2
    rw [sub_zero, ← sq] at o2
    have h := hδ _ pw _ o1.le ((le_abs_self _).trans o2.le)
    have E (x : ℝ) := fsv_eq (w := whx k (b k ω, t k ω, y k ω)) (w0 k ω).1 (qhx k (b k ω, t k ω, y k ω)) x
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [(E x).1, (E x).2]; exact h.1 x hx
    · rw [(E x).1, (E x).2]; exact h.2 x
  have gr := (hC 0 1 one_pos)
  obtain ⟨δ, δ0, hδ⟩ := gr
  have gψ := (hδ _ pM (1 - c ^ 2) (by simpa using δ0.le) (by simpa using δ0.le)).2
  have cs : Continuous (phs ν c) := msc_cont h0
  have cd : Continuous (phd ν c) := msd_cont h0
  have T1 := avg_cmp (p := 2) two_ne_zero (fun a b => by simp only [sq_abs]; nlinarith [sq_nonneg (a + b)]) cs C0 (fun x => (gψ x).1) mB iB
    (fun K ε hε => by
      obtain ⟨A, hA, h⟩ := good K ε hε
      exact ⟨A, hA, fun k ω hω => ⟨fun x hx => ((h k ω hω).1 x hx).1, fun x => ((h k ω hω).2 x).1⟩⟩) hy'
  have T2 := avg_cmp (p := 1) one_ne_zero (fun a b => by simp only [pow_one]; have := abs_sub a b; linarith [abs_nonneg a, abs_nonneg b]) cd C0 (fun x => by rw [pow_one]; exact (gψ x).2) mB iB
    (fun K ε hε => by
      obtain ⟨A, hA, h⟩ := good K ε hε
      exact ⟨A, hA, fun k ω hω => ⟨fun x hx => ((h k ω hω).1 x hx).2, fun x => by rw [pow_one]; exact ((h k ω hω).2 x).2⟩⟩) hy'
  constructor
  · have a := T1.sqrt
    rw [Real.sqrt_zero] at a
    refine TP.congr a fun k ω => ?_
    simp only [sq_abs]
    have e := sqn_near (Smx k (b k ω, t k ω, y k ω)).1 fun j => phs ν c (B (ω.1 j))
    have e' : (∑ j, (fsv (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) (y k ω j) - phs ν c (B (ω.1 j))) ^ 2) / (k.2:ℝ) = (∑ j, ((Smx k (b k ω, t k ω, y k ω)).1 j - phs ν c (B (ω.1 j))) ^ 2) / k.2 := rfl
    rw [e', e, Real.sqrt_sq (norm_nonneg _)]; rfl
  · have id : Integrable (fun x => phd ν c (B x)) (rwm ν) := (hB (phd ν c) cd.measurable).1.mpr (msd_L1 h0 mBs B2)
    have l := lln_src (r := r) (cd.measurable.comp mB) id
    have d : TP (Rg r) (lP ν) (fun k ω => (Smx k (b k ω, t k ω, y k ω)).2 - avr (fun x => phd ν c (B x)) ω.1) 0 := by
      refine T2.le fun k ω => ?_
      rw [sub_zero]
      have e' : (Smx k (b k ω, t k ω, y k ω)).2 - avr (fun x => phd ν c (B x)) ω.1 = (∑ j, (fsg (gmn k.2) (whx k (b k ω, t k ω, y k ω)) (qhx k (b k ω, t k ω, y k ω)) (y k ω j) - phd ν c (B (ω.1 j)))) / k.2 := by
        rw [Finset.sum_sub_distrib, sub_div]; rfl
      rw [e', abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.2)]
      simp only [pow_one]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    have s := d.add l
    rw [zero_add] at s
    exact s.congr fun k ω => (sub_add_cancel _ _).symm

/-- **Alignment of the learned iteration** with the true direction. -/
theorem learn_align {f : ℝ → ℝ} [IsProbabilityMeasure (mlw f)] {P : ℝ} (H : Esy (mlw f) r P) (D : Dns f) {v : ∀ k : ℕ × ℕ, Ed k.1} (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (i : ℕ) (hP : ∀ m < i, azz (mlw f) r (m + 1) < P) :
    TP (Rg r) (fun k : ℕ × ℕ => Measure.pi fun _ : Fin k.2 => rlw f (v k)) (fun k X => ⟪(mpi (Smx k) ((k.1:ℝ) / k.2) X (i + 1)).1, v k⟫) (azz (mlw f) r (i + 1)) :=
  H.align D Smx_meas (Smx_cons H.L2) hv i hP
end Full
