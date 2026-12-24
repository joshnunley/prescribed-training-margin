import Full.Fa10
/-! **State evolution**: the alignments of the iterates converge to the scalar recursion, for the iteration on the data. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}
variable {Φ Q : ℕ → Src → ℝ} {a l D : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {N i : ℕ}
variable {S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ} {v : ∀ k : ℕ × ℕ, Ed k.1}

/-- The rule `S` finds the score `φ` with derivative `φ'` from values near `B` when the variance estimate `(d / n) ‖b‖² / (n t²)` is near `σ2`. -/
def Srl (ν : Measure ℝ) (r : ℝ) (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (φ φ' : ℝ → ℝ) (B : Src → ℝ) (σ2 : ℝ) : Prop :=
  ∀ (b y : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.2) (t : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → ℝ), Nv (Rg r) (lP ν) (fun k ω => (√(k.2:ℝ))⁻¹ • y k ω) (io B) →
    TP (Rg r) (lP ν) (fun k ω => (k.1:ℝ) / k.2 * (‖b k ω‖ ^ 2 / k.2) / t k ω ^ 2) σ2 →
      Nv (Rg r) (lP ν) (fun k ω => (√(k.2:ℝ))⁻¹ • (S k (b k ω, t k ω, y k ω)).1) (io fun x => φ (B x)) ∧ TP (Rg r) (lP ν) (fun k ω => (S k (b k ω, t k ω, y k ω)).2) (∫ x, φ' (B x) ∂(rwm ν))

theorem bz_sq (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : ‖bz S v i k ω‖ * ‖bz S v i k ω‖ = ‖(Msz S v i k ω).2.1‖ ^ 2 / k.2 := by
  rw [bz, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_mul_mul_comm, inv_sq_n]; ring

namespace Slm
variable (H : Slm ν r Φ Q a l D g N)
include H

/-- **State evolution** for the iteration from fresh replies. -/
theorem evo (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (h0 : Φ 0 = fun _ => 1) (hl : l 0 = 0)
    (hS : ∀ i, i + 1 < N → ∃ φ φ' : ℝ → ℝ, Srl ν r S φ φ' (Bfi a g (i + 1)) (r * (∫ x, Φ i x * Φ i x ∂(rwm ν)) / D i ^ 2) ∧ (Φ (i + 1) = fun x => φ (Bfi a g (i + 1) x)) ∧ l (i + 1) = ∫ x, φ' (Bfi a g (i + 1) x) ∂(rwm ν)) :
    ∀ i < N, Hw ν r Q a g S v i ∧ Nv (Rg r) (lP ν) (bz S v i) (io (Φ i)) ∧ TP (Rg r) (lP ν) (fun k ω => (Msz S v i k ω).2.2) (l i) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j)⟩, ?_, ?_⟩
    · rw [H.a0]
      exact (TP.const 0).congr fun k ω => inner_zero_left _
    · rw [h0]; exact Nv.of_eq fun _ _ => rfl
    · rw [hl]; exact (TP.const 0).congr fun _ _ => rfl
  | succ i ih =>
    intro hi
    have hi' : i < N := by omega
    obtain ⟨W, hb, hL⟩ := ih hi'
    obtain ⟨hT, W'⟩ := H.step_w hv W hi' hb hL
    have hy := H.y_lim W' hi' hb hT
    obtain ⟨φ, φ', hs, e1, e2⟩ := hS i hi
    have dp := H.Dp i hi'
    have n1 := hb.norm (io_norm (H.mΦ i hi') (H.LΦ i hi'))
    have hvar : TP (Rg r) (lP ν) (fun k ω => (k.1:ℝ) / k.2 * (‖(Msz S v i k ω).2.1‖ ^ 2 / k.2) / ‖ttz S v i k ω‖ ^ 2) (r * (∫ x, Φ i x * Φ i x ∂(rwm ν)) / D i ^ 2) := by
      have c1 := ((TP.of_tendsto (P := lP ν) (Rg.ratio (l := r))).mul (n1.mul n1)).div (hT.mul hT) (mul_pos dp dp).ne'
      refine (c1.cast ?_).congr fun k ω => ?_
      · rw [Real.mul_self_sqrt (integral_nonneg fun x => mul_self_nonneg _), sq]
      · rw [bz_sq, sq ‖ttz S v i k ω‖]
    obtain ⟨r1, r2⟩ := hs (fun k ω => (Msz S v i k ω).2.1) (yz S v i) (fun k ω => ‖ttz S v i k ω‖) hy hvar
    refine ⟨W', ?_, ?_⟩
    · rw [e1]
      exact r1.congr (fun k ω => by rw [bz, Msz_succ]) fun _ _ => rfl
    · rw [e2]
      exact r2.congr fun k ω => by rw [Msz_succ]

/-- **State evolution** for the iteration on the sample, at a fixed direction `v`. -/
theorem data {f : ℝ → ℝ} (Df : Dns f) (hν : ν = mlw f) (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (mS : ∀ k, Measurable (S k)) (h0 : Φ 0 = fun _ => 1) (hl : l 0 = 0)
    (hS : ∀ i, i + 1 < N → ∃ φ φ' : ℝ → ℝ, Srl ν r S φ φ' (Bfi a g (i + 1)) (r * (∫ x, Φ i x * Φ i x ∂(rwm ν)) / D i ^ 2) ∧ (Φ (i + 1) = fun x => φ (Bfi a g (i + 1) x)) ∧ l (i + 1) = ∫ x, φ' (Bfi a g (i + 1) x) ∂(rwm ν))
    (hi : i < N) : TP (Rg r) (fun k : ℕ × ℕ => Measure.pi fun _ : Fin k.2 => rlw f (v k)) (fun k X => ⟪(mpi (S k) ((k.1:ℝ) / k.2) X (i + 1)).1, v k⟫) (a (i + 1)) := by
  obtain ⟨W, hb, hL⟩ := H.evo hv h0 hl hS i hi
  have w := (H.step_w hv W hi hb hL).2.w
  subst hν
  intro ε hε
  refine Tendsto.congr' ?_ (w ε hε)
  filter_upwards [hv] with k hk
  have mm := mpi_map (n := k.2) Df hk (mS k) ((k.1:ℝ) / k.2) (i + 1)
  have ms : MeasurableSet {s : Mp (Ed k.1) k.2 | ε ≤ |⟪s.1, v k⟫ - a (i + 1)|} := measurableSet_le measurable_const (by fun_prop)
  have m1 : Measurable fun ω : Lz (Ed k.1) k.2 => (lzs (S k) ((k.1:ℝ) / k.2) (v k) ω (i + 1)).1 := measurable_fst.comp (lzs_meas (mS k) _ (v k) (i + 1))
  have e := congrArg (fun m : Measure (Mp (Ed k.1) k.2) => m {s | ε ≤ |⟪s.1, v k⟫ - a (i + 1)|}) mm
  beta_reduce at e
  rw [Measure.map_apply (mpi_meas (mS k) _ (i + 1)) ms, Measure.map_apply m1 ms] at e
  exact e.symm
end Slm
end Full
