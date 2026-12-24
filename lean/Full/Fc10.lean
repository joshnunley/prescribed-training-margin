import Full.Fc9
/-! **Consistency of the fit**: the fitted mixture converges in the distance `Δ` to the law of `c G` when the values are close to `B`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r C : ℝ}

/-- Averages of a fitted function in probability. -/
theorem avg_cmp {p : ℕ} {ψ : ℝ → ℝ} (p1 : p ≠ 0) (hp : ∀ a b : ℝ, |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p)) (cψ : Continuous ψ) (C0 : 0 < C) (gψ : ∀ x, |ψ x| ^ p ≤ C * (1 + x ^ 2)) {B : Src → ℝ} (mB : Measurable B) (iB : Integrable (fun x => B x ^ 2) (rwm ν))
    {ψh : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → ℝ → ℝ} (hψ : ∀ K ε : ℝ, 0 < ε → ∃ A : ∀ k : ℕ × ℕ, Set (Lz (Ed k.1) k.2), Sm (Rg r) (lP ν) A ∧ ∀ k ω, ω ∉ A k → (∀ x, |x| ≤ K → |ψh k ω x - ψ x| ≤ ε) ∧ ∀ x, |ψh k ω x| ^ p ≤ C * (1 + x ^ 2))
    {y : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.2} (hy : TP (Rg r) (lP ν) (fun k ω => (∑ j, (y k ω j - B (ω.1 j)) ^ 2) / k.2) 0) :
    TP (Rg r) (lP ν) (fun k ω => (∑ j, |ψh k ω (y k ω j) - ψ (B (ω.1 j))| ^ p) / k.2) 0 := by
  intro e he
  have e5 : 0 < e / 5 := by positivity
  obtain ⟨K, K1, iK, hK⟩ := tail_cz mB iB (show 0 < e / 5 / (6 * C) by positivity)
  obtain ⟨ε, ε0, A, A0, h⟩ := pt_cmp p1 hp cψ C0 gψ K1 e5
  obtain ⟨S, hS, hS'⟩ := hψ K ε ε0
  have l1 := lln_src (r := r) ((tcz_meas K).comp mB) iK
  have h1 := l1.near (show 0 < e / 5 / (6 * C) by positivity)
  have h2 := hy.near (show 0 < e / 5 / A by positivity)
  refine ((hS.union h1).union h2).mono (Rg.pos.mono fun k hk ω hω => ?_)
  by_contra hc
  simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  obtain ⟨u1, u2⟩ := hS' k ω c1
  have H := h (ψh k ω) u1 u2
  have s0 : 0 ≤ (∑ j, |ψh k ω (y k ω j) - ψ (B (ω.1 j))| ^ p) / k.2 := div_nonneg (Finset.sum_nonneg fun j _ => by positivity) hk.le
  have hω' : e ≤ (∑ j, |ψh k ω (y k ω j) - ψ (B (ω.1 j))| ^ p) / k.2 := by
    have : e ≤ |(∑ j, |ψh k ω (y k ω j) - ψ (B (ω.1 j))| ^ p) / k.2 - 0| := hω
    rwa [sub_zero, abs_of_nonneg s0] at this
  have b1 : (∑ j, |ψh k ω (y k ω j) - ψ (B (ω.1 j))| ^ p) / k.2 ≤ e / 5 + A * ((∑ j, (y k ω j - B (ω.1 j)) ^ 2) / k.2) + 6 * C * avr (fun x => tcz K (B x)) ω.1 := by
    have a := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => H (y k ω j) (B (ω.1 j))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
    rw [avr, div_le_iff₀ hk]
    refine a.trans_eq ?_
    field_simp
  rw [sub_zero] at c3
  have c4 : A * ((∑ j, (y k ω j - B (ω.1 j)) ^ 2) / k.2) < e / 5 := by
    have := (le_abs_self _).trans_lt c3
    rwa [lt_div_iff₀ A0, mul_comm] at this
  have c5 : 6 * C * avr (fun x => tcz K (B x)) ω.1 < 2 * (e / 5) := by
    have a1 : avr (fun x => tcz K (B x)) ω.1 < 2 * (e / 5 / (6 * C)) := by
      have := (abs_lt.mp c2).2
      have e1 : avr (tcz K ∘ B) ω.1 = avr (fun x => tcz K (B x)) ω.1 := rfl
      rw [e1] at this
      have e2 : ∫ x, (tcz K ∘ B) x ∂(rwm ν) = ∫ x, tcz K (B x) ∂(rwm ν) := rfl
      rw [e2] at this
      linarith
    have := mul_lt_mul_of_pos_left a1 (show 0 < 6 * C by positivity)
    refine this.trans_eq ?_
    field_simp
  linarith

theorem sqn_near {n : ℕ} (y : Ed n) (b : Fin n → ℝ) : (∑ j, (y j - b j) ^ 2) / n = ‖(√(n:ℝ))⁻¹ • y - (√(n:ℝ))⁻¹ • cvc b‖ ^ 2 := by
  rw [← smul_sub, norm_smul, mul_pow, EuclideanSpace.real_norm_sq_eq, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), inv_mul_eq_div]
  rfl

theorem gmn_pos {n : ℕ} (hn : 0 < n) : 0 < gmn n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
theorem gmn_lim : Tendsto gmn atTop atTop := tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)

theorem clq_near {n : ℕ} {s q : ℝ} (h1 : 1 / (n:ℝ) ≤ s) (h2 : s ≤ 1) : |clq n q - s| ≤ |q - s| := by
  unfold clq
  have a : |min q 1 - s| ≤ |q - s| := by
    conv_lhs => rw [show s = min s 1 from (min_eq_left h2).symm]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have b : |max (1 / (n:ℝ)) (min q 1) - s| ≤ |min q 1 - s| := by
    conv_lhs => rw [show s = max (1 / (n:ℝ)) s from (max_eq_right h1).symm]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  exact b.trans a

theorem clq_pos {n : ℕ} (hn : 0 < n) (q : ℝ) : 0 < clq n q := lt_max_of_lt_left (one_div_pos.mpr (Nat.cast_pos.mpr hn))

/-- Sampling error in probability. -/
theorem emt_tp {B : Src → ℝ} (mB : Measurable B) : TP (Rg r) (lP ν) (fun _ ω => ‖Lf (emt fun i => B (ω.1 i)) - Lf (mft ((rwm ν).map B) 0)‖ ^ 2) 0 := by
  have pB := Measure.isProbabilityMeasure_map (μ := rwm ν) mB.aemeasurable
  intro ε hε
  refine Sm.of_le fun δ hδ => ?_
  filter_upwards [Rg.pos (l := r), (Rg.rows (l := r)).eventually_ge_atTop (2 / (ε * δ))] with k hk hk2
  have hn : 0 < k.2 := Nat.cast_pos.mp hk
  set X : (Fin k.2 → Src) → ℝ := fun ω => ‖Lf (emt fun i => B (ω i)) - Lf (mft ((rwm ν).map B) 0)‖ ^ 2 with hX
  have h := emt_smp (μ := rwm ν) mB hn
  have X0 (ω : Fin k.2 → Src) : 0 ≤ X ω := sq_nonneg _
  have iX : Integrable X (Measure.pi fun _ : Fin k.2 => rwm ν) := emt_smp_int mB _
  have mk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall X0) iX ε
  have b1 : (Measure.pi fun _ : Fin k.2 => rwm ν).real {ω | ε ≤ X ω} ≤ δ := by
    have a1 : ε * (Measure.pi fun _ : Fin k.2 => rwm ν).real {ω | ε ≤ X ω} ≤ 2 / k.2 := mk.trans h
    have a2 : 2 / (k.2:ℝ) ≤ ε * δ := by
      rw [div_le_iff₀ (by positivity)] at hk2
      rw [div_le_iff₀ hk]; linarith
    exact le_of_mul_le_mul_left (a1.trans a2) hε
  have fs : MeasurePreserving (fun ω : Lz (Ed k.1) k.2 => ω.1) (lP ν k) (Measure.pi fun _ : Fin k.2 => rwm ν) := measurePreserving_fst
  have e : {ω : Lz (Ed k.1) k.2 | ε ≤ |‖Lf (emt fun i => B (ω.1 i)) - Lf (mft ((rwm ν).map B) 0)‖ ^ 2 - 0|} = (fun ω : Lz (Ed k.1) k.2 => ω.1) ⁻¹' {ω | ε ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, sub_zero, abs_of_nonneg (sq_nonneg ‖Lf (emt fun i => B (ω.1 i)) - Lf (mft ((rwm ν).map B) 0)‖), hX]
  rw [e, fs.measure_preimage (nullMeasurableSet_le aemeasurable_const iX.aemeasurable), ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal b1
end Full
