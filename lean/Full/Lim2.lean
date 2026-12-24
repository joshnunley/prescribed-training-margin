import Full.Lim1
/-! Averages over the rows at vectors close to the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ψ : S → ℝ → ℝ} {K L : ℝ}

theorem av_meas (mψ : Measurable (Function.uncurry ψ)) : Measurable fun q : Dt S E n × E => av ψ q.1 q.2 := by
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact mψ.comp (g := Function.uncurry ψ) (f := fun q : Dt S E n × E => ((q.1.1 i).1, ⟪(q.1.1 i).2, q.2⟫)) (Measurable.prodMk (by fun_prop) (Measurable.inner (by fun_prop) (by fun_prop)))

theorem av_diff (ω : Dt S E n) (v v' : E) : |av ψ ω v - av ψ ω v'| ≤ (∑ i, |ψ (ω.1 i).1 ⟪(ω.1 i).2, v⟫ - ψ (ω.1 i).1 ⟪(ω.1 i).2, v'⟫|) / n := by
  rw [av, av, ← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)

/-- Sum of the margins along a vector. -/
theorem sum_lin (ω : Dt S E n) (v : E) : ∑ i, |⟪(ω.1 i).2, v⟫| ≤ √n * (‖dx ω‖ * ‖v‖) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) fun i => |⟪(ω.1 i).2, v⟫|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (rm_sum (fun i => (ω.1 i).2) v) (Nat.cast_nonneg n))
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow]; exact h2

/-- Lipschitz test functions. -/
theorem dev_bl (hn : 0 < n) (hψ : ∀ m, BL (ψ m) K L) (hL : 0 ≤ L) (ω : Dt S E n) (v v' : E) {η : ℝ} (hη : 0 < η) :
    |av ψ ω v - av ψ ω v'| ≤ L / 2 * (η * (‖dx ω‖ ^ 2 / n) + ‖v - v'‖ ^ 2 / η) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (av_diff ω v v').trans ?_
  have h1 : ∑ i, |ψ (ω.1 i).1 ⟪(ω.1 i).2, v⟫ - ψ (ω.1 i).1 ⟪(ω.1 i).2, v'⟫| ≤ L * (√n * (‖dx ω‖ * ‖v - v'‖)) := by
    refine (Finset.sum_le_sum fun i _ => (hψ (ω.1 i).1).lip _ _).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hL
    simp_rw [← inner_sub_right]
    exact sum_lin ω (v - v')
  rw [div_le_iff₀ n0]
  refine h1.trans ?_
  have s2 := Real.sq_sqrt n0.le
  have s0 := Real.sqrt_pos.mpr n0
  have h2 : √n * (‖dx ω‖ * ‖v - v'‖) ≤ 1 / 2 * (η * (‖dx ω‖ ^ 2 / n) + ‖v - v'‖ ^ 2 / η) * n := by
    have h3 := sq_nonneg (η * ‖dx ω‖ - √n * ‖v - v'‖)
    have h4 : 1 / 2 * (η * (‖dx ω‖ ^ 2 / n) + ‖v - v'‖ ^ 2 / η) * n = (η ^ 2 * ‖dx ω‖ ^ 2 + √n ^ 2 * ‖v - v'‖ ^ 2) / (2 * η) := by rw [s2]; field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ L * (1 / 2 * (η * (‖dx ω‖ ^ 2 / n) + ‖v - v'‖ ^ 2 / η) * n) := mul_le_mul_of_nonneg_left h2 hL
    _ = _ := by ring

/-- Test functions with quadratic growth, at vectors in the unit ball. -/
theorem dev_qd (hn : 0 < n) (q : Qd ψ K L) (ω : Dt S E n) {v v' : E} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    |av ψ ω v - av ψ ω v'| ≤ L / 2 * (η * (3 + 6 * (‖dx ω‖ ^ 2 / n)) * (1 + ‖dx ω‖ ^ 2 / n) + ‖v - v'‖ ^ 2 / η) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine (av_diff ω v v').trans ?_
  set X := ‖dx ω‖ ^ 2 with hX
  have X0 : 0 ≤ X := sq_nonneg _
  have b1 (u : E) (hu : ‖u‖ ≤ 1) : ∑ i, ⟪(ω.1 i).2, u⟫ ^ 2 ≤ X := by
    refine (rm_sum (fun i => (ω.1 i).2) u).trans ?_
    have := pow_le_one₀ (n := 2) (norm_nonneg u) hu
    exact mul_le_of_le_one_right X0 this
  have h1 : ∑ i, |ψ (ω.1 i).1 ⟪(ω.1 i).2, v⟫ - ψ (ω.1 i).1 ⟪(ω.1 i).2, v'⟫| ≤ L * ∑ i, (1 + |⟪(ω.1 i).2, v⟫| + |⟪(ω.1 i).2, v'⟫|) * |⟪(ω.1 i).2, v - v'⟫| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := q.lip (ω.1 i).1 ⟪(ω.1 i).2, v⟫ ⟪(ω.1 i).2, v'⟫
    rwa [← inner_sub_right, mul_assoc] at this
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => 1 + |⟪(ω.1 i).2, v⟫| + |⟪(ω.1 i).2, v'⟫|) fun i => |⟪(ω.1 i).2, v - v'⟫|
  have h3 : ∑ i : Fin n, (1 + |⟪(ω.1 i).2, v⟫| + |⟪(ω.1 i).2, v'⟫|) ^ 2 ≤ 3 * n + 6 * X := by
    calc _ ≤ ∑ i : Fin n, (3 + 3 * ⟪(ω.1 i).2, v⟫ ^ 2 + 3 * ⟪(ω.1 i).2, v'⟫ ^ 2) := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs ⟪(ω.1 i).2, v⟫, ← sq_abs ⟪(ω.1 i).2, v'⟫]
          nlinarith [sq_nonneg (1 - |⟪(ω.1 i).2, v⟫|), sq_nonneg (1 - |⟪(ω.1 i).2, v'⟫|), sq_nonneg (|⟪(ω.1 i).2, v⟫| - |⟪(ω.1 i).2, v'⟫|)]
      _ = 3 * n + 3 * ∑ i, ⟪(ω.1 i).2, v⟫ ^ 2 + 3 * ∑ i, ⟪(ω.1 i).2, v'⟫ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]; simp [mul_comm]
      _ ≤ _ := by linarith [b1 v hv, b1 v' hv']
  have h4 : ∑ i, |⟪(ω.1 i).2, v - v'⟫| ^ 2 ≤ X * ‖v - v'‖ ^ 2 := by simp_rw [sq_abs]; exact rm_sum (fun i => (ω.1 i).2) (v - v')
  set P := ∑ i, (1 + |⟪(ω.1 i).2, v⟫| + |⟪(ω.1 i).2, v'⟫|) * |⟪(ω.1 i).2, v - v'⟫| with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun i _ => by positivity
  set D := ‖v - v'‖ with hD
  have h5 : P ^ 2 ≤ (3 * n + 6 * X) * (X * D ^ 2) := h2.trans (mul_le_mul h3 h4 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity))
  obtain ⟨x, hx⟩ : ∃ x, x = X / n := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have eX : X = x * n := by rw [hx]; field_simp
  rw [← hx]
  have h6 : P / n ≤ 1 / 2 * (η * (3 + 6 * x) * (1 + x) + D ^ 2 / η) := by
    have h7 : (P / n) ^ 2 ≤ (η * (3 + 6 * x) * (1 + x)) * (D ^ 2 / η) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      refine h5.trans ?_
      have : η * (3 + 6 * x) * (1 + x) * (D ^ 2 / η) * n ^ 2 = (3 * n + 6 * (x * n)) * ((x + 1) * n * D ^ 2) := by field_simp; ring
      rw [this, eX]
      have : x * n * D ^ 2 ≤ (x + 1) * n * D ^ 2 := by gcongr; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    set a := η * (3 + 6 * x) * (1 + x)
    set b := D ^ 2 / η
    have a0 : 0 ≤ a := by positivity
    have b0 : 0 ≤ b := by positivity
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (a - b)]
  calc _ ≤ L * P / n := div_le_div_of_nonneg_right h1 n0.le
    _ = L * (P / n) := by ring
    _ ≤ L * (1 / 2 * (η * (3 + 6 * x) * (1 + x) + D ^ 2 / η)) := mul_le_mul_of_nonneg_left h6 q.L0
    _ = _ := by ring
end

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {L b : ℝ} (hb : 0 < b)
include T hl hu hb

/-- **Averages at the auxiliary vector**, Lipschitz test functions. -/
theorem av_bl {ψ : S → ℝ → ℝ} {K M : ℝ} (hψ : ∀ m, BL (ψ m) K M) (mψ : Measurable (Function.uncurry ψ)) (hK : 0 ≤ K) (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => |av ψ q.1 q.2 - lm π h p fun m u => ψ m (rg h h1 p m u)|) ε := by
  obtain ⟨B, B0, hB⟩ := T.op_z ch hl 1
  set η := ε / (2 * (M + 1) * (B + 1)) with hη
  have η0 : 0 < η := by positivity
  filter_upwards [T.ma_z ch hl hu (bl_qd hψ hK hM mψ) (half_pos hε), hB, T.wz_small ch hl hu (L := L) hb (by positivity : 0 < ε * η / (2 * (M + 1))), Zg_ev hl] with z a1 a2 a3 g
  have n0 := g.n0
  have i1 := T.Pz_fst ch hl hu (L := L) hb g a1
  have i2 := T.Pz_fst ch hl hu (L := L) hb g a2
  simp only [mul_one, pow_one] at i2
  have i3 := ((i2.cmul (a := M / 2 * (η * (z.2.2.2 : ℝ)⁻¹)) (by positivity)).add (a3.cmul (a := M / 2 * η⁻¹) (by positivity))).add i1
  refine (i3.mono ?_ (Eventually.of_forall fun q => abs_nonneg _) (Eventually.of_forall fun q => ?_)).le ?_
  · exact ((av_meas mψ).sub_const _).abs.aestronglyMeasurable
  · have h1 := dev_bl (n := z.2.2.2) g.n1 hψ hM q.1 q.2 (mz ch z q.1) η0
    refine (abs_sub_le _ (av ψ q.1 (mz ch z q.1)) _).trans (add_le_add (h1.trans (le_of_eq ?_)) le_rfl)
    rw [wz]; field_simp
  · have e1 : M / 2 * (η * (z.2.2.2 : ℝ)⁻¹) * (B * z.2.2.2) = M * B * η / 2 := by field_simp
    have e2 : M / 2 * η⁻¹ * (ε * η / (2 * (M + 1))) = ε / 4 * (M / (M + 1)) := by field_simp; ring
    have e3 : M * B * η / 2 = ε / 4 * ((M / (M + 1)) * (B / (B + 1))) := by rw [hη]; field_simp; ring
    have m1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have m2 : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have m3 : (M / (M + 1)) * (B / (B + 1)) ≤ 1 := mul_le_one₀ m1 (by positivity) m2
    rw [e1, e2, e3]
    nlinarith

/-- **Averages at a vector of the unit ball close to the posterior mean**, test functions with quadratic growth. -/
theorem av_qd {ψ : S → ℝ → ℝ} {K M : ℝ} (q : Qd ψ K M) {V : ∀ z : ℝ × ℝ × (ℕ × ℕ), Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 → Ed z.2.2.1} (mV : ∀ᶠ z in Ft l, Measurable (V z))
    (hV : ∀ᶠ z in Ft l, ∀ q, ‖V z q‖ ≤ 1) (hd : ∀ ε > 0, ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => ‖V z q - mz ch z q.1‖ ^ 2) ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => |av ψ q.1 (V z q) - lm π h p fun m u => ψ m (rg h h1 p m u)|) ε := by
  obtain ⟨B, B0, hB⟩ := T.op_z ch hl 1
  obtain ⟨B', B0', hB'⟩ := T.op_z ch hl 2
  have M0 := q.L0
  set Q := 3 + 9 * B + 6 * B' with hQ
  have Q0 : 0 < Q := by positivity
  set η := ε / (2 * (M + 1) * Q) with hη
  have η0 : 0 < η := by positivity
  filter_upwards [T.ma_z ch hl hu q (half_pos hε), hB, hB', hd (ε * η / (2 * (M + 1))) (by positivity), Zg_ev hl, mV, hV] with z a1 a2 a2' a3 g m1 m2
  have n0 := g.n0
  have pr := T.Pz_prob ch hl hu (L := L) hb g
  have i1 := T.Pz_fst ch hl hu (L := L) hb g a1
  have i2 := T.Pz_fst ch hl hu (L := L) hb g a2
  have i2' := T.Pz_fst ch hl hu (L := L) hb g a2'
  simp only [mul_one, pow_one] at i2
  have i4 := (((Mb.const (μ := Pz h1 h2 p ch L b z) 3).add (i2.cmul (a := 9 * (z.2.2.2 : ℝ)⁻¹) (by positivity))).add (i2'.cmul (a := 6 * ((z.2.2.2 : ℝ)⁻¹) ^ 2) (by positivity))).cmul (a := M / 2 * η) (by positivity)
  have i3 := (i4.add (a3.cmul (a := M / 2 * η⁻¹) (by positivity))).add i1
  refine (i3.mono ?_ (Eventually.of_forall fun q => abs_nonneg _) (Eventually.of_forall fun x => ?_)).le ?_
  · have := (av_meas (n := z.2.2.2) q.meas).comp (measurable_fst.prodMk m1)
    exact (this.sub_const _).abs.aestronglyMeasurable
  · have h1 := dev_qd (n := z.2.2.2) g.n1 q x.1 (m2 x) (mz_le ch g x.1) η0
    refine (abs_sub_le _ (av ψ x.1 (mz ch z x.1)) _).trans (add_le_add (h1.trans (le_of_eq ?_)) le_rfl)
    field_simp; ring
  · have e1 : M / 2 * η * (3 + 9 * (z.2.2.2 : ℝ)⁻¹ * (B * z.2.2.2) + 6 * ((z.2.2.2 : ℝ)⁻¹) ^ 2 * (B' * (z.2.2.2 : ℝ) ^ 2)) = M * Q * η / 2 := by rw [hQ]; field_simp
    have e2 : M / 2 * η⁻¹ * (ε * η / (2 * (M + 1))) = ε / 4 * (M / (M + 1)) := by field_simp; ring
    have e3 : M * Q * η / 2 = ε / 4 * (M / (M + 1)) := by rw [hη]; field_simp; ring
    have m1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [e1, e2, e3]
    nlinarith

end Smo
end Full
