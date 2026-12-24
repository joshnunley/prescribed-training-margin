import Full.Emp
/-! Laws of large numbers for the marks and fitted values of all rows. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ} {ψ : S → ℝ → ℝ} {K L : ℝ}

theorem bl_qd (hψ : ∀ m, BL (ψ m) K L) (hK : 0 ≤ K) (hL : 0 ≤ L) (mψ : Measurable (Function.uncurry ψ)) : Qd ψ K L :=
  ⟨hK, hL, fun m => (hψ m).bd 0, fun m u w => ((hψ m).lip u w).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hL (by linarith [abs_nonneg u, abs_nonneg w])) (abs_nonneg _)), mψ⟩

/-- **Two rows** are nearly independent. -/
theorem Smo.emp_two (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) (hψ : ∀ m, BL (ψ m) K L) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (mψ : Measurable (Function.uncurry ψ)) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E) (_ : Sph ρ) (n : ℕ) (t : ℝ≥0) (j : Fin (n + 2)) (i : Fin (n + 1)),
      ∫ ω, (mw ch ρ (n + 2) t ψ (j.succAbove i) ω - lm π h p fun m u => ψ m (rg h h1 p m u)) *
        (mw ch ρ (n + 2) t ψ j ω - lm π h p fun m u => ψ m (rg h h1 p m u)) ∂(dl ch ρ (n + 2) t) ≤ ε + A * (ov ch ρ n t p + ov ch ρ (n + 1) t p) := by
  set l := lm π h p fun m u => ψ m (rg h h1 p m u) with hl
  set B := K + |l| with hB
  have B0 : 0 ≤ B := by positivity
  set δ := ε / (4 * (B * L + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have hδ1 : B * L * δ ≤ ε / 4 := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg B0 hL]
  obtain ⟨A1, hA1, H1⟩ := T.emp_inc ch h0 hp (by positivity : 0 < δ * (ε / (B * L + 1)))
  have hε1 : B * L * (δ * (ε / (B * L + 1)) / (4 * δ)) ≤ ε / 4 := by
    have : B * L * (δ * (ε / (B * L + 1)) / (4 * δ)) = ε / 4 * (B * L / (B * L + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨A2, hA2, H2⟩ := T.emp_one ch h0 hp (bl_qd hψ hK hL mψ) (by positivity : 0 < ε / (4 * (B + 1)))
  have hε2 : B * (ε / (4 * (B + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨B * L * (A1 / (4 * δ)) + B * A2, by positivity, fun E _ _ _ _ _ ρ hρ n t j i => ?_⟩
  have := dl_prob ch (n + 1) t hρ
  have := dl_prob ch (n + 2) t hρ
  have := rk_prob ch (n + 1) t hρ
  have mp := ins_law ch (n + 1) t hρ j
  obtain ⟨c1, c2⟩ := H1 E ρ hρ n t j i
  have bd (k) (i : Fin k) (ω : Dt S E k) : |mw ch ρ k t ψ i ω - l| ≤ B := (abs_sub _ _).trans (add_le_add ((hψ _).bd _) le_rfl)
  have mM (k) (i : Fin k) : Measurable fun ω => mw ch ρ k t ψ i ω - l := (mw_meas ch _ t hρ mψ i).sub_const l
  set P := dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t with hP
  set a : Dt S E (n + 1) × (S × E) → ℝ := fun q => mw ch ρ (n + 2) t ψ (j.succAbove i) (ins j q) - l with ha
  set a' : Dt S E (n + 1) × (S × E) → ℝ := fun q => mw ch ρ (n + 1) t ψ i q.1 - l with ha'
  set b : Dt S E (n + 1) × (S × E) → ℝ := fun q => mw ch ρ (n + 2) t ψ j (ins j q) - l with hb
  have ma : Measurable a := (mM _ _).comp mp.measurable
  have mb : Measurable b := (mM _ _).comp mp.measurable
  have ma' : Measurable a' := (mM _ _).comp measurable_fst
  have ib {f g : Dt S E (n + 1) × (S × E) → ℝ} (mf : Measurable f) (mg : Measurable g) (hf : ∀ q, |f q| ≤ B) (hg : ∀ q, |g q| ≤ B) : Integrable (fun q => f q * g q) P :=
    Integrable.of_bound (mf.mul mg).aestronglyMeasurable (B * B) (Eventually.of_forall fun q => by
      rw [norm_mul]; exact mul_le_mul (hf q) (hg q) (norm_nonneg _) B0)
  have i1 := ib ma mb (fun q => bd _ _ _) fun q => bd _ _ _
  have i2 := ib ma' mb (fun q => bd _ _ _) fun q => bd _ _ _
  have e1 : ∫ ω, (mw ch ρ (n + 2) t ψ (j.succAbove i) ω - l) * (mw ch ρ (n + 2) t ψ j ω - l) ∂(dl ch ρ (n + 2) t) = ∫ q, a q * b q ∂P := by
    have mm : Measurable fun ω => (mw ch ρ (n + 2) t ψ (j.succAbove i) ω - l) * (mw ch ρ (n + 2) t ψ j ω - l) := (mM _ _).mul (mM _ _)
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mm.aestronglyMeasurable]
  -- first part: the fitted value of the other row hardly moves
  have s1 : ∫ q, a q * b q ∂P - ∫ q, a' q * b q ∂P ≤ B * L * (δ + (δ * (ε / (B * L + 1)) + A1 * (ov ch ρ n t p + ov ch ρ (n + 1) t p)) / (4 * δ)) := by
    rw [← integral_sub i1 i2]
    have pt (q) : ‖a q * b q - a' q * b q‖ ≤ B * L * (δ + (fw ch ρ (n + 2) t (j.succAbove i) (ins j q) - fw ch ρ (n + 1) t i q.1) ^ 2 / (4 * δ)) := by
      rw [← sub_mul, norm_mul, mul_comm, mul_assoc]
      refine mul_le_mul (bd _ _ _) ?_ (norm_nonneg _) B0
      have : a q - a' q = ψ (q.1.1 i).1 (fw ch ρ (n + 2) t (j.succAbove i) (ins j q)) - ψ (q.1.1 i).1 (fw ch ρ (n + 1) t i q.1) := by
        simp only [ha, ha', mw, ins_other]; ring
      rw [this]
      exact ((hψ _).lip _ _).trans (mul_le_mul_of_nonneg_left (lin_abs δ0) hL)
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (((integrable_const δ).fun_add (c1.div_const (4 * δ))).const_mul (B * L)) (Eventually.of_forall pt)).trans ?_)
    rw [integral_const_mul, integral_add (integrable_const _) (c1.div_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have c3 := div_le_div_of_nonneg_right c2 (by positivity : 0 ≤ 4 * δ)
    rw [← integral_div] at c3
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl c3) (by positivity)
  -- second part: the last row is fresh
  have s2 : ∫ q, a' q * b q ∂P ≤ B * (ε / (4 * (B + 1)) + A2 * ov ch ρ (n + 1) t p) := by
    have h3 := (H2 E ρ hρ (n + 1) t j).1
    have h4 := Measure.ae_ae_of_ae_compProd (mw_ins ch (n + 1) t hρ j ψ)
    rw [hP, Measure.integral_compProd i2]
    have pt : ∀ᵐ ω ∂(dl ch ρ (n + 1) t), ‖∫ y, a' (ω, y) * b (ω, y) ∂(rk ch hρ (n + 1) t ω)‖ ≤ B * (ε / (4 * (B + 1)) + A2 * dv (dp ch ρ (n + 1) t ω) p) := by
      filter_upwards [h4] with ω hω
      have e5 : ∫ y, a' (ω, y) * b (ω, y) ∂(rk ch hρ (n + 1) t ω) = (mw ch ρ (n + 1) t ψ i ω - l) * ∫ y, b (ω, y) ∂(rk ch hρ (n + 1) t ω) :=
        integral_const_mul (mw ch ρ (n + 1) t ψ i ω - l) fun y => b (ω, y)
      have e6 : ∫ y, b (ω, y) ∂(rk ch hρ (n + 1) t ω) = ∫ y : S × E, ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ (n + 1) t ω) y)⟫ ∂(rk ch hρ (n + 1) t ω) - l := by
        have i7 : Integrable (fun y => mw ch ρ (n + 2) t ψ j (ins j (ω, y))) (rk ch hρ (n + 1) t ω) :=
          Integrable.of_bound (((mw_meas ch _ t hρ mψ j).comp mp.measurable).comp measurable_prodMk_left).aestronglyMeasurable K (Eventually.of_forall fun y => (hψ _).bd _)
        have : ∫ y, b (ω, y) ∂(rk ch hρ (n + 1) t ω) = ∫ y, mw ch ρ (n + 2) t ψ j (ins j (ω, y)) ∂(rk ch hρ (n + 1) t ω) - l := by
          simp only [hb]; rw [integral_sub i7 (integrable_const l)]; simp
        rw [this, integral_congr_ae hω]
      rw [e5, norm_mul, e6]
      exact mul_le_mul (bd _ _ _) (h3 ω) (norm_nonneg _) B0
    have iov := ov_int ch (n + 1) t hρ (p := p)
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le (((integrable_const (ε / (4 * (B + 1)))).fun_add (iov.const_mul A2)).const_mul B) pt).trans (le_of_eq ?_))
    rw [integral_const_mul, integral_add (integrable_const _) (iov.const_mul A2), integral_const_mul, ov]
    simp
  rw [e1]
  have o1 := ov_nn ch n t (ρ := ρ) (p := p)
  have e7 : B * L * (δ + (δ * (ε / (B * L + 1)) + A1 * (ov ch ρ n t p + ov ch ρ (n + 1) t p)) / (4 * δ)) + B * (ε / (4 * (B + 1)) + A2 * ov ch ρ (n + 1) t p) =
      B * L * δ + B * L * (δ * (ε / (B * L + 1)) / (4 * δ)) + B * (ε / (4 * (B + 1))) + (B * L * (A1 / (4 * δ))) * (ov ch ρ n t p + ov ch ρ (n + 1) t p) + B * A2 * ov ch ρ (n + 1) t p := by ring
  have : 0 ≤ B * A2 * ov ch ρ n t p := by positivity
  linarith

/-- Second moment of an average with small correlations. -/
theorem avg_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {D : Fin N → Ω → ℝ} {B η : ℝ} (hη : 0 ≤ η)
    (mD : ∀ i, Measurable (D i)) (hB : ∀ i ω, |D i ω| ≤ B) (hD : ∀ i j, i ≠ j → ∫ ω, D i ω * D j ω ∂μ ≤ η) :
    ∫ ω, ((∑ i, D i ω) / N) ^ 2 ∂μ ≤ B ^ 2 / N + η := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have B0 (ω : Ω) : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hN⟩ ω)
  have i1 (i j) : Integrable (fun ω => D i ω * D j ω) μ := Integrable.of_bound ((mD i).mul (mD j)).aestronglyMeasurable (B * B) (Eventually.of_forall fun ω => by
    rw [norm_mul]; exact mul_le_mul (hB i ω) (hB j ω) (norm_nonneg _) (B0 ω))
  have e1 : ∫ ω, ((∑ i, D i ω) / N) ^ 2 ∂μ = (∑ i, ∑ j, ∫ ω, D i ω * D j ω ∂μ) / N ^ 2 := by
    simp_rw [div_pow, pow_two (∑ i, D i _), Finset.sum_mul_sum]
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
    simp_rw [integral_finsetSum _ fun j _ => i1 _ j]
  have h1 (i j : Fin N) : ∫ ω, D i ω * D j ω ∂μ ≤ (if i = j then B ^ 2 else 0) + η := by
    split_ifs with hij
    · subst hij
      have := integral_mono (i1 i i) (integrable_const (B ^ 2)) fun ω => by
        simp only; rw [← abs_mul_abs_self, ← pow_two]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i ω) 2
      simp only [integral_const, probReal_univ, one_smul] at this
      linarith
    · rw [zero_add]; exact hD i j hij
  rw [e1, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Full
