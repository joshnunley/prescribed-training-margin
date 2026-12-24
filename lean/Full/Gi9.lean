import Full.Gi8
/-! **Bad events for one orientation**: the weighted average of centered rows and the average prediction error are small with high probability, uniformly in the weights. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ}

/-- Union bound with real bounds. -/
theorem ub {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {A B : Set Z} {a b : ℝ} (hA : μ A ≤ ENNReal.ofReal a) (hB : μ B ≤ ENNReal.ofReal b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : μ (A ∪ B) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add a0 b0]; exact (measure_union_le _ _).trans (add_le_add hA hB)

section
variable [Fintype S] [MeasurableSingletonClass S]

/-- **Average absolute covariance** in mean. -/
theorem qf_mb (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0),
      Mb (dl M.chan ρ (n + 1) t) (Qf M.chan ρ (n + 1) t χ) (η + A * ov M.chan ρ n t p + 2 * K ^ 2 / (n + 1)) := by
  obtain ⟨A, A0, hA⟩ := row_cov (p := p) M mχ bχ hK hη
  refine ⟨A, A0, fun E _ _ _ _ _ ρ hρ n t => ?_⟩
  have := dl_prob M.chan (n + 1) t hρ
  have o0 : 0 ≤ ov M.chan ρ n t p := ov_nn M.chan n t
  set q := η + A * ov M.chan ρ n t p with hq
  have q0 : 0 ≤ q := by positivity
  have I (i j : Fin (n + 1)) : Mb (dl M.chan ρ (n + 1) t) (fun ω => |xc M.chan ρ (n + 1) t χ ω i j|) (q + if i = j then 2 * K ^ 2 else 0) := by
    have ii : Integrable (fun ω => |xc M.chan ρ (n + 1) t χ ω i j|) (dl M.chan ρ (n + 1) t) :=
      Integrable.of_bound (xc_meas M.chan hρ (n + 1) t mχ i j).abs.aestronglyMeasurable (K * K + K * K) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs]; exact xc_bd M.chan hρ (n + 1) t bχ ω i j)
    refine ⟨ii, ?_⟩
    by_cases hij : i = j
    · rw [if_pos hij]
      refine (integral_mono ii (integrable_const (K * K + K * K)) fun ω => xc_bd M.chan hρ (n + 1) t bχ ω i j).trans ?_
      rw [integral_const, probReal_univ, one_smul]; linarith
    · rw [if_neg hij, add_zero]; exact hA E ρ hρ n t i j hij
  have s := (Mb.sum (s := Finset.univ) fun i _ => Mb.sum (s := Finset.univ) fun j _ => I i j).cmul (a := (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) (by positivity)
  have e (ω : Dt S E (n + 1)) : Qf M.chan ρ (n + 1) t χ ω = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, |xc M.chan ρ (n + 1) t χ ω i j| := by rw [Qf, div_eq_inv_mul]
  have e' : Qf M.chan ρ (n + 1) t χ = fun ω => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, |xc M.chan ρ (n + 1) t χ ω i j| := funext e
  rw [e']
  refine s.le (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : (n:ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Average prediction error over the rows. -/
def Pf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ H : S → ℝ → ℝ) (ω : Dt S E n) : ℝ :=
  (∑ i, |xa ch ρ n t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm ch ρ n t ω⟫|) / n

theorem Pf_nn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ H : S → ℝ → ℝ) (ω : Dt S E n) :
    0 ≤ Pf ch ρ n t χ H ω := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

theorem pf_mb (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hH : Nice H K) (hp : p ∈ Icc (0:ℝ) 1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0),
      Mb (dl M.chan ρ (n + 1) t) (Pf M.chan ρ (n + 1) t χ H) (Lm π h χ H p + η + A * ov M.chan ρ n t p) := by
  obtain ⟨A, A0, hA⟩ := row_pred M mχ bχ hH hp hη
  refine ⟨A, A0, fun E _ _ _ _ _ ρ hρ n t => ?_⟩
  have := dl_prob M.chan (n + 1) t hρ
  have I (i : Fin (n + 1)) : Mb (dl M.chan ρ (n + 1) t) (fun ω => |xa M.chan ρ (n + 1) t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫|) (Lm π h χ H p + η + A * ov M.chan ρ n t p) := by
    have m1 : Measurable fun ω : Dt S E (n + 1) => (ω.1 i).1 := by fun_prop
    have m2 : Measurable fun ω : Dt S E (n + 1) => (ω.1 i).2 := by fun_prop
    have m3 : Measurable fun ω : Dt S E (n + 1) => ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫ := m2.inner (dm_meas M.chan (n + 1) t hρ)
    have m4 : Measurable fun ω : Dt S E (n + 1) => H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫ := by
      have := Measurable.comp (g := Function.uncurry H) (f := fun ω : Dt S E (n + 1) => ((ω.1 i).1, ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫)) hH.meas (m1.prodMk m3)
      exact this
    refine ⟨Integrable.of_bound ((xa_meas M.chan hρ (n + 1) t mχ i).sub m4).abs.aestronglyMeasurable (K + K) (Eventually.of_forall fun ω => ?_), hA E ρ hρ n t i⟩
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (xa_bd M.chan hρ (n + 1) t bχ ω i) (hH.bd _ _))
  have s := (Mb.sum (s := Finset.univ) fun i _ => I i).cmul (a := ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  have e : Pf M.chan ρ (n + 1) t χ H = fun ω => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i, |xa M.chan ρ (n + 1) t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫| := funext fun ω => by rw [Pf, div_eq_inv_mul]
  rw [e]
  refine s.le (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Bad events for the centered rows.** -/
theorem fa_bad (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) {e ε : ℝ} (he : 0 < e) (hε : 0 < ε) : ∃ ζ > 0, ∃ N : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0), N ≤ n → ov M.chan ρ n t p ≤ ζ →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S E (n + 1) × Ξ → Fin (n + 1) → ℝ), Measurable c → (∀ x, ∑ i, c x i ^ 2 ≤ ((n + 1 : ℕ) : ℝ)) →
        ((jd M.chan ρ (n + 1) t).prod κ) {x | ε ^ 2 < fa1 M.chan ρ (n + 1) t χ (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2} ≤ ENNReal.ofReal e := by
  obtain ⟨q, q0, hq⟩ : ∃ q > 0, q * (2 * K ^ 2 + 1) = (e * ε ^ 2) ^ 2 := ⟨(e * ε ^ 2) ^ 2 / (2 * K ^ 2 + 1), by positivity, by field_simp⟩
  obtain ⟨A, A0, hA⟩ := qf_mb (p := p) M mχ bχ hK (show 0 < q / 3 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * K ^ 2 / (q / 3))
  refine ⟨q / 3 / (A + 1), by positivity, N, fun E _ _ _ _ _ ρ hρ n t hn ho Ξ _ κ _ c mc hc => ?_⟩
  have := jd_prob M.chan hρ (n + 1) t
  have b1 : A * ov M.chan ρ n t p ≤ q / 3 := by
    have o0 : 0 ≤ ov M.chan ρ n t p := ov_nn M.chan n t
    rw [le_div_iff₀ (by positivity)] at ho
    linarith
  have b2 : 2 * K ^ 2 / ((n:ℝ) + 1) ≤ q / 3 := by
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)] at hN ⊢
    nlinarith
  have Q := (hA E ρ hρ n t).le (show q / 3 + A * ov M.chan ρ n t p + 2 * K ^ 2 / ((n:ℝ) + 1) ≤ q by linarith)
  have F := f1_mb M.chan hρ t mχ bχ hK (Nat.succ_pos n) (κ := κ) mc hc Q (show 0 < e * ε ^ 2 / 2 by positivity)
  refine (F.mk (fun _ => sq_nonneg _) (show 0 < ε ^ 2 by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity)]
  have : 2 * K ^ 2 * q / (4 * (e * ε ^ 2 / 2)) ≤ e * ε ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Bad event for the prediction error.** -/
theorem pf_bad (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hH : Nice H K) (hp : p ∈ Icc (0:ℝ) 1) {e P : ℝ} (he : 0 < e) (hP : 0 < P) (hL : Lm π h χ H p ≤ e * P / 3) : ∃ ζ > 0,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0), ov M.chan ρ n t p ≤ ζ →
        (dl M.chan ρ (n + 1) t) {ω | P < Pf M.chan ρ (n + 1) t χ H ω} ≤ ENNReal.ofReal e := by
  obtain ⟨A, A0, hA⟩ := pf_mb M mχ bχ hH hp (show 0 < e * P / 3 by positivity)
  refine ⟨e * P / 3 / (A + 1), by positivity, fun E _ _ _ _ _ ρ hρ n t ho => ?_⟩
  have := dl_prob M.chan (n + 1) t hρ
  have b1 : A * ov M.chan ρ n t p ≤ e * P / 3 := by
    have o0 : 0 ≤ ov M.chan ρ n t p := ov_nn M.chan n t
    rw [le_div_iff₀ (by positivity)] at ho
    linarith
  refine ((hA E ρ hρ n t).mk (fun ω => Pf_nn _ _ _ _ _ _ ω) hP).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hP]; linarith
end
end Full
