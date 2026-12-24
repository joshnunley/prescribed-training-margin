import Full.Emp2
/-! The empirical law of the marks and fitted values in the proportional limit. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ} {ψ : S → ℝ → ℝ} {K L : ℝ}

theorem Rg.pred : Tendsto (fun k : ℕ × ℕ => (k.1, k.2 - 1)) (Rg l) (Rg l) := by
  have e : ∀ᶠ k in Rg l, ((k.2 - 1 : ℕ) : ℝ) = k.2 - 1 := by
    filter_upwards [Rg.rows.eventually_ge_atTop 1] with k hk
    have : 1 ≤ k.2 := by exact_mod_cast hk
    rw [Nat.cast_sub this, Nat.cast_one]
  refine tendsto_comap_iff.mpr (Tendsto.prodMk ?_ ?_)
  · refine (tendsto_atTop_add_const_right _ (-1) Rg.rows).congr' (e.mono fun k hk => ?_)
    simp only [hk]; ring
  · have h2 : Tendsto (fun k : ℕ × ℕ => ((k.2 : ℝ) - 1)⁻¹) (Rg l) (𝓝 0) := by
      have := (tendsto_atTop_add_const_right _ (-1) (Rg.rows (l := l))).inv_tendsto_atTop
      exact this.congr fun k => by simp [sub_eq_add_neg]
    have h1 : Tendsto (fun k : ℕ × ℕ => (k.2 : ℝ) / (k.2 - 1)) (Rg l) (𝓝 1) := by
      have h3 := h2.const_add 1
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Rg.rows.eventually_gt_atTop 1] with k hk
      have : ((k.2 : ℝ) - 1) ≠ 0 := by linarith
      field_simp; ring
    have h4 := Rg.ratio (l := l).mul h1
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [e, Rg.rows.eventually_gt_atTop 1] with k hk hk1
    have a1 : ((k.2 : ℝ) - 1) ≠ 0 := by linarith
    have a2 : (k.2 : ℝ) ≠ 0 := by linarith
    simp only [hk]
    field_simp

theorem ov_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ᶠ k in Rg l, ov ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) p ≤ ε := by
  filter_upwards [dv_lim ch hl hu hε] with s hs
  filter_upwards [hs, (Rg.dim hl).eventually_ge_atTop 1] with k hk h1
  have d1 : 1 ≤ k.1 := by exact_mod_cast h1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  rwa [ov_eq ch k.2 _ sphU_sph]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Average over the rows of a function of the mark and the fitted value. -/
def ma (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ψ : S → ℝ → ℝ) (ω : Dt S E n) : ℝ := (∑ i, mw ch ρ n t ψ i ω) / n

theorem ma_int (T : Tam h c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (q : Qd ψ K L) : Integrable (ma ch ρ n t ψ) (dl ch ρ n t) := by
  refine (integrable_finsetSum _ fun i _ => ?_).div_const _
  cases n with
  | zero => exact i.elim0
  | succ n => exact mw_int ch n t T hρ q i

/-- A bound for averages of absolute differences. -/
theorem ma_diff (T : Tam h c C Λ) (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {ψ' : S → ℝ → ℝ} {K' L' : ℝ} (q : Qd ψ K L) (q' : Qd ψ' K' L') {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∀ m u, |ψ m u - ψ' m u| ≤ B * u ^ 4) : ∫ ω, |ma ch ρ n t ψ ω - ma ch ρ n t ψ' ω| ∂(dl ch ρ n t) ≤ B * (C * m4) := by
  have := dl_prob ch n t hρ
  cases n with
  | zero =>
    have : ∀ ω : Dt S E 0, |ma ch ρ 0 t ψ ω - ma ch ρ 0 t ψ' ω| = 0 := fun ω => by simp [ma]
    simp_rw [this]
    have := ch.prob
    obtain ⟨m⟩ := mark_nonempty π
    have := (T.bl m).nn
    have := m4_nn
    simp; positivity
  | succ n =>
    have N0 : (0:ℝ) < (n + 1 : ℕ) := by positivity
    have i4 (i : Fin (n + 1)) := fw_four ch n t T hρ i
    have i5 : Integrable (fun ω => B * (∑ i, fw ch ρ (n + 1) t i ω ^ 4) / (n + 1 : ℕ)) (dl ch ρ (n + 1) t) :=
      ((integrable_finsetSum _ fun i _ => (i4 i).1).const_mul B).div_const _
    refine (integral_mono ((int_sub (ma_int T ch hρ _ t q) (ma_int T ch hρ _ t q')).abs) i5 fun ω => ?_).trans ?_
    · simp only [ma]
      rw [← sub_div, abs_div, abs_of_pos N0, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) N0.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hB _ _
    · rw [integral_div, integral_const_mul, integral_finsetSum _ fun i _ => (i4 i).1, div_le_iff₀ N0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => (i4 i).2).trans (le_of_eq ?_)) B0
      simp; ring

end

theorem Smo.ma_bl (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hψ : ∀ m, BL (ψ m) K L) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (mψ : Measurable (Function.uncurry ψ)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
      ∫ ω, |ma ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ψ ω - lm π h p fun m u => ψ m (rg h h1 p m u)| ∂(dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) ≤ ε := by
  set lψ := lm π h p fun m u => ψ m (rg h h1 p m u) with hlψ
  set B := K + |lψ| with hB
  have B0 : 0 ≤ B := by positivity
  obtain ⟨A, hA, H⟩ := T.emp_two ch hu.mem.1 hu.mem.2.le hψ hK hL mψ (by positivity : 0 < ε ^ 2 / 4)
  filter_upwards [ov_lim ch hl hu (by positivity : 0 < ε ^ 2 / (8 * (A + 1)))] with s hs
  have hs1 := Rg.pred.eventually hs
  have hs2 := Rg.pred.eventually hs1
  filter_upwards [hs1, hs2, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop (max 2 (2 * B ^ 2 / ε ^ 2))] with k k1 k2 hd1 hr
  have d1 : 1 ≤ k.1 := by exact_mod_cast hd1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  obtain ⟨d, N⟩ := k
  have r2 : (2:ℝ) ≤ N := (le_max_left _ _).trans hr
  have r3 : 2 ≤ N := by exact_mod_cast r2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 from rfl] at *
  set t := sst (Ed d) s
  have hρ : Sph (sphU (Ed d)) := sphU_sph
  have := dl_prob ch (n + 2) t hρ
  have N0 : (0:ℝ) < (n + 2 : ℕ) := by positivity
  set D : Fin (n + 2) → Dt S (Ed d) (n + 2) → ℝ := fun i ω => mw ch (sphU (Ed d)) (n + 2) t ψ i ω - lψ with hD
  have mD (i) : Measurable (D i) := (mw_meas ch _ t hρ mψ i).sub_const _
  have bD (i ω) : |D i ω| ≤ B := (abs_sub _ _).trans (add_le_add ((hψ _).bd _) le_rfl)
  have eη : A * (ov ch (sphU (Ed d)) n t p + ov ch (sphU (Ed d)) (n + 1) t p) ≤ ε ^ 2 / 4 := by
    have a1 := mul_le_mul_of_nonneg_left (add_le_add k2 k1) hA
    refine a1.trans ?_
    have : A * (ε ^ 2 / (8 * (A + 1)) + ε ^ 2 / (8 * (A + 1))) = ε ^ 2 / 4 * (A / (A + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have s1 := avg_sq (μ := dl ch (sphU (Ed d)) (n + 2) t) (N := n + 2) (by omega) (B := B) (η := ε ^ 2 / 2) (by positivity) mD bD fun i j hij => by
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
    have := H (Ed d) (sphU (Ed d)) hρ n t j i'
    simp only [hD]; linarith
  have e1 (ω) : ma ch (sphU (Ed d)) (n + 2) t ψ ω - lψ = (∑ i, D i ω) / (n + 2 : ℕ) := by
    simp only [ma, hD, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have mS : Measurable fun ω => (∑ i, D i ω) / (n + 2 : ℕ) := (Finset.measurable_fun_sum _ fun i _ => mD i).div_const _
  have bS (ω) : |(∑ i, D i ω) / (n + 2 : ℕ)| ≤ B := by
    rw [abs_div, abs_of_pos N0, div_le_iff₀ N0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => bD i ω).trans (le_of_eq ?_))
    simp; ring
  have i1 : Integrable (fun ω => (∑ i, D i ω) / (n + 2 : ℕ)) (dl ch (sphU (Ed d)) (n + 2) t) := Integrable.of_bound mS.aestronglyMeasurable B (Eventually.of_forall bS)
  have i2 : Integrable (fun ω => ((∑ i, D i ω) / (n + 2 : ℕ)) ^ 2) (dl ch (sphU (Ed d)) (n + 2) t) :=
    Integrable.of_bound (mS.pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun ω => by rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS ω) 2)
  have s2 : B ^ 2 / (n + 2 : ℕ) ≤ ε ^ 2 / 2 := by
    have a2 := (le_max_right _ _).trans hr
    rw [div_le_iff₀ (by positivity)] at a2
    rw [div_le_iff₀ N0]; linarith
  simp_rw [e1]
  have s3 := jen i1.abs (i2.congr (Eventually.of_forall fun ω => (sq_abs _).symm))
  simp_rw [sq_abs] at s3
  exact abs_le_of_sq_le_sq' (by linarith) hε.le |>.2

/-- **Law of large numbers for the marks and fitted values**, for tests of quadratic growth. -/
theorem Smo.ma_lim (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (q : Qd ψ K L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
      ∫ ω, |ma ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ψ ω - lm π h p fun m u => ψ m (rg h h1 p m u)| ∂(dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) ≤ ε := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have hC := (T.bl m₀).nn
  have L0 := q.L0
  have n4 := m4_nn
  set W := 6 * L * (C * m4) with hW
  have W0 : 0 ≤ W := by positivity
  set R := max 1 √((W + 1) / (ε / 8)) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  have R2 : 6 * L / R ^ 2 * (C * m4) ≤ ε / 8 := by
    have : (W + 1) / (ε / 8) ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (W + 1) / (ε / 8))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set ψR : S → ℝ → ℝ := fun m u => ψ m (clip R u) with hψR
  have bR (m) := q.bl R0.le m
  have mψR : Measurable (Function.uncurry ψR) := q.meas.comp (measurable_fst.prodMk ((clip_bl R0.le).meas.comp measurable_snd))
  have qR : Qd ψR (K + 2 * L * (1 + R ^ 2)) (L * (1 + 2 * R)) := bl_qd bR (bR m₀).nn (bR m₀).nn' mψR
  obtain ⟨A, hA, H⟩ := T.emp_one ch hu.mem.1 hu.mem.2.le q (by positivity : 0 < ε / 16)
  obtain ⟨A', hA', H'⟩ := T.emp_one ch hu.mem.1 hu.mem.2.le qR (by positivity : 0 < ε / 16)
  filter_upwards [T.ma_bl ch hl hu bR (bR m₀).nn (bR m₀).nn' mψR (by positivity : 0 < ε / 4), ov_lim ch hl hu (by positivity : 0 < ε / (16 * (A + A' + 1)))] with s hs ho
  filter_upwards [hs, Rg.pred.eventually ho, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k k1 k2 hd1 hr
  have d1 : 1 ≤ k.1 := by exact_mod_cast hd1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  obtain ⟨d, N⟩ := k
  have r3 : 1 ≤ N := by exact_mod_cast hr
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  set t := sst (Ed d) s
  have hρ : Sph (sphU (Ed d)) := sphU_sph
  have := dl_prob ch (n + 1) t hρ
  set lψ := lm π h p fun m u => ψ m (rg h h1 p m u) with hlψ
  set lR := lm π h p fun m u => ψR m (rg h h1 p m u) with hlR
  set μ := dl ch (sphU (Ed d)) (n + 1) t with hμ
  have dB (m u) : |ψ m u - ψR m u| ≤ 6 * L / R ^ 2 * u ^ 4 := q.err R1 m u
  have a1 := (ma_diff T.toTam ch hρ (n + 1) t q qR (by positivity) dB).trans R2
  have b1 := (H _ _ hρ n t 0).2
  have b2 := (H' _ _ hρ n t 0).2
  have o0 := ov_nn ch n t (ρ := sphU (Ed d)) (p := p)
  have o1 : (A + A') * ov ch (sphU (Ed d)) n t p ≤ ε / 16 := by
    refine (mul_le_mul_of_nonneg_left k2 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨i4, b4⟩ := fw_four ch n t T.toTam hρ 0
  have im := mw_int ch n t T.toTam hρ q 0
  have imR := mw_int ch n t T.toTam hρ qR 0
  have b3 : |∫ ω, mw ch (sphU (Ed d)) (n + 1) t ψ 0 ω ∂μ - ∫ ω, mw ch (sphU (Ed d)) (n + 1) t ψR 0 ω ∂μ| ≤ ε / 8 := by
    rw [← integral_sub im imR]
    refine (norm_integral_le_of_norm_le (i4.const_mul (6 * L / R ^ 2)) (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (dB _ _))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left b4 (by positivity)).trans R2
  have b5 : |lR - lψ| ≤ ε / 4 + ε / 16 := by
    have := abs_le.mp b1; have := abs_le.mp b2; have := abs_le.mp b3
    rw [abs_le]; constructor <;> linarith
  have j1 := ma_int T.toTam ch hρ (n + 1) t q
  have j2 := ma_int T.toTam ch hρ (n + 1) t qR
  have fin : ∫ ω, |ma ch (sphU (Ed d)) (n + 1) t ψ ω - lψ| ∂μ ≤ ∫ ω, (|ma ch (sphU (Ed d)) (n + 1) t ψ ω - ma ch (sphU (Ed d)) (n + 1) t ψR ω| +
      |ma ch (sphU (Ed d)) (n + 1) t ψR ω - lR| + |lR - lψ|) ∂μ := by
    refine integral_mono (int_sub j1 (integrable_const _)).abs (((int_sub j1 j2).abs.fun_add (int_sub j2 (integrable_const _)).abs).fun_add (integrable_const _)) fun ω => ?_
    simp only
    have := abs_sub_le (ma ch (sphU (Ed d)) (n + 1) t ψ ω) (ma ch (sphU (Ed d)) (n + 1) t ψR ω) lψ
    have := abs_sub_le (ma ch (sphU (Ed d)) (n + 1) t ψR ω) lR lψ
    linarith
  rw [integral_add ((int_sub j1 j2).abs.fun_add (int_sub j2 (integrable_const _)).abs) (integrable_const _), integral_add (int_sub j1 j2).abs (int_sub j2 (integrable_const _)).abs] at fin
  simp only [integral_const, probReal_univ, one_smul] at fin
  linarith

end Full
