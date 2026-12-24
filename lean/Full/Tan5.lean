import Full.Tan4
/-! The equation of the posterior mean holds on average in the proportional limit. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem Smo.ks_qd (T : Smo h h1 h2 c C Λ) (hp : p < 1) : ∃ K, Qd (fun m u => ks h h1 p m u * u) 0 K := by
  obtain ⟨K, K0, hK⟩ := T.ks_bl hp
  refine ⟨K, le_rfl, K0, fun m => by simp, fun m u w => ?_, (T.ks_meas hp).mul measurable_snd⟩
  have e : ks h h1 p m u * u - ks h h1 p m w * w = ks h h1 p m u * (u - w) + w * (ks h h1 p m u - ks h h1 p m w) := by ring
  rw [e]
  have b1 := mul_le_mul_of_nonneg_right ((hK m).1.bd u) (abs_nonneg (u - w))
  have b2 := mul_le_mul_of_nonneg_left ((hK m).1.lip u w) (abs_nonneg w)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_nonneg (mul_nonneg K0 (abs_nonneg u)) (abs_nonneg (u - w))
  nlinarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Gradient of the summed scores at the fitted values. -/
def kg (h1 : S → ℝ → ℝ) (p : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : E := ∑ i, mw ch ρ n t (ks h h1 p) i ω • (ω.1 i).2
/-- Mean square error of the scores. -/
def ds (h1 : S → ℝ → ℝ) (p : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : ℝ :=
  (∑ i, (lb h1 ch ρ n t i ω - mw ch ρ n t (ks h h1 p) i ω) ^ 2) / n

theorem kg_meas (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (n : ℕ) (t : ℝ≥0) : Measurable (kg h1 p ch ρ n t) :=
  Finset.measurable_fun_sum _ fun i _ => (mw_meas ch _ t hρ (T.ks_meas hp) i).smul (by fun_prop)

theorem Ball.dv_two {σ : Measure E} (hσ : Ball σ) (h0 : 0 ≤ p) (hp : p ≤ 1) : dv σ p ≤ 2 := by
  have := hσ.prob
  refine (integral_mono_ae (hσ.dv_int p) (integrable_const (2:ℝ)) (hσ.two_bd.mono fun q hq => ?_)).trans (by simp)
  have := inner_le_one hq.1 hq.2
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)

/-- Pointwise bound for the error in the equation of the posterior mean. -/
theorem Smo.tan_pt (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hr : Ex.Rot ρ) (h0 : 0 ≤ p) (hp : p ≤ 1) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (κ : ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᵐ ω ∂(dl ch ρ n (sst E s)), ‖(p / n) • kg h1 p ch ρ n (sst E s) ω - κ • dm ch ρ n (sst E s) ω‖ ≤
      (1 + 2 * (Λ / c)) * δ * (‖dx ω‖ ^ 2 / n) + ds h1 p ch ρ n (sst E s) ω / δ + 3 * (Λ / c) / δ * dv (dp ch ρ n (sst E s) ω) p +
        √s * ((Module.finrank ℝ E + ‖ω.2‖ ^ 2) / n) + |ma ch ρ n (sst E s) (fun m u => ks h h1 p m u * u) ω - κ| := by
  filter_upwards [T.dat_bal ch hρ hr n (sst E s)] with ω hω
  set t := sst E s with ht
  set σ := dp ch ρ n t ω with hσ'
  have hσ : Sph σ := dp_sph ch n t hρ ω
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have L0 : 0 ≤ Λ / c := (abs_nonneg _).trans (T.scr_bd (ω.1 ⟨0, hn⟩).1 0)
  have mk (i : Fin n) : Measurable fun v : E => scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ := T.scr_meas.comp (by fun_prop : Measurable fun v : E => ((ω.1 i).1, ⟪(ω.1 i).2, v⟫))
  have key := tan_det hσ h0 hp hn (fun i => (ω.1 i).2) (√t • ω.2) mk (fun i v => T.scr_bd _ _) (hω (mn σ)) (fun i => mw ch ρ n t (ks h h1 p) i ω) κ
  have e1 : (∑ i, mw ch ρ n t (ks h h1 p) i ω * ⟪(ω.1 i).2, mn σ⟫) / n = ma ch ρ n t (fun m u => ks h h1 p m u * u) ω := rfl
  rw [e1] at key
  refine key.trans ?_
  change 2 * (‖dx ω‖ / √n) * √(ds h1 p ch ρ n t ω) + Λ / c * (‖dx ω‖ / √n) * dv σ p + 2 * ‖√t • ω.2‖ / n + 2 * (Λ / c * (‖dx ω‖ / √n)) * √(dv σ p) + _ ≤ _
  set q := ‖dx ω‖ / √n with hq
  have hq2 : ‖dx ω‖ ^ 2 / n = q ^ 2 := by rw [hq, div_pow, Real.sq_sqrt n0.le]
  rw [hq2]
  have q0 : 0 ≤ q := by positivity
  have D0 : 0 ≤ ds h1 p ch ρ n t ω := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) n0.le
  have v0 := dv_nonneg σ p
  have v2 := hσ.ball.dv_two h0 hp
  have am (a b : ℝ) (hb : 0 ≤ b) : 2 * a * √b ≤ δ * a ^ 2 + b / δ := by
    have h1 := two_mul_le_add_sq (√δ * a) (√b / √δ)
    have sd := (Real.sqrt_pos.mpr δ0).ne'
    have e2 : 2 * (√δ * a) * (√b / √δ) = 2 * a * √b := by field_simp
    rwa [e2, mul_pow, div_pow, Real.sq_sqrt δ0.le, Real.sq_sqrt hb] at h1
  have a1 := am q _ D0
  have a2 := am q _ v0
  have a3 : q * dv σ p ≤ δ * q ^ 2 + 2 * (dv σ p / δ) := by
    have h1 := am q (dv σ p ^ 2) (sq_nonneg _)
    rw [Real.sqrt_sq v0] at h1
    have h2 : dv σ p ^ 2 / δ ≤ 2 * (dv σ p / δ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right δ0]; nlinarith
    nlinarith [mul_nonneg q0 v0]
  have a4 : 2 * ‖√t • ω.2‖ / n ≤ √s * ((Module.finrank ℝ E + ‖ω.2‖ ^ 2) / n) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right n0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ht, sst_coe hs, Real.sqrt_mul hs]
    have h1 := two_mul_le_add_sq √(Module.finrank ℝ E : ℝ) ‖ω.2‖
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg s)
    linarith
  have b2 := mul_le_mul_of_nonneg_left a2 L0
  have b3 := mul_le_mul_of_nonneg_left a3 L0
  have e3 : 3 * (Λ / c) / δ * dv σ p = Λ / c * (dv σ p / δ) + Λ / c * (2 * (dv σ p / δ)) := by ring
  rw [e3]
  linarith

end

theorem int5 {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F f1 f2 f3 f4 f5 : Z → ℝ} (mF : AEStronglyMeasurable F μ) (F0 : ∀ z, 0 ≤ F z)
    (i1 : Integrable f1 μ) (i2 : Integrable f2 μ) (i3 : Integrable f3 μ) (i4 : Integrable f4 μ) (i5 : Integrable f5 μ) {a1 a2 a3 a4 : ℝ}
    (pt : ∀ᵐ z ∂μ, F z ≤ a1 * f1 z + a2 * f2 z + a3 * f3 z + a4 * f4 z + f5 z) :
    Integrable F μ ∧ ∫ z, F z ∂μ ≤ a1 * ∫ z, f1 z ∂μ + a2 * ∫ z, f2 z ∂μ + a3 * ∫ z, f3 z ∂μ + a4 * ∫ z, f4 z ∂μ + ∫ z, f5 z ∂μ := by
  have j1 := i1.const_mul a1
  have j2 := i2.const_mul a2
  have j3 := i3.const_mul a3
  have j4 := i4.const_mul a4
  have jj := (((j1.fun_add j2).fun_add j3).fun_add j4).fun_add i5
  have iL := jj.mono' mF (pt.mono fun z hz => by rw [Real.norm_of_nonneg (F0 z)]; exact hz)
  refine ⟨iL, (integral_mono_ae iL jj pt).trans (le_of_eq ?_)⟩
  rw [integral_add (((j1.fun_add j2).fun_add j3).fun_add j4) i5, integral_add ((j1.fun_add j2).fun_add j3) j4, integral_add (j1.fun_add j2) j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

theorem Smo.ds_int (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (n : ℕ) (t : ℝ≥0) (i : Fin n) :
    Integrable (fun ω => (lb h1 ch ρ n t i ω - mw ch ρ n t (ks h h1 p) i ω) ^ 2) (dl ch ρ n t) := by
  have := dl_prob ch n t hρ
  obtain ⟨Kk, Kk0, hKk⟩ := T.ks_bl hp
  exact Integrable.of_bound (((T.lb_meas ch hρ _ t i).sub (mw_meas ch _ t hρ (T.ks_meas hp) i)).pow_const 2).aestronglyMeasurable ((Λ / c + Kk) ^ 2) (Eventually.of_forall fun ω => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((abs_sub _ _).trans (add_le_add (T.lb_bd ch hρ _ t i ω) ((hKk _).1.bd _))) 2)

/-- Average error in the equation of the posterior mean. -/
theorem Smo.tan_avg (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hr : Ex.Rot ρ) (h0 : 0 ≤ p) (hp : p < 1) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (κ : ℝ) {δ : ℝ} (δ0 : 0 < δ) :
    ∫ ω, ‖(p / (n + 1 : ℕ)) • kg h1 p ch ρ (n + 1) (sst E s) ω - κ • dm ch ρ (n + 1) (sst E s) ω‖ ∂(dl ch ρ (n + 1) (sst E s)) ≤
      (1 + 2 * (Λ / c)) * δ * ((∫ ω, ‖dx ω‖ ^ 2 ∂(dl ch ρ (n + 1) (sst E s))) / (n + 1 : ℕ)) + δ⁻¹ * ∫ ω, ds h1 p ch ρ (n + 1) (sst E s) ω ∂(dl ch ρ (n + 1) (sst E s)) +
        3 * (Λ / c) / δ * ov ch ρ (n + 1) (sst E s) p + √s * (2 * s + 3) * (Module.finrank ℝ E / (n + 1 : ℕ)) +
        ∫ ω, |ma ch ρ (n + 1) (sst E s) (fun m u => ks h h1 p m u * u) ω - κ| ∂(dl ch ρ (n + 1) (sst E s)) := by
  have := dl_prob ch (n + 1) (sst E s) hρ
  have hC (m : S) (x : ℝ) : h m x ≤ C := (le_abs_self _).trans ((T.bl m).bd x)
  obtain ⟨Kq, q⟩ := T.ks_qd hp
  have i1 : Integrable (fun ω : Dt S E (n + 1) => ‖dx ω‖ ^ 2) (dl ch ρ (n + 1) (sst E s)) := by
    refine (integrable_finsetSum Finset.univ fun i _ => row_norm_int ch n (sst E s) hρ hC i 2).mono' (dx_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have s0 : 0 ≤ ∑ i, ‖(ω.1 i).2‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have := (dx ω).opNorm_le_bound (Real.sqrt_nonneg (∑ i, ‖(ω.1 i).2‖ ^ 2)) fun v => by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt s0, dx, rm_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (Real.sq_sqrt s0).le
  obtain ⟨i4, b4⟩ := side_mom ch hρ (n + 1) hs
  have i5 := ma_int T.toTam ch hρ (n + 1) (sst E s) q
  have i3 := ov_int ch (n + 1) (sst E s) hρ (p := p)
  have i2 : Integrable (ds h1 p ch ρ (n + 1) (sst E s)) (dl ch ρ (n + 1) (sst E s)) := (integrable_finsetSum _ fun i _ => T.ds_int ch hρ hp _ _ i).div_const _
  have pt := T.tan_pt ch hρ hr h0 hp.le (n := n + 1) (by omega) hs κ δ0
  have j1 := i1.div_const ((n + 1 : ℕ) : ℝ)
  have j4 := ((integrable_const (Module.finrank ℝ E : ℝ)).fun_add i4).div_const ((n + 1 : ℕ) : ℝ)
  have j5 := (int_sub i5 (integrable_const κ)).abs
  have mL : Measurable fun ω => ‖(p / (n + 1 : ℕ)) • kg h1 p ch ρ (n + 1) (sst E s) ω - κ • dm ch ρ (n + 1) (sst E s) ω‖ :=
    (((kg_meas T ch hρ hp _ _).const_smul _).sub ((dm_meas ch _ _ hρ).const_smul κ)).norm
  refine (int5 (a1 := (1 + 2 * (Λ / c)) * δ) (a2 := δ⁻¹) (a3 := 3 * (Λ / c) / δ) (a4 := √s) mL.aestronglyMeasurable (fun ω => norm_nonneg _) j1 i2 i3 j4 j5 (pt.mono fun ω hω => hω.trans (le_of_eq (by ring)))).2.trans ?_
  rw [integral_div, integral_div, integral_add (integrable_const _) i4]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg s)
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end

/-- The scores are asymptotically functions of the marks and the fitted values. -/
theorem Smo.ds_lim (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    ∫ ω, ds h1 p ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω ∂(dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) ≤ ε := by
  obtain ⟨A, hA, H⟩ := T.score_one ch hu.mem.1 hu.mem.2 (half_pos hε)
  filter_upwards [ov_lim ch hl hu (by positivity : 0 < ε / (2 * (A + 1)))] with s hs
  filter_upwards [Rg.pred.eventually hs, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k k3 hd1 hr1
  have d1 : 1 ≤ k.1 := by exact_mod_cast hd1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  obtain ⟨d, N⟩ := k
  have r3 : 1 ≤ N := by exact_mod_cast hr1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hρ : Sph (sphU (Ed d)) := sphU_sph
  have n0 : (0:ℝ) < (n + 1 : ℕ) := by positivity
  unfold ds
  rw [integral_div, integral_finsetSum _ fun i _ => T.ds_int ch hρ hu.mem.2 _ _ i, div_le_iff₀ n0]
  refine (Finset.sum_le_sum fun i _ => H (Ed d) (sphU (Ed d)) hρ n (sst (Ed d) s) i).trans ?_
  have c1 := mul_le_mul_of_nonneg_left k3 hA
  have c2 : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) n0.le

/-- **The equation of the posterior mean.** -/
theorem Smo.tan_lim (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    ∫ ω, ‖(p / k.2) • kg h1 p ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω - (lm π h p fun m u => sc h h1 p m u * rg h h1 p m u) • dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω‖
      ∂(dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) ≤ ε := by
  have := ch.prob
  have h0 := hu.mem.1
  have hp := hu.mem.2
  have L0 : 0 ≤ Λ / c := (abs_nonneg _).trans (T.scr_bd (mark_nonempty π).some 0)
  set κ := lm π h p fun m u => sc h h1 p m u * rg h h1 p m u with hκ
  have eκ : (lm π h p fun m u => ks h h1 p m (rg h h1 p m u) * rg h h1 p m u) = κ := by simp_rw [T.ks_rg hp]; rfl
  obtain ⟨Kq, q⟩ := T.ks_qd hp
  obtain ⟨B, B0, hB⟩ := T.toTam.op_mom ch hl 1
  set δ := ε / (5 * ((1 + 2 * (Λ / c)) * (B + 1))) with hδ
  have δ0 : 0 < δ := by positivity
  have hδ1 : (1 + 2 * (Λ / c)) * δ * B ≤ ε / 5 := by
    have : (1 + 2 * (Λ / c)) * δ * B = ε / 5 * (B / (B + 1)) := by
      have W0 : 0 < 1 + 2 * (Λ / c) := by positivity
      rw [hδ]; generalize 1 + 2 * (Λ / c) = W at W0; field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hs3 : ∀ᶠ s in 𝓝[>] (0:ℝ), √s * (2 * s + 3) * (2 * l) ≤ ε / 5 := by
    have : Tendsto (fun s : ℝ => √s * (2 * s + 3) * (2 * l)) (𝓝 0) (𝓝 (√0 * (2 * 0 + 3) * (2 * l))) := by
      refine Continuous.tendsto ?_ 0; fun_prop
    rw [Real.sqrt_zero, zero_mul, zero_mul] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds (by positivity))
  filter_upwards [T.ma_lim ch hl hu q (by positivity : 0 < ε / 5), ov_lim ch hl hu (by positivity : 0 < ε * δ / (15 * (Λ / c + 1))), T.ds_lim ch hl hu (by positivity : 0 < ε * δ / 5), hs3,
    self_mem_nhdsWithin] with s s1 s2 s2' s3 hs0
  have hs : 0 ≤ s := (mem_Ioi.mp hs0).le
  have hr : ∀ᶠ k in Rg l, (k.1 : ℝ) / k.2 < 2 * l := Rg.ratio.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [s1, s2, s2', hB, hr, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k k1 k2 k3 k4 k5 hd1 hr1
  have d1 : 1 ≤ k.1 := by exact_mod_cast hd1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  obtain ⟨d, N⟩ := k
  have r3 : 1 ≤ N := by exact_mod_cast hr1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hρ : Sph (sphU (Ed d)) := sphU_sph
  rw [eκ] at k1
  have n0 : (0:ℝ) < (n + 1 : ℕ) := by positivity
  obtain ⟨-, b1⟩ := k4 (sst (Ed d) s)
  simp only [mul_one, pow_one] at b1
  have fd : (Module.finrank ℝ (Ed d) : ℝ) = d := by simp
  have key := T.tan_avg ch hρ sphU_rot h0 hp n hs κ δ0
  rw [fd] at key
  refine key.trans ?_
  have c1 := (mul_le_mul_of_nonneg_left ((div_le_iff₀ n0).mpr b1) (by positivity : 0 ≤ (1 + 2 * (Λ / c)) * δ)).trans hδ1
  have c2 := mul_le_mul_of_nonneg_left k3 (inv_nonneg.mpr δ0.le)
  have e2 : δ⁻¹ * (ε * δ / 5) = ε / 5 := by field_simp
  rw [e2] at c2
  have c3 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ 3 * (Λ / c) / δ)
  have c3' : 3 * (Λ / c) / δ * (ε * δ / (15 * (Λ / c + 1))) ≤ ε / 5 := by
    have : 3 * (Λ / c) / δ * (ε * δ / (15 * (Λ / c + 1))) = ε / 5 * ((Λ / c) / (Λ / c + 1)) := by field_simp; ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have c4 := (mul_le_mul_of_nonneg_left k5.le (by positivity : 0 ≤ √s * (2 * s + 3))).trans s3
  have := c3.trans c3'
  refine (add_le_add (add_le_add (add_le_add (add_le_add c1 c2) this) c4) k1).trans (le_of_eq (by ring))

end Full
