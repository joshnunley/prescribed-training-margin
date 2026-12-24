import Full.Tg1
/-! Mean square length of the gradient of the scores at the auxiliary vector. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- From first and fourth moments to the second. -/
theorem sq_le_14 {a Y : ℝ} (ha : 0 < a) (hY : 0 ≤ Y) : Y ^ 2 ≤ a⁻¹ * Y + a ^ 2 * Y ^ 4 := by
  rcases le_total (a * Y) 1 with h | h
  · have h1 : Y ^ 2 ≤ a⁻¹ * Y := by
      rw [inv_mul_eq_div, le_div_iff₀ ha]; nlinarith
    have : 0 ≤ a ^ 2 * Y ^ 4 := by positivity
    linarith
  · have h1 : 1 ≤ (a * Y) ^ 2 := one_le_pow₀ h
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg Y)
    have : 0 ≤ a⁻¹ * Y := by positivity
    nlinarith

theorem sum_sq3 {a b c η : ℝ} (hη : 0 < η) : (a + b + c) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * (2 * (b ^ 2 + c ^ 2)) := by
  have h1 : (a + b + c) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * (b + c) ^ 2 := by
    have : 0 ≤ (η * a - (b + c)) ^ 2 / η := by positivity
    have e : (η * a - (b + c)) ^ 2 / η = η * a ^ 2 - 2 * a * (b + c) + η⁻¹ * (b + c) ^ 2 := by field_simp; ring
    rw [e] at this; nlinarith
  have h2 : (b + c) ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (b - c)]
  have h3 : 0 ≤ 1 + η⁻¹ := by positivity
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 h3))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

theorem ter_meas (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (p1 : p < 1) (L : ℝ) : Measurable (ter h h1 p L ch ρ n t) := by
  have m1 := kg_meas T ch hρ p1 n t
  have m2 := dm_meas ch n t hρ
  have m3 : Measurable fun ω => ‖((1 - p) / n) • kg h1 p ch ρ n t ω - L • dm ch ρ n t ω‖ := ((m1.const_smul _).sub (m2.const_smul _)).norm
  exact m3

theorem kvv_sq {K : ℝ} (hK : ∀ m, BL (ks h h1 p m) K K) (ω : Dt S E n) (v : E) : ‖kvv h h1 p ω v‖ ^ 2 ≤ ‖dx ω‖ ^ 2 * (n * K ^ 2) := by
  refine (comb_norm (fun i => (ω.1 i).2) _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ => (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ((hK (ω.1 i).1).bd _) 2)).trans ?_
  simp

theorem ter_four (ch : Chan π h) (hρ : Sph ρ) (hp : 0 < p) (p1 : p < 1) (hn : 0 < n) (L : ℝ) {K : ℝ} (hK : ∀ m, BL (ks h h1 p m) K K) (ω : Dt S E n) :
    ter h h1 p L ch ρ n t ω ^ 4 ≤ 8 * K ^ 4 * ((n : ℝ)⁻¹) ^ 2 * ‖dx ω‖ ^ 4 + 8 * L ^ 4 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set v := dm ch ρ n t ω with hv
  have a1 := kvv_sq hK ω v
  have a2 : ‖((1 - p) / n) • kvv h h1 p ω v‖ ^ 4 ≤ K ^ 4 * ((n : ℝ)⁻¹) ^ 2 * ‖dx ω‖ ^ 4 := by
    have e0 : 0 ≤ (1 - p) / n := div_nonneg (by linarith) n0.le
    have e1 : (1 - p) / n ≤ (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    rw [norm_smul, Real.norm_of_nonneg e0, mul_pow]
    have a3 := pow_le_pow_left₀ (sq_nonneg _) a1 2
    rw [← pow_mul] at a3
    calc _ ≤ ((n : ℝ)⁻¹) ^ 4 * (‖dx ω‖ ^ 2 * (n * K ^ 2)) ^ 2 := mul_le_mul (pow_le_pow_left₀ e0 e1 4) a3 (by positivity) (by positivity)
      _ = _ := by field_simp
  have a4 : ‖L • v‖ ^ 4 ≤ L ^ 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, show |L| ^ 4 = L ^ 4 from (by decide : Even 4).pow_abs L]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (dm_norm ch _ _ hρ ω))
  have a5 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (((1 - p) / n) • kvv h h1 p ω v) (L • v)) 4
  have a6 := a5.trans (four_add _ _)
  have e : ter h h1 p L ch ρ n t ω = ‖((1 - p) / n) • kvv h h1 p ω v - L • v‖ := rfl
  rw [e]
  linarith

/-- A bound for the second moment of the error by its first moment. -/
theorem ter_two (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hp : 0 < p) (p1 : p < 1) (hn : 0 < n) {κ L : ℝ} (hκ : (1 - p) * κ = p * L) {K : ℝ} (hK : ∀ m, BL (ks h h1 p m) K K)
    {B a e : ℝ} (ha : 0 < a) (h4 : Mb (dl ch ρ n t) (fun ω => ‖dx ω‖ ^ 4) (B * (n : ℝ) ^ 2)) (he : ∫ ω, ‖(p / n) • kg h1 p ch ρ n t ω - κ • dm ch ρ n t ω‖ ∂(dl ch ρ n t) ≤ e) :
    Mb (dl ch ρ n t) (fun ω => ter h h1 p L ch ρ n t ω ^ 2) (a⁻¹ * ((1 - p) / p * e) + a ^ 2 * (8 * (K ^ 4 * B + L ^ 4))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have := dl_prob ch n t hρ
  have mY := ter_meas (n := n) (t := t) T ch hρ p1 L
  have Y0 (ω) : 0 ≤ ter h h1 p L ch ρ n t ω := norm_nonneg _
  have q0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp.le
  have b4 : Mb (dl ch ρ n t) (fun ω => ter h h1 p L ch ρ n t ω ^ 4) (8 * (K ^ 4 * B + L ^ 4)) := by
    refine (((h4.cmul (a := 8 * K ^ 4 * ((n : ℝ)⁻¹) ^ 2) (by positivity)).add (Mb.const (8 * L ^ 4))).mono (mY.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun ω => pow_nonneg (Y0 ω) 4)
      (Eventually.of_forall fun ω => ter_four ch hρ hp p1 hn L hK ω)).le (le_of_eq ?_)
    field_simp
  have b1 : Mb (dl ch ρ n t) (ter h h1 p L ch ρ n t) ((1 - p) / p * e) := by
    have i : Integrable (ter h h1 p L ch ρ n t) (dl ch ρ n t) := by
      refine ((b4.1.add (integrable_const 1)).mono' mY.aestronglyMeasurable (Eventually.of_forall fun ω => ?_))
      rw [Real.norm_of_nonneg (Y0 ω), Pi.add_apply]
      nlinarith [sq_nonneg (ter h h1 p L ch ρ n t ω ^ 2 - 1 / 2), sq_nonneg (ter h h1 p L ch ρ n t ω - 1 / 2)]
    refine ⟨i, ?_⟩
    rw [integral_congr_ae (Eventually.of_forall (ter_eq ch hκ hp p1)), integral_const_mul]
    exact mul_le_mul_of_nonneg_left he q0
  exact ((b1.cmul (a := a⁻¹) (by positivity)).add (b4.cmul (sq_nonneg a))).mono (mY.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => sq_nonneg _)
    (Eventually.of_forall fun ω => sq_le_14 ha (Y0 ω))
end

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p)
include T hl hu hp

/-- The error in the equation of the posterior mean is small in mean square. -/
theorem ter_sq {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    Mb (dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) (fun ω => ter h h1 p (l + ∫ x, x ∂(tau π h h1 h2 p)) ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω ^ 2) ε := by
  have p1 := hu.mem.2
  obtain ⟨K, K0, hK⟩ := T.ks_bl p1
  obtain ⟨B, B0, hB⟩ := T.toTam.op_mom ch hl 2
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  have hκ := T.kap ch hl hu hp
  set κ := lm π h p fun m u => sc h h1 p m u * rg h h1 p m u with hκd
  set D := 8 * (K ^ 4 * B + L ^ 4) with hD
  have D0 : 0 ≤ D := by positivity
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, a ^ 2 * D ≤ ε / 2 := by
    refine ⟨√(ε / (2 * (D + 1))), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set q := (1 - p) / p with hq
  have q0 : 0 < q := div_pos (by linarith) hp
  filter_upwards [T.tan_lim ch hl hu (by positivity : 0 < a * ε / (2 * q))] with s hs
  filter_upwards [hs, hB, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k k1 k2 k3 k4
  have d1 : 1 ≤ k.1 := by exact_mod_cast k3
  have n1 : 1 ≤ k.2 := by exact_mod_cast k4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  refine (ter_two T ch sphU_sph hp p1 n1 hκ (fun m => (hK m).1) a0 (k2 (sst (Ed k.1) s)) k1).le ?_
  have : a⁻¹ * ((1 - p) / p * (a * ε / (2 * q))) = ε / 2 := by rw [← hq]; field_simp
  rw [this]; linarith

/-- **Mean square length of the gradient at the auxiliary vector.** -/
theorem tg_z {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    Mb (Pz h1 h2 p ch (l + ∫ x, x ∂(tau π h h1 h2 p)) b z) (fun q => ‖pp q.2 (kvv h h1 p q.1 q.2)‖ ^ 2) ((1 + ε) * ((z.2.2.2 : ℝ) ^ 2 * (z.1 ^ 2 / (1 - p) ^ 2))) := by
  have p1 := hu.mem.2
  obtain ⟨K, K0, hK⟩ := T.ks_bl p1
  obtain ⟨B3, B30, hB3⟩ := T.op_z ch hl 3
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  have n4 := m4_nn
  set η := ε / 2 with hη
  have η0 : 0 < η := by positivity
  set θ := ε / (8 * (1 + η⁻¹)) with hθ
  have θ0 : 0 < θ := by positivity
  set D := K ^ 2 * (b⁻¹) ^ 4 * m4 * B3 * (2 / l) with hD
  have D0 : 0 ≤ D := by positivity
  filter_upwards [Zg_ev hl, hB3, r_le_one, small_r (l := l) θ0 D, Ft_rs (l := l) (P := fun r s k => Mb (dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) (fun ω => ter h h1 p L ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω ^ 2) (θ * r ^ 2))
    (fun r hr => T.ter_sq ch hl hu hp (by positivity))] with z g k3 r1 r2 kt
  have n0 := g.n0
  have d0 := g.d0
  have r0 := g.r0
  have hρ := g.sph
  have q0 : 0 < 1 - p := by linarith
  have pr := T.Pz_prob ch hl hu (L := L) hb g
  have i1 := T.P1_Adl ch hρ p1 L hb g.R0 (n := z.2.2.2) (t := sst (Ed z.2.2.1) z.2.1)
  have i2 := T.Pz_fst ch hl hu (L := L) hb g kt
  have i3 := T.P1_four ch hρ p1 L hb g.R0 (n := z.2.2.2) (t := sst (Ed z.2.2.1) z.2.1) k3
  have i4 := (((i1.cmul (a := 1 + η) (by positivity)).add (((i2.add ((i3.cmul (a := (z.2.2.2 : ℝ)⁻¹ ^ 2) (by positivity)).cmul (sq_nonneg K))).cmul (a := 2) (by norm_num)).cmul (a := 1 + η⁻¹) (by positivity)))).cmul (a := (z.2.2.2 / (1 - p)) ^ 2) (sq_nonneg _)
  refine (i4.mono ?_ (Eventually.of_forall fun q => sq_nonneg _) (Eventually.of_forall fun q => ?_)).le ?_
  · have m1 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => kvv h h1 p q.1 q.2 := by
      refine Finset.measurable_fun_sum _ fun i _ => ?_
      have m2 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => ((q.1.1 i).1, ⟪(q.1.1 i).2, q.2⟫) := Measurable.prodMk (by fun_prop) (Measurable.inner (by fun_prop) (by fun_prop))
      have m3 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => ks h h1 p (q.1.1 i).1 ⟪(q.1.1 i).2, q.2⟫ := Measurable.comp (g := Function.uncurry (ks h h1 p)) (T.ks_meas p1) m2
      exact m3.smul (by fun_prop)
    have m4 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => pp q.2 (kvv h h1 p q.1 q.2) := pp_meas.comp (measurable_snd.prodMk m1)
    exact (m4.norm.pow_const 2).aestronglyMeasurable
  · have j1 := T.kv_exp ch p1 hp.le g.n1 L K0 (fun m => (hK m).2) q (ρ := sphU (Ed z.2.2.1)) (t := sst (Ed z.2.2.1) z.2.1)
    have j2 : ‖pp q.2 (kvv h h1 p q.1 q.2)‖ ≤ z.2.2.2 / (1 - p) * (‖AA h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) L q.1 (dl' ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) q)‖ +
        ter h h1 p L ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) q.1 +
        √(K ^ 2 * ((z.2.2.2 : ℝ)⁻¹ ^ 2 * (‖dx q.1‖ ^ 2 * ∑ i, ⟪(q.1.1 i).2, dl' ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) q⟫ ^ 4)))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ q0]; linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) j2 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ((sum_sq3 η0).trans (le_of_eq ?_)) (sq_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
  · have R2 := g.R2
    have e1 : rz z ^ 2 * (Module.finrank ℝ (Ed z.2.2.1) : ℝ) = z.1 ^ 2 := by rw [ed_dim, R2]
    have e2 : K ^ 2 * ((z.2.2.2 : ℝ)⁻¹ ^ 2 * (rz z ^ 4 * (b⁻¹) ^ 4 * m4 * Module.finrank ℝ (Ed z.2.2.1) * (B3 * (z.2.2.2 : ℝ) ^ 3))) ≤ θ * z.1 ^ 2 := by
      have a1 : K ^ 2 * ((z.2.2.2 : ℝ)⁻¹ ^ 2 * (rz z ^ 4 * (b⁻¹) ^ 4 * m4 * Module.finrank ℝ (Ed z.2.2.1) * (B3 * (z.2.2.2 : ℝ) ^ 3))) = K ^ 2 * (b⁻¹) ^ 4 * m4 * B3 * (z.2.2.2 / z.2.2.1) * (rz z ^ 2 * z.2.2.1) ^ 2 := by
        rw [ed_dim]; field_simp
      have a2 : (z.2.2.2 : ℝ) / z.2.2.1 ≤ 2 / l := by
        rw [div_le_div_iff₀ d0 hl]; linarith [g.low]
      rw [a1, R2]
      calc _ ≤ K ^ 2 * (b⁻¹) ^ 4 * m4 * B3 * (2 / l) * (z.1 ^ 2) ^ 2 := by gcongr
        _ = D * z.1 * z.1 * z.1 ^ 2 := by rw [hD]; ring
        _ ≤ θ * 1 * z.1 ^ 2 := by gcongr
        _ = _ := by ring
    rw [e1]
    have e3 : (1 + η⁻¹) * (2 * (θ * z.1 ^ 2 + θ * z.1 ^ 2)) = η * z.1 ^ 2 := by rw [hθ]; field_simp; rw [hη]; ring
    calc _ ≤ (z.2.2.2 / (1 - p)) ^ 2 * ((1 + η) * z.1 ^ 2 + (1 + η⁻¹) * (2 * (θ * z.1 ^ 2 + θ * z.1 ^ 2))) := by gcongr
      _ = (1 + ε) * ((z.2.2.2 : ℝ) ^ 2 * (z.1 ^ 2 / (1 - p) ^ 2)) := by rw [e3, hη]; field_simp; ring
end Smo
end Full
