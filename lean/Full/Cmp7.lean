import Full.Cmp6
/-! **The determinant of the data matrix**: its mean is at most the value for independent weights. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem Fd_crude {d n : ℕ} (hn : 0 < n) {l : ℝ} (hd : (d : ℝ) ≤ 2 * l * n) {b : ℝ} (hb : 0 < b) (L : ℝ) {K : ℝ} (K0 : 0 ≤ K) {s : Fin n → ℝ} (hs : ∀ i, |s i| ≤ K) :
    Fd (Ed d) b L s ≤ 2 * l * ((|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * K) * n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have r := rows_int (E := Ed d) (n := n)
  have i2 : Integrable (fun y : Fin n → Ed d => Module.finrank ℝ (Ed d) * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * ∑ i, ‖y i‖ ^ 2))) (Measure.pi fun _ : Fin n => stdGaussian (Ed d)) :=
    (integrable_const _).add (((r.1.const_mul K).const_mul _).const_mul _)
  have h1 := integral_mono (Fd_int (E := Ed d) hb L s) i2 fun y => (le_abs_self _).trans (Ph_abs hb L hs y)
  refine h1.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * K)).trans (le_of_eq (by ring))))
  rw [integral_add (integrable_const _) (((r.1.const_mul K).const_mul _).const_mul _)]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, r.2, ed_dim]
  field_simp

/-- From the good event to all lists of marks. -/
theorem good_bad {F G Cf θ n : ℝ} (hθ : 0 < θ) (n0 : 0 ≤ n) (J : ℕ) (y : ℕ → ℝ) (y0 : ∀ j, 0 ≤ y j) (h1 : (∀ j < J, y j ≤ θ) → F ≤ G * n) (h2 : F ≤ Cf * n) :
    F ≤ G * n + (|Cf| + |G|) * n * (θ⁻¹ * ∑ j ∈ Finset.range J, y j) := by
  have s0 : 0 ≤ ∑ j ∈ Finset.range J, y j := Finset.sum_nonneg fun j _ => y0 j
  by_cases hg : ∀ j < J, y j ≤ θ
  · have := h1 hg
    have : 0 ≤ (|Cf| + |G|) * n * (θ⁻¹ * ∑ j ∈ Finset.range J, y j) := by positivity
    linarith
  · push Not at hg
    obtain ⟨j, hj, hj'⟩ := hg
    have h3 : θ ≤ ∑ j ∈ Finset.range J, y j := hj'.le.trans (Finset.single_le_sum (f := y) (fun j _ => y0 j) (Finset.mem_range.mpr hj))
    have h4 : 1 ≤ θ⁻¹ * ∑ j ∈ Finset.range J, y j := by rw [inv_mul_eq_div, le_div_iff₀ hθ]; linarith
    have h5 : (|Cf| + |G|) * n ≤ (|Cf| + |G|) * n * (θ⁻¹ * ∑ j ∈ Finset.range J, y j) := le_mul_of_one_le_right (by positivity) h4
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self Cf) n0
    have h7 := mul_le_mul_of_nonneg_right (neg_abs_le G) n0
    linarith

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p)
include T hl hu hp

/-- Mean over the first marginal of the coupling. -/
theorem Fd_z {b : ℝ} (hb : 0 < b) (b1 : b ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    ∀ (Γ : Measure ((Sb S (Ed z.2.2.1) z.2.2.2 × (Fin z.2.2.2 → Ed z.2.2.1)) × (Fin z.2.2.2 → Ed z.2.2.1))) (α' : Measure (Sb S (Ed z.2.2.1) z.2.2.2)) (V : ℝ),
      Cpl Γ α' (Pz h1 h2 p ch (l + ∫ x, x ∂(tau π h h1 h2 p)) b z) V →
      ∫ a, Fd (Ed z.2.2.1) b (l + ∫ x, x ∂(tau π h h1 h2 p)) (fun i => tv (xs h h1 h2 p a i)) ∂α' ≤ (Vl (tau π h h1 h2 p) l + 2 * b + ε) * z.2.2.2 := by
  have := ch.prob
  have := mark_nonempty π
  have := T.tau_prob (p := p) ch
  have p1 := hu.mem.2
  obtain ⟨K, W⟩ := T.wk p1 hp.le
  obtain ⟨K', K0', hK'⟩ := T.x_rng p1 hp.le
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  set τ := tau π h h1 h2 p with hτ
  obtain ⟨J, η, η0, θ, θ0, hv⟩ := val (τ := τ) T.ratio_pos K0' hl (T.tau_rng hK') (T.tau_sq ch hl hu hp) hb b1 (half_pos hε)
  obtain ⟨Cf, hCf⟩ : ∃ Cf, Cf = 2 * l * ((|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * K) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Vl τ l + 2 * b + ε / 2 := ⟨_, rfl⟩
  set ε1 := θ * ε / (2 * (|Cf| + |G| + 1) * (J + 1)) with hε1
  have e10 : 0 < ε1 := by positivity
  filter_upwards [Zg_ev hl, Ft_k hv, (eventually_all_finset (Finset.range J)).mpr fun j _ => T.ramp_z ch hl hu L hb hp.le j K' η0 e10] with z g hv' hr Γ α' V H
  have := H.pa
  have n0 := g.n0
  have hsum := Mb.sum fun j (hj : j ∈ Finset.range J) => hr j hj Γ α' V H
  have hB := (Mb.const (μ := α') (G * z.2.2.2)).add ((hsum.cmul (a := θ⁻¹) (by positivity)).cmul (a := (|Cf| + |G|) * z.2.2.2) (by positivity))
  have iF := (W.ind_mean (T.xs_meas (E := Ed z.2.2.1) (n := z.2.2.2) p1) hb L (α' := α')).1.integral_prod_left
  have pt (a : Sb S (Ed z.2.2.1) z.2.2.2) := good_bad (F := Fd (Ed z.2.2.1) b L fun i => tv (xs h h1 h2 p a i)) (G := G) (Cf := Cf) θ0 n0.le J
    (fun j => |(∑ i, rp j ((xs h h1 h2 p a i - -K') / η)) / z.2.2.2 - ∫ x, rp j ((x - -K') / η) ∂τ|) (fun j => abs_nonneg _) (fun hy => by
      rw [hG]
      refine hv' (fun i => xs h h1 h2 p a i) (fun i => (hK' _ _).1) (fun i => (hK' _ _).2) fun j hj => ?_
      have := hy j hj
      have e : (∑ i, rp j ((xs h h1 h2 p a i - -K') / η)) / z.2.2.2 - ∫ x, rp j ((x - -K') / η) ∂τ = (∑ i, rp j ((xs h h1 h2 p a i - -K') / η) - z.2.2.2 * ∫ x, rp j ((x - -K') / η) ∂τ) / z.2.2.2 := by field_simp
      rwa [e, abs_div, abs_of_pos n0, div_le_iff₀ n0] at this)
    (by rw [hCf]; exact Fd_crude g.n1 g.up hb L W.K0 fun i => W.bd _ _)
  refine ((integral_mono iF hB.1 pt).trans hB.2).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : (|Cf| + |G|) * z.2.2.2 * (θ⁻¹ * (J * ε1)) = ε / 2 * z.2.2.2 * (((|Cf| + |G|) / (|Cf| + |G| + 1)) * (J / (J + 1))) := by rw [hε1]; field_simp
  have m1 : (|Cf| + |G|) / (|Cf| + |G| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have m2 : (J : ℝ) / (J + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have m3 := mul_le_of_le_one_right (by positivity : 0 ≤ ε / 2 * (z.2.2.2 : ℝ)) (mul_le_one₀ m1 (by positivity) m2)
  have e3 : (Vl τ l + 2 * b + ε) * z.2.2.2 = G * z.2.2.2 + ε / 2 * z.2.2.2 := by rw [hG]; ring
  rw [e2, e3]
  linarith

/-- **The determinant of the data matrix.** -/
theorem det_lim {b : ℝ} (hb : 0 < b) (b1 : b ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    Mb (Mz ch z) (fun ω => Ph b (AA h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) (l + ∫ x, x ∂(tau π h h1 h2 p)) ω)) ((Vl (tau π h h1 h2 p) l + 2 * b + ε) * z.2.2.2) := by
  have := ch.prob
  have := mark_nonempty π
  have p1 := hu.mem.2
  obtain ⟨K, W⟩ := T.wk p1 hp.le
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  obtain ⟨B1, B10, hB1⟩ := T.op_z ch hl 1
  obtain ⟨B3, B30, hB3⟩ := T.op_z ch hl 3
  obtain ⟨η, η0, r, r0, ε3, e30, ε4, e40, N, hN⟩ := erc_small hl hb W.K0 B10 B30 (half_pos hε)
  filter_upwards [Zg_ev hl, hB1, hB3, T.cpl_z ch hl hu L hb hp.le e30, T.wz_small ch hl hu (L := L) hb e40, T.Fd_z ch hl hu hp hb b1 (half_pos hε), Ft_k (Rg.rows.eventually_ge_atTop N)] with z g q1 q3 qc qw qF qN
  simp only [mul_one, pow_one] at q1
  obtain ⟨Γ, α', H⟩ := qc
  have pk := T.axk_prob (n := z.2.2.2) (t := sst (Ed z.2.2.1) z.2.1) ch g.sph p1 L hb g.R0
  have pd := dl_prob ch z.2.2.2 (sst (Ed z.2.2.1) z.2.1) g.sph
  have h1 := T.cmp_int ch g.sph p1 L hb W g.n1 η0 r0 (Measure.fst_compProd _ _) H q1 q3 qw
  refine ⟨(T.Ph_crude ch g.sph p1 L hb W q1).1, h1.trans ?_⟩
  have h2 := qF Γ α' _ H
  have h3 := hN z.2.2.1 z.2.2.2 ε4 (ε3 * (z.2.2.2 : ℝ) ^ 2) g.n0 g.up qN le_rfl le_rfl
  have h4 := mul_le_mul_of_nonneg_left h3 g.n0.le
  rw [ed_dim]
  linarith
end Smo
end Full
