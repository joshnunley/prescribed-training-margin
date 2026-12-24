import Full.Gi11
/-! **Row prediction for the experiment**, `p > 0`: choice of the constants. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ}
variable [Fintype S] [MeasurableSingletonClass S]

theorem Nice.sgf {s : ℝ} (hs : s = 1 ∨ s = -1) (hH : Nice H K) : Nice (sgf s H) K := by
  rcases hs with rfl | rfl
  · rw [sgf_one]; exact hH
  · rw [sgf_neg]; exact hH.ngf

theorem sgf_meas (s : ℝ) (mχ : Measurable (Function.uncurry χ)) : Measurable (Function.uncurry (sgf s χ)) :=
  mχ.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, s * q.2))

theorem Lm_sgf (ch : Chan π h) {s : ℝ} (hs : s = 1 ∨ (s = -1 ∧ Sy π h)) (hp : p ∈ Icc (0:ℝ) 1) : Lm π h (sgf s χ) (sgf s H) p = Lm π h χ H p := by
  rcases hs with rfl | ⟨rfl, hS⟩
  · rw [sgf_one, sgf_one]
  · rw [sgf_neg, sgf_neg]; exact Lm_neg ch hS hp.1 hp.2

/-- The bad events of one orientation. -/
theorem ori_ev (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hH : Nice H K) (hθ : Nice θ 1) (hp : p ∈ Icc (0:ℝ) 1) {e P ε : ℝ} (he : 0 < e) (hP : 0 < P) (hε : 0 < ε)
    (L1 : Lm π h χ H p ≤ e * P / 3) (L2 : Lm π h (fun _ _ => 0) θ p ≤ e * P / 3) {s : ℝ} (hs : s = 1 ∨ (s = -1 ∧ Sy π h)) : ∃ ζ > 0, ∃ N : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0), N ≤ n → ov M.chan ρ n t p ≤ ζ →
      (∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S E (n + 1) × Ξ → Fin (n + 1) → ℝ), Measurable c → (∀ x, ∑ i, c x i ^ 2 ≤ ((n + 1 : ℕ) : ℝ)) →
        ((jd M.chan ρ (n + 1) t).prod κ) {x | ε ^ 2 < fa1 M.chan ρ (n + 1) t (sgf s χ) (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2} ≤ ENNReal.ofReal e) ∧
      dl M.chan ρ (n + 1) t {ω | P < Pf M.chan ρ (n + 1) t (sgf s χ) (sgf s H) ω} ≤ ENNReal.ofReal e ∧ dl M.chan ρ (n + 1) t {ω | P < Pf M.chan ρ (n + 1) t (fun _ _ => 0) (sgf s θ) ω} ≤ ENNReal.ofReal e := by
  have hs' : s = 1 ∨ s = -1 := hs.imp id fun h => h.1
  obtain ⟨ζ1, z1, N, h1⟩ := fa_bad (p := p) M (sgf_meas s mχ) (fun m x => bχ m (s * x)) hK he hε
  obtain ⟨ζ2, z2, h2⟩ := pf_bad M (sgf_meas s mχ) (fun m x => bχ m (s * x)) (hH.sgf hs') hp he hP (by rw [Lm_sgf M.chan hs hp]; exact L1)
  have L3 : Lm π h (fun _ _ => 0) (sgf s θ) p ≤ e * P / 3 := by
    have := Lm_sgf (χ := fun _ _ => 0) (H := θ) M.chan hs hp
    rw [show sgf s (fun (_ : S) (_ : ℝ) => (0:ℝ)) = fun _ _ => 0 from rfl] at this
    rw [this]; exact L2
  obtain ⟨ζ3, z3, h3⟩ := pf_bad (χ := fun _ _ => 0) M (by unfold Function.uncurry; exact measurable_const) (fun m x => by rw [abs_zero]; exact zero_le_one) (hθ.sgf hs') hp he hP L3
  refine ⟨min ζ1 (min ζ2 ζ3), by positivity, N, fun E _ _ _ _ _ ρ hρ n t hn ho => ⟨h1 E ρ hρ n t hn (ho.trans (min_le_left _ _)), h2 E ρ hρ n t (ho.trans ((min_le_right _ _).trans (min_le_left _ _))),
    h3 E ρ hρ n t (ho.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

/-- The arithmetic of the constants. -/
theorem row_num {A A' W Q ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (hW : W * (2 * K) = (ε / 2) ^ 2) {δ : ℝ} (hδ : δ * (2 * (Q * (A + 2 * K * A') + 1)) ≤ W) (δ0 : 0 ≤ δ) {P : ℝ} (hP : P * (4 * (1 + 2 * K)) = W) :
    ε / 2 + √(2 * K * (P + (P + A * (Q * δ)) + 2 * K * (P + (P + A' * (Q * δ))))) ≤ ε := by
  have h1 : P + (P + A * (Q * δ)) + 2 * K * (P + (P + A' * (Q * δ))) ≤ W := by
    have e : P + (P + A * (Q * δ)) + 2 * K * (P + (P + A' * (Q * δ))) = W / 2 + δ * (Q * (A + 2 * K * A')) := by rw [← hP]; ring
    rw [e]; linarith
  have h2 : 2 * K * (P + (P + A * (Q * δ)) + 2 * K * (P + (P + A' * (Q * δ)))) ≤ (ε / 2) ^ 2 := by
    rw [← hW, mul_comm W]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity)] at h3
  linarith

/-- **Row prediction for the experiment, `p > 0`.** -/
theorem row_lim (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 < K) (mk : Measurable (Function.uncurry k)) (bk : ∀ m y, |k m y| ≤ K) (hk : ∀ m b, k m (Rc h p m b / √p) = Kc h χ p m b)
    (hl : 0 < l) (hU : Uni (Psi π h) l p) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in Rg l, ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S (Ed g.1) g.2 × Ξ → Fin g.2 → ℝ), Measurable c →
      (∀ x, ∑ i, c x i ^ 2 ≤ (g.2:ℝ)) → ((jd M.chan (sphU (Ed g.1)) g.2 0).prod κ) {q | ε < |prs M.chan χ k (c (q.1.2, q.2)) q.1.1 q.1.2|} ≤ ENNReal.ofReal ε := by
  have p1 := hU.mem.2
  have s0 := Real.sqrt_pos.mpr hp
  have pI : p ∈ Icc (0:ℝ) 1 := ⟨hp.le, p1.le⟩
  obtain ⟨e, e0, he⟩ : ∃ e > 0, 10 * e = ε := ⟨ε / 10, by positivity, by ring⟩
  obtain ⟨W, W0, hW⟩ : ∃ W > 0, W * (2 * K) = (ε / 2) ^ 2 := ⟨(ε / 2) ^ 2 / (2 * K), by positivity, by field_simp⟩
  obtain ⟨P, P0, hP⟩ : ∃ P > 0, P * (4 * (1 + 2 * K)) = W := ⟨W / (4 * (1 + 2 * K)), by positivity, by field_simp⟩
  obtain ⟨H, θ, NH, Nθ, -, near, L1, L2⟩ := build M mχ bχ hK.le hp p1 mk bk hk (show 0 < e * P / 3 by positivity)
  obtain ⟨A, A0, hA⟩ := NH.mod P P0
  obtain ⟨A', A0', hA'⟩ := Nθ.mod P P0
  obtain ⟨B0, B00, hB⟩ := op_jd M.chan hl
  obtain ⟨B, Bp, hB'⟩ : ∃ B > 0, B0 / B ≤ e := ⟨(B0 + 1) / e, by positivity, by rw [div_le_iff₀ (by positivity)]; field_simp; linarith⟩
  set Q := √B with hQ
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, δ * (2 * (Q * (A + 2 * K * A') + 1)) ≤ W := ⟨W / (2 * (Q * (A + 2 * K * A') + 1)), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r > 0, r ≤ δ / 2 ∧ r ≤ √p / 4 ∧ r ^ 2 ≤ e := by
    refine ⟨min (δ / 2) (min (√p / 4) √e), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have := pow_le_pow_left₀ (by positivity) ((min_le_right (δ / 2) (min (√p / 4) √e)).trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt e0.le] at this
  have rs : √(r ^ 2) = r := Real.sqrt_sq r0.le
  set ε2 := min e (√p / 4) with hε2
  have ε20 : 0 < ε2 := by positivity
  set D := √p * (δ / 2) with hD
  have D0 : 0 < D := by positivity
  have gap : √(r ^ 2) + ε2 < √p := by rw [rs]; linarith [min_le_right e (√p / 4)]
  have fin : ε / 2 + √(2 * K * (P + (P + A * (Q * (D / √p + √(r ^ 2)))) + 2 * K * (P + (P + A' * (Q * (D / √p + √(r ^ 2))))))) ≤ ε := by
    have x : D / √p + √(r ^ 2) ≤ δ := by rw [rs, hD, mul_div_cancel_left₀ _ s0.ne']; linarith
    have x0 : 0 ≤ D / √p + √(r ^ 2) := by positivity
    exact row_num hK hε hW ((mul_le_mul_of_nonneg_right x (by positivity)).trans hδ) x0 hP
  obtain ⟨ζ1, z1, N1, ev1⟩ := ori_ev (ε := ε / 2) M mχ bχ hK.le NH Nθ pI e0 P0 (by positivity) L1 L2 (s := 1) (Or.inl rfl)
  obtain ⟨ζ2, z2, N2, ev2⟩ : ∃ ζ > 0, ∃ N : ℕ, Sy π h → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0), N ≤ n → ov M.chan ρ n t p ≤ ζ →
      (∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S E (n + 1) × Ξ → Fin (n + 1) → ℝ), Measurable c → (∀ x, ∑ i, c x i ^ 2 ≤ ((n + 1 : ℕ) : ℝ)) →
        ((jd M.chan ρ (n + 1) t).prod κ) {x | (ε / 2) ^ 2 < fa1 M.chan ρ (n + 1) t (sgf (-1) χ) (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2} ≤ ENNReal.ofReal e) ∧
      dl M.chan ρ (n + 1) t {ω | P < Pf M.chan ρ (n + 1) t (sgf (-1) χ) (sgf (-1) H) ω} ≤ ENNReal.ofReal e ∧ dl M.chan ρ (n + 1) t {ω | P < Pf M.chan ρ (n + 1) t (fun _ _ => 0) (sgf (-1) θ) ω} ≤ ENNReal.ofReal e := by
    by_cases hS : Sy π h
    · obtain ⟨ζ, z, N, ev⟩ := ori_ev (ε := ε / 2) M mχ bχ hK.le NH Nθ pI e0 P0 (by positivity) L1 L2 (s := -1) (Or.inr ⟨rfl, hS⟩)
      exact ⟨ζ, z, N, fun _ => ev⟩
    · exact ⟨1, one_pos, 0, fun hh => absurd hh hS⟩
  obtain ⟨s, h1, h2, h3, h4⟩ := ((ga_lim M.chan hl hU hp (show 0 < r ^ 2 by positivity)).and ((al_lim M.chan hl hU hp ε20).and ((ov_lim M.chan hl hU (show 0 < e * D by positivity)).and
    (ov_lim M.chan hl hU (show 0 < min ζ1 ζ2 by positivity))))).exists
  filter_upwards [h1, h2, h3, Rg.pred.eventually h4, hB, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop ((N1 + N2 + 1 : ℕ) : ℝ)] with g g1 g2 g3 g4 g5 d1 n1 Ξ _ κ _ c mc hc
  obtain ⟨d, n⟩ := g
  have n1 : N1 + N2 + 1 ≤ n := by exact_mod_cast n1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at g4
  have : Nonempty (Fin d) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed d)
  have := jd_prob M.chan hρ (m + 1) (sst (Ed d) s)
  have := dl_prob M.chan (m + 1) (sst (Ed d) s) hρ
  obtain ⟨b0, hb0⟩ := exists_ne (0 : Ed d)
  have mp : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have R := row_core (t := sst (Ed d) s) (b0 := b0) (ε := ε / 2) (ε' := ε) (e := e) M.chan (Nat.succ_pos m) hp p1.le hK.le mχ bχ mk bk hA hA' A0 A0' near gap e0.le (by positivity) fin ((g1 b0 hb0).trans (ENNReal.ofReal_le_ofReal r3))
    (g2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) (((dv_mb M.chan hρ (m + 1) (sst (Ed d) s) p).le g3 |>.mk (fun _ => dv_nonneg _ _) D0).trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))))
    (((g5 (sst (Ed d) s)).mk (fun _ => sq_nonneg _) (show 0 < B * ((m + 1 : ℕ) : ℝ) by positivity)).trans (ENNReal.ofReal_le_ofReal (by rw [mul_div_mul_right _ _ mp.ne']; exact hB'))) ?_ Ξ κ c mc hc
  · rw [he] at R; exact R
  · rintro s' (rfl | ⟨rfl, hS⟩)
    · exact ev1 (Ed d) (sphU (Ed d)) hρ m _ (by omega) (g4.trans (min_le_left _ _))
    · exact ev2 hS (Ed d) (sphU (Ed d)) hρ m _ (by omega) (g4.trans (min_le_right _ _))
end Full
