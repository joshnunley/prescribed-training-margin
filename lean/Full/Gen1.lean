import Full.Refg
/-! Smooth channels near a given one, and comparison of two reference matrices. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {g h h1 h2 f1 f2 f3 : S → ℝ → ℝ} {p c C Λ l ε θ M2 M3 : ℝ}

theorem psi_le_one (ch : Chan π h) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : Psi π h q ≤ ∫ p : S × ℝ, klFun (h p.1 p.2) ∂(π.prod g1) := by
  have := ch.prob
  refine (ch.psi_mono hq ⟨zero_le_one, le_rfl⟩ hq.2).trans (le_of_eq ?_)
  have i : Integrable (fun p : S × ℝ => klFun (h p.1 p.2)) (π.prod g1) := ch.ent
  rw [integral_prod _ i]
  simp [Psi, gm]

/-- Entropy functions of the auxiliary channels. -/
theorem Dc.psi (D : Dc π h g θ f1 f2 f3 ε M2 M3) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) [IsProbabilityMeasure π] :
    |Psi (π.prod (bm θ)) (fg f1 f2) q - Psi π h q| ≤ 4 * ε ∧ |Psi (π.prod (bm θ)) (fg f1 fun _ _ => 1) q - Psi π h q| ≤ 4 * ε ∧
      |Psi (π.prod (bm θ)) (fg f1 f3) q - Psi π h q| ≤ 4 * ε ∧ |Psi π g q - Psi π h q| ≤ 4 * ε := by
  obtain ⟨c1, c2, c3, t0, t1, -, hbe, rfl, rfl, k2, k3, -⟩ := D
  have a1 := abs_le.mp (mx_psi c1 c2 t0 t1 hq)
  have a2 := abs_le.mp (mx_psi c1 c3 t0 t1 hq)
  have b1 := fg_psi c1 c2 t0.le t1.le hq
  have b2 := fg_psi c1 one_chan t0.le t1.le hq
  have b3 := fg_psi c1 c3 t0.le t1.le hq
  rw [one_psi, mul_zero, add_zero] at b2
  have d1 := mul_nonneg t0.le (c2.psi_nn q)
  have d2 := mul_nonneg t0.le (c3.psi_nn q)
  have e1 := (mul_le_mul_of_nonneg_left (psi_le_one c2 hq) t0.le).trans k2
  have e2 := (mul_le_mul_of_nonneg_left (psi_le_one c3 hq) t0.le).trans k3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Smooth channels near a given one.** -/
theorem near_smo (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {κ : ℝ} (hκ : 0 < κ) : ∃ g g1' g2' c C Λ p' θ f1 f2 f3 M2 M3, Smo g g1' g2' c C Λ ∧ Chan π g ∧ Uni (Psi π g) l p' ∧ |p' - p| ≤ κ ∧
    Dc π h g θ f1 f2 f3 κ M2 M3 := by
  have := ch.prob
  obtain ⟨η, η0, hη⟩ := Uni.stab ch.psi_cont ch.psi_mono hl hu hκ
  have k0 : 0 < min κ (η / 4) := by positivity
  obtain ⟨κ1, k1, hd⟩ := dec_lim ch k0
  obtain ⟨g, g1', g2', c, C, Λ, p', C', T, cg, hC, hp', D1, D2⟩ := apx ch hl k1
  obtain ⟨θ, f1, f2, f3, M2, M3, D⟩ := hd g C' cg hC D1 D2
  refine ⟨g, g1', g2', c, C, Λ, p', θ, f1, f2, f3, M2, M3, T, cg, hp', ?_, ?_⟩
  · refine (hη (Psi π g) (fun q hq => (D.psi hq).2.2.2.trans ?_) p' hp'.mem hp'.max).le
    linarith [min_le_right κ (η / 4)]
  · have z := min_le_left κ (η / 4)
    exact ⟨D.c1, D.c2, D.c3, D.t0, D.t1, D.te.trans z, D.hbe.trans z, D.e2, D.e3, D.k2.trans z, D.k3.trans z, D.b2, D.b3, D.m2, D.m3, D.mb.trans z⟩

theorem nv_prob (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (nv π h p) := by
  have := lw_prob ch h0 h1
  exact Measure.isProbabilityMeasure_map (Vt_meas ch.meas p).aemeasurable

/-- Second moment of the left vector for smooth channels. -/
theorem nv_sq (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) : ∫⁻ q, ENNReal.ofReal (q.2.2 ^ 2) ∂(nv π h p) = ENNReal.ofReal (l * p ^ 2 / (1 - p)) := by
  have := ch.prob
  have p1 := hu.mem.2
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  have m : Measurable fun q : S × ℝ × ℝ => ENNReal.ofReal (q.2.2 ^ 2) := by fun_prop
  have m2 : Measurable fun q : S × ℝ => ENNReal.ofReal ((Vt h p q).2.2 ^ 2) := m.comp (Vt_meas ch.meas p)
  rw [nv, lintegral_map m (Vt_meas ch.meas p), lw_lint ch.meas m2]
  have e := (T.order ch hl hu hp).1
  have mS : Measurable (Function.uncurry fun m u => sc h h1 p m u ^ 2) := (T.sc_meas p).pow_const 2
  have i1 := (lm_int (π := π) T.toTam ch.meas (B := K ^ 2) mS (fun m u => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have a1 : sc h h1 p m u ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [(abs_le.mp ((hK p m).1.bd u)).1]) (abs_le.mp ((hK p m).1.bd u)).2
    exact a1.trans (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg (u ^ 2)]))) p1.le).1
  have g0 (q : S × ℝ) : 0 ≤ gm (h q.1) p (√p * q.2) := integral_nonneg fun _ => ch.nn _ _
  have e2 : l * p ^ 2 / (1 - p) = p * lm π h p (fun m u => sc h h1 p m u ^ 2) := by rw [e]; ring
  rw [e2, lm, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (i1.const_mul p) (Eventually.of_forall fun q => mul_nonneg hp.le (mul_nonneg (g0 q) (sq_nonneg _)))]
  refine lintegral_congr fun q => ?_
  rw [T.vt_eq hp p1, ← ENNReal.ofReal_mul (sm_nn ch.nn _ _ _)]
  simp only
  rw [mul_pow, Real.sq_sqrt hp.le, show sm h p q.1 q.2 = gm (h q.1) p (√p * q.2) from rfl]
  congr 1; ring

/-- The left vector does not vanish. -/
theorem nv_ne [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) : ¬ ∀ᵐ q ∂(nv π h p), q.2.2 = 0 := by
  intro h0
  have p1 := hu.mem.2
  obtain ⟨κ, k0, H⟩ := nv_near ch hp p1 (show 0 < l * (p / 2) ^ 2 / 2 by positivity)
  obtain ⟨g, g1', g2', c, C, Λ, p', θ, f1, f2, f3, M2, M3, T, cg, hp', n1, D⟩ := near_smo ch hl hu (lt_min k0 (half_pos hp))
  have z := min_le_left κ (p / 2)
  have r1 : p / 2 ≤ p' := by linarith [(abs_le.mp (n1.trans (min_le_right _ _))).1]
  have r0 : 0 < p' := by linarith
  have r2 := hp'.mem.2
  obtain ⟨-, -, Γ, a, b, d, e⟩ := H g p' θ f1 f2 f3 M2 M3 ⟨D.c1, D.c2, D.c3, D.t0, D.t1, D.te.trans z, D.hbe.trans z, D.e2, D.e3, D.k2.trans z, D.k3.trans z, D.b2, D.b3, D.m2, D.m3, D.mb.trans z⟩ (n1.trans z)
  have m : Measurable fun q : S × ℝ × ℝ => ENNReal.ofReal (q.2.2 ^ 2) := by fun_prop
  have h0' : ∀ᵐ q ∂Γ, q.1.2.2 = 0 := by rw [← b] at h0; exact ae_of_ae_map measurable_fst.aemeasurable h0
  have x : ENNReal.ofReal (l * p' ^ 2 / (1 - p')) ≤ ENNReal.ofReal (l * (p / 2) ^ 2 / 2) := by
    rw [← nv_sq T cg hl hp' r0, ← d, lintegral_map m measurable_snd]
    refine le_trans (lintegral_mono_ae ?_) e
    filter_upwards [h0'] with q hq
    unfold c3
    rw [hq, zero_sub, neg_sq]
    exact le_add_self
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at x
  have y1 : l * p' ^ 2 ≤ l * p' ^ 2 / (1 - p') := by rw [le_div_iff₀ (by linarith)]; nlinarith [mul_pos hl (pow_pos r0 2)]
  have y2 : l * (p / 2) ^ 2 ≤ l * p' ^ 2 := by gcongr
  have : 0 < l * (p / 2) ^ 2 := by positivity
  linarith

/-- Two references are close: rows, axis and marks. -/
structure Rr {S E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (ε : ℝ) (q q' : Rf S E n) : Prop where
  rows : ∑ i, ‖X0 q i - X0 q' i‖ ^ 2 ≤ ε * n
  axis : q.1 = q'.1
  marks : ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.2.1 i).1 = (q'.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n
end Full
