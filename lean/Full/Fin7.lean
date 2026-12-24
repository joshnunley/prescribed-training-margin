import Full.Fin6
/-! **Gaussian replacement for smooth channels with a weak side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem Pz_map (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hu : Uni (Psi π h) l p) {L b : ℝ} (hb : 0 < b) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : (Pz h1 h2 p ch L b z).map Prod.fst = Mz ch z := by
  have := T.axk_prob (n := z.2.2.2) (t := sst (Ed z.2.2.1) z.2.1) ch g.sph hu.mem.2 L hb g.R0
  have := dl_prob ch z.2.2.2 (sst (Ed z.2.2.1) z.2.1) g.sph
  exact Measure.fst_compProd _ _

theorem sg_ev (hl : 0 < l) (h0 : 0 < p) (p1 : p < 1) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ z in Ft l, 0 ≤ sg l p z ∧ sg l p z ≤ 1 ∧ sg l p z ^ 2 ≤ τ := by
  have q0 : 0 < 1 - p := by linarith
  have κ0 : 0 < √(l ^ 2 * p * (1 - p)) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [small_r (l := l) one_pos (√(l ^ 2 * p * (1 - p)))⁻¹, small_r (l := l) hτ (√(l ^ 2 * p * (1 - p)))⁻¹, Zg_ev hl] with z a b g
  have e : sg l p z = (√(l ^ 2 * p * (1 - p)))⁻¹ * z.1 := by rw [sg, div_eq_inv_mul]
  have s0 : 0 ≤ sg l p z := div_nonneg g.r0.le κ0.le
  rw [← e] at a b
  refine ⟨s0, a, ?_⟩
  calc sg l p z ^ 2 = sg l p z * sg l p z := sq _
    _ ≤ 1 * sg l p z := mul_le_mul_of_nonneg_right a s0
    _ ≤ τ := by linarith

/-- **Coupling of the data with the reference matrix.** -/
theorem Smo.sm_cpl [MeasurableEq S] (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    ∃ Γ : Measure (Dt S (Ed z.2.2.1) z.2.2.2 × Xs S z), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = Mz ch z ∧
      Γ.map Prod.snd = (ar π h h1 h2 p (Ed z.2.2.1) z.2.2.2 √(p / z.2.2.1)).prod (be (Ed z.2.2.1) z.2.2.2) ∧
      Γ {q | ¬ Nr h h1 p ε q.1 (dr (mz ch z q.1)) q.2} ≤ ENNReal.ofReal ε := by
  have := ch.prob
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨K, K0, hK⟩ := T.ks_bl p1
  have hk : ∀ m, BL (ks h h1 p m) K K := fun m => (hK m).1
  set a0 := l * p / (1 - p) with ha0
  have a00 : 0 < a0 := by positivity
  set η := ε / 8 with hη
  have η0 : 0 < η := by positivity
  obtain ⟨B1, B10, hB1⟩ := be_op hl
  obtain ⟨B2, B20, hB2⟩ := T.sq_ex ch p1 hp
  set B := (B1 + B2 + 1) / η with hB
  have Bp : 0 < B := by positivity
  have Be : B * η = B1 + B2 + 1 := by rw [hB]; field_simp
  set δ := ε * p / 1600 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨R, R0, hR1, hR2⟩ := T.tr_ex ch p1 hp (by positivity : 0 < min (δ / 2) (δ * η))
  have Q0 : 0 ≤ Qc p l R B K a0 := by unfold Qc; positivity
  obtain ⟨τ, τ0, τ1, τ2, τ3, τ4, τ5⟩ := tau_ex hp hl hε Q0
  obtain ⟨b, θ, hb, θ0, θ1, H⟩ := T.cpl_lim ch hl hu hp (by positivity : 0 < τ * η)
  have t1 : 0 < 1 - θ := by linarith
  have bK : ∀ m, BL (fun w => ks h h1 p m w ^ 2) (K ^ 2) (2 * K * K) := fun m => by
    have bk := hk m
    refine ⟨fun w => ?_, fun u w => ?_⟩
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bk.bd w) 2
    · have e : ks h h1 p m u ^ 2 - ks h h1 p m w ^ 2 = (ks h h1 p m u + ks h h1 p m w) * (ks h h1 p m u - ks h h1 p m w) := by ring
      rw [e, abs_mul, mul_assoc]
      refine mul_le_mul ?_ (bk.lip u w) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by linarith [bk.bd u, bk.bd w])
  have ea : (lm π h p fun m u => ks h h1 p m (rg h h1 p m u) ^ 2) = a0 := by
    simp_rw [T.ks_rg p1]
    exact (T.order ch hl hu hp).1
  have mV : ∀ᶠ z in Ft l, Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => √p • dr q.2 := Eventually.of_forall fun z => by
    have m0 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => dr q.2 := dr_meas.comp measurable_snd
    exact m0.const_smul √p
  have bV : ∀ᶠ z in Ft l, ∀ q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1, ‖√p • dr q.2‖ ≤ 1 := Eventually.of_forall fun z q => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_one₀ (Real.sqrt_le_one.mpr p1.le) (norm_nonneg _) (dr_le _)
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  have a3 := T.av_bl ch hl hu (L := L) hb (ψ := fun m w => ks h h1 p m w ^ 2) bK ((T.ks_meas p1).pow_const 2) (by positivity) (by positivity) (by positivity : 0 < (1 - θ) * a0 * η)
  rw [ea] at a3
  filter_upwards [H, Zg_ev hl, T.nx_z ch hl hu (L := L) hb (by positivity : 0 < τ * η), a3,
    T.av_qd ch hl hu (L := L) hb (tsq_qd (S := S) R0.le) (V := fun z q => √p • dr q.2) mV bV (fun ε hε => T.dx_z ch hl hu hb hp.le hε) (by positivity : 0 < δ / 2 * η),
    T.wz_small ch hl hu (L := L) hb (by positivity : 0 < τ * η), sg_ev hl hp p1 τ0] with z ⟨Γ, g1, g2, g3, g4⟩ g c2 c3 c6 c8 ⟨s0, s1, s2⟩
  have n0 := g.n0
  have d0 := g.d0
  have pP := T.Pz_prob ch hl hu (L := L) hb g
  have pn := T.nu_prob p1 hp ch
  have pa : IsProbabilityMeasure ((stdGaussian (Ed z.2.2.1)).map fun x => √(p / z.2.2.1) • x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have pA : IsProbabilityMeasure (ar π h h1 h2 p (Ed z.2.2.1) z.2.2.2 √(p / z.2.2.1)) := by unfold ar; infer_instance
  have N : Nm p l K √(p / z.2.2.1) (sg l p z) θ a0 τ δ R B z.2.2.1 ε z.2.2.2 := by
    refine ⟨hp, hl, g.n1, d0, g.low, Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity), s0, s1, s2, θ0, θ1, a00, τ0, τ1, τ2, Bp.le, δ0, ?_, τ4, τ5⟩
    have e : 800 * δ / p = ε / 2 := by rw [hδ]; field_simp; norm_num
    rw [e]; linarith
  have c1 : ∫⁻ q, cb √(p / z.2.2.1) q.1 q.2 ∂Γ ≤ ENNReal.ofReal (τ * z.2.2.2 * η) := by rw [mul_right_comm]; exact g4
  have c4 := ((hB1 z.2.2.1 z.2.2.2 g.n1 g.up).snd (μ := ar π h h1 h2 p (Ed z.2.2.1) z.2.2.2 √(p / z.2.2.1))).le (B' := B * z.2.2.2 * η) (by
    rw [mul_right_comm, Be]; exact mul_le_mul_of_nonneg_right (by linarith) n0.le)
  have c5 := (T.ref_sum (E := Ed z.2.2.1) (n := z.2.2.2) (a := √(p / z.2.2.1)) ch p1 hp hB2).le (B' := B * z.2.2.2 * η) (by
    rw [mul_right_comm, Be]; exact mul_le_mul_of_nonneg_right (by linarith) n0.le)
  have c7 := (T.ref_sum (E := Ed z.2.2.1) (n := z.2.2.2) (a := √(p / z.2.2.1)) ch p1 hp hR1).le (B' := δ * z.2.2.2 * η) (by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) n0.le)
  have fin := T.near_prob p1 N η0 hk (hR2.trans (min_le_left _ _)) g2 g3 (f := mz ch z) c1 c2 c3 c4 c5 c6 c7 c8 Bp
  have mD : Measurable fun q : Xs S z × Xs S z => (Sp (Tb h h1 p (θ * a0 * z.2.2.2) (sg l p z) q.1)).1 := measurable_fst.comp (Sp_meas.comp ((T.Tb_meas p1 _ _).comp measurable_fst))
  have mD2 : Measurable fun q : Xs S z × Xs S z => ((Sp (Tb h h1 p (θ * a0 * z.2.2.2) (sg l p z) q.1)).1, q.2) := mD.prodMk measurable_snd
  refine ⟨Γ.map fun q => ((Sp (Tb h h1 p (θ * a0 * z.2.2.2) (sg l p z) q.1)).1, q.2), Measure.isProbabilityMeasure_map mD2.aemeasurable, ?_, ?_, ?_⟩
  · have mS : Measurable fun q : Xs S z × Xs S z => Sp (Tb h h1 p (θ * (l * p / (1 - p)) * z.2.2.2) (sg l p z) q.1) := Sp_meas.comp ((T.Tb_meas p1 _ _).comp measurable_fst)
    rw [Measure.map_map measurable_fst mD2, ← Pz_map T ch hu (L := L) hb g, ← g2, Measure.map_map measurable_fst mS]
    rfl
  · rw [Measure.map_map measurable_snd mD2]; exact g3
  · have mN : MeasurableSet {q : Dt S (Ed z.2.2.1) z.2.2.2 × Xs S z | ¬ Nr h h1 p ε q.1 (dr (mz ch z q.1)) q.2} := (T.Nr_meas p1 ε (dr_meas.comp (mz_meas ch g))).compl
    rw [Measure.map_apply mD2 mN]
    refine fin.trans (le_of_eq ?_)
    rw [hη]; congr 1; ring
end Full
