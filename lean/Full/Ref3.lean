import Full.Ref2
/-! Limits of the terms in the bound for the logarithm of the density. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem inf_lin (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    (dat ch (Ed z.2.2.1) z.2.2.2 (sst (Ed z.2.2.1) z.2.1)).inf (sphU (Ed z.2.2.1)) ≤ (Jp (Psi π h) l 0 p + ε) * z.2.2.2 := by
  refine Ft_s (l := l) (P := fun s k => (dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).inf (sphU (Ed k.1)) ≤ (Jp (Psi π h) l 0 p + ε) * k.2) ?_
  have t1 : Tendsto (fun s : ℝ => l / 2 * s) (𝓝[>] 0) (𝓝 (l / 2 * 0)) := ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at t1
  filter_upwards [self_mem_nhdsWithin, t1.eventually (gt_mem_nhds (half_pos hε))] with s hs h1
  have hs0 : 0 ≤ s := le_of_lt hs
  obtain ⟨q, hq, -, e⟩ := jm_ex ch.psi_cont ch.psi_mono hl hs0
  have h2 : Jm (Psi π h) l s ≤ Jp (Psi π h) l 0 p + l / 2 * s := by
    have h3 : Jp (Psi π h) l 0 q ≤ Jp (Psi π h) l 0 p := hu.max hq
    have h4 : Jp (Psi π h) l s q = Jp (Psi π h) l 0 q + l / 2 * s * q := by unfold Jp; ring
    rw [e, h4]
    have : l / 2 * s * q ≤ l / 2 * s := mul_le_of_le_one_right (by positivity) hq.2.le
    linarith
  filter_upwards [(At_lim ch hl hs0).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))), Rg.pos, (Rg.dim hl).eventually_ge_atTop 1] with k k1 k2 k3
  have d1 : 1 ≤ k.1 := by exact_mod_cast k3
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hρ : Sph (sphU (Ed k.1)) := sphU_sph
  rw [dat_inf ch hρ]
  exact ((div_lt_iff₀ k2).mp k1).le.trans (mul_le_mul_of_nonneg_right (by linarith) k2.le)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

theorem dsub_meas (p : ℝ) {f : Dt S E n → E} (mf : Measurable f) : Measurable fun q : Dt S E n × E => ‖√p • dr q.2 - f q.1‖ ^ 2 := by
  have m1 : Measurable fun q : Dt S E n × E => dr q.2 := dr_meas.comp measurable_snd
  have m2 : Measurable fun q : Dt S E n × E => f q.1 := mf.comp measurable_fst
  exact ((m1.const_smul (√p)).sub m2).norm.pow_const 2

/-- Mean of the quadratic form in the exponent, with its sign. -/
theorem Smo.P1_qf (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (L : ℝ) {b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => -qf b (AA h1 h2 p ch ρ n t L q.1) (dl' ch ρ n t q)) (-(R ^ 2 * Module.finrank ℝ E)) := by
  have := T.axk_prob (n := n) (t := t) ch hρ hp L hb hR
  have := dl_prob ch n t hρ
  have m1 : Measurable fun q : Dt S E n × E => qf b (AA h1 h2 p ch ρ n t L q.1) (dl' ch ρ n t q) := by
    have m : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × E => Om L q.1.1 q.1.2 q.2 := by
      refine Continuous.measurable ?_
      simp only [Om_apply]; fun_prop
    exact ((m.comp (((T.mks_meas ch hρ hp).comp measurable_fst).prodMk (dl'_meas ch hρ))).norm.pow_const 2).add (((dl'_meas ch hρ).norm.pow_const 2).const_mul _)
  have key (ω : Dt S E n) := (yl_mom hb hR (Om_symm L (fun i => tv (mw ch ρ n t (xw h h1 h2 p) i ω)) fun i => (ω.1 i).2) (dm ch ρ n t ω) (T.axk_apply ch hρ hp L (b := b) (R := R) ω)).2.2.2.1
  have a1 : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => qf b (AA h1 h2 p ch ρ n t L q.1) (dl' ch ρ n t q)) (R ^ 2 * Module.finrank ℝ E) := by
    refine T.P1_comp ch hρ hp L hb hR m1 (fun q => ?_) (Mb.const _) fun ω => ⟨(key ω).1, (key ω).2.le⟩
    unfold qf; positivity
  refine ⟨a1.1.neg, ?_⟩
  rw [integral_neg]
  have a2 : ∫ q, qf b (AA h1 h2 p ch ρ n t L q.1) (dl' ch ρ n t q) ∂(P1 h1 h2 p ch ρ n t L b R) = R ^ 2 * Module.finrank ℝ E := by
    have a3 := Measure.integral_compProd (μ := dl ch ρ n t) (κ := axk h1 h2 p ch ρ n t L b R) a1.1
    refine a3.trans ((integral_congr_ae (Eventually.of_forall fun ω => (key ω).2)).trans ?_)
    rw [integral_const, probReal_univ, one_smul]
  rw [a2]
end

theorem dz_meas (ch : Chan π h) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => ‖√p • dr q.2 - mz ch z q.1‖ ^ 2 := by
  exact dsub_meas p (mz_meas ch g)

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {L b : ℝ} (hb : 0 < b)
include T hl hu hb

/-- The squared length of the auxiliary vector is close to `p`. -/
theorem nx_z {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => |‖q.2‖ ^ 2 - p|) ε := by
  set η := ε / 4 with hη
  have η0 : 0 < η := by positivity
  set M := 1 + η⁻¹ with hM
  filter_upwards [msq_z ch hl hu (by positivity : 0 < ε / 4), T.wz_small ch hl hu (L := L) hb (by positivity : 0 < ε / 4 / M), Zg_ev hl] with z a1 a2 g
  have pr := T.Pz_prob ch hl hu (L := L) hb g
  have i1 := ((T.Pz_fst ch hl hu (L := L) hb g a1).add (a2.cmul (a := M) (by positivity))).add (Mb.const η)
  refine (i1.mono (by fun_prop) (Eventually.of_forall fun q => abs_nonneg _) (Eventually.of_forall fun q => ?_)).le ?_
  · have h1 := mz_le ch g q.1
    set m := mz ch z q.1
    set D := ‖wz ch z q‖ with hD
    have D0 : 0 ≤ D := norm_nonneg _
    have e1 : q.2 = m + wz ch z q := by rw [wz]; abel
    have h2 : |‖q.2‖ - ‖m‖| ≤ D := by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_); rw [hD, wz]
    have h3 : |‖q.2‖ ^ 2 - ‖m‖ ^ 2| ≤ D * (2 + D) := by
      have : ‖q.2‖ ^ 2 - ‖m‖ ^ 2 = (‖q.2‖ - ‖m‖) * (‖q.2‖ + ‖m‖) := by ring
      rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖q.2‖ + ‖m‖)]
      have h4 := (abs_le.mp h2).2
      exact mul_le_mul h2 (by linarith) (by positivity) D0
    have h5 : 2 * D ≤ η + η⁻¹ * D ^ 2 := by
      have : 0 ≤ (D - η) ^ 2 / η := by positivity
      have e : (D - η) ^ 2 / η = η⁻¹ * D ^ 2 - 2 * D + η := by field_simp; ring
      linarith
    have h6 := abs_sub_le (‖q.2‖ ^ 2) (‖m‖ ^ 2) p
    rw [hM]; nlinarith
  · have M0 : 0 < M := by positivity
    have : M * (ε / 4 / M) = ε / 4 := mul_div_cancel₀ _ M0.ne'
    rw [this, hη]; linarith

/-- The rescaled auxiliary vector is close to the posterior mean. -/
theorem dx_z (h0 : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => ‖√p • dr q.2 - mz ch z q.1‖ ^ 2) ε := by
  filter_upwards [T.nx_z ch hl hu (L := L) hb (by positivity : 0 < ε / 4), T.wz_small ch hl hu (L := L) hb (by positivity : 0 < ε / 4), Zg_ev hl] with z a1 a2 g
  refine (((a1.add a2).cmul (a := 2) (by norm_num)).mono ?_ (Eventually.of_forall fun q => sq_nonneg _) (Eventually.of_forall fun q => ?_)).le (by linarith)
  · exact (dz_meas ch g).aestronglyMeasurable
  · have e1 : √p • dr q.2 - mz ch z q.1 = (√p - ‖q.2‖) • dr q.2 + wz ch z q := by
      rw [wz, sub_smul, norm_dr]; abel
    have h1 : ‖(√p - ‖q.2‖) • dr q.2‖ ^ 2 ≤ |‖q.2‖ ^ 2 - p| := by
      have h2 : ‖dr q.2‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (dr_le _)
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (sq_nonneg _) h2).trans ?_
      have h3 := Real.sq_sqrt h0
      have h4 : ‖q.2‖ ^ 2 - p = (‖q.2‖ - √p) * (‖q.2‖ + √p) := by
        calc _ = ‖q.2‖ ^ 2 - √p ^ 2 := by rw [h3]
          _ = _ := by ring
      rw [h4, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖q.2‖ + √p), abs_sub_comm, sq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith [norm_nonneg q.2, Real.sqrt_nonneg p]
    rw [e1]
    have h5 := norm_add_le ((√p - ‖q.2‖) • dr q.2) (wz ch z q)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖(√p - ‖q.2‖) • dr q.2‖ - ‖wz ch z q‖)]

/-- Averages at the auxiliary vector with a rate. -/
theorem av_rate {ψ : S → ℝ → ℝ} {K M : ℝ} (hψ : ∀ m, BL (ψ m) K M) (mψ : Measurable (Function.uncurry ψ)) (hK : 0 ≤ K) (hM : 0 ≤ M) : ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => |av ψ q.1 q.2 - lm π h p fun m u => ψ m (rg h h1 p m u)|) (Q * z.1) := by
  obtain ⟨B, B0, hB⟩ := T.op_z ch hl 1
  refine ⟨M / 2 * (B + 1 / b ^ 2) + 1, by positivity, ?_⟩
  filter_upwards [Ft_rs (l := l) (P := fun r s k => ∫ ω, |ma ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ψ ω - lm π h p fun m u => ψ m (rg h h1 p m u)| ∂(dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) ≤ r)
    (fun r hr => T.ma_lim ch hl hu (bl_qd hψ hK hM mψ) hr), hB, Zg_ev hl] with z a1' a2 g
  have n0 := g.n0
  have r0 := g.r0
  have a1 : Mb (Mz ch z) (fun ω => |av ψ ω (mz ch z ω) - lm π h p fun m u => ψ m (rg h h1 p m u)|) z.1 := by
    have := dl_prob ch z.2.2.2 (sst (Ed z.2.2.1) z.2.1) g.sph
    exact ⟨((ma_int T.toTam ch g.sph _ _ (bl_qd hψ hK hM mψ)).sub (integrable_const _)).abs, a1'⟩
  have i1 := T.Pz_fst ch hl hu (L := L) hb g a1
  have i2 := T.Pz_fst ch hl hu (L := L) hb g a2
  simp only [mul_one, pow_one] at i2
  have i3 := ((i2.cmul (a := M / 2 * (z.1 * (z.2.2.2 : ℝ)⁻¹)) (by positivity)).add ((T.wz_two ch hl hu (L := L) hb g).cmul (a := M / 2 * z.1⁻¹) (by positivity))).add i1
  refine (i3.mono ?_ (Eventually.of_forall fun q => abs_nonneg _) (Eventually.of_forall fun q => ?_)).le (le_of_eq ?_)
  · exact ((av_meas mψ).sub_const _).abs.aestronglyMeasurable
  · have h1 := dev_bl (n := z.2.2.2) g.n1 hψ hM q.1 q.2 (mz ch z q.1) r0
    refine (abs_sub_le _ (av ψ q.1 (mz ch z q.1)) _).trans (add_le_add (h1.trans (le_of_eq ?_)) le_rfl)
    rw [wz]; field_simp
  · field_simp
end Smo
end Full
