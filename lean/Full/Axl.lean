import Full.Axf
/-! **The fitted axis is good with high probability.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ} {ρ : Measure (Ed d)}

theorem dv_mb (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (p : ℝ) : Mb (dl ch ρ n t) (fun ω => dv (dp ch ρ n t ω) p) (ov ch ρ n t p) := ⟨ov_int ch _ _ hρ, le_rfl⟩

theorem qt_ov (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (p : ℝ) : |qt ch ρ n t - p| ≤ ov ch ρ n t p := by
  have := dl_prob ch n t hρ
  have mm := dm_meas ch n t hρ
  have i : Integrable (fun ω => ‖dm ch ρ n t ω‖ ^ 2) (dl ch ρ n t) := Integrable.of_bound (mm.norm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (dm_norm ch n t hρ ω))
  have e : qt ch ρ n t - p = ∫ ω, (‖dm ch ρ n t ω‖ ^ 2 - p) ∂(dl ch ρ n t) := by rw [integral_sub i (integrable_const _), dm_sq ch hρ n t]; simp
  rw [e]
  exact abs_integral_le_integral_abs.trans (integral_mono (i.sub (integrable_const _)).abs (ov_int ch _ _ hρ) fun ω => (dp_sph ch n t hρ ω).ball.mn_dv p)

theorem sq_obs : Obs (E := Ed d) (oG fun r => r ^ 2) := oG_obs (by fun_prop) (B := 1) fun r hr => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr)

theorem sq_up (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (ex ch (Ed d) n t).av (oG fun r => r ^ 2) ρ ≤ p ^ 2 + 2 * ov ch ρ n t p := by
  have od := obs_dv (E := Ed d) p
  refine ((ex ch (Ed d) n t).av_mono hρ sq_obs ((Obs.const (p ^ 2)).add (od.smul 2)) fun σ hσ => oG_sq_dv hσ h0 h1).trans (le_of_eq ?_)
  rw [Ex.av_add _ hρ (Obs.const _) (od.smul 2), Ex.av_const _ hρ, Ex.av_smul, ov_ex ch hρ]

theorem sq_low (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ^ 2 - 2 * (ex ch (Ed d) n t).av (oG fun r => |(|r| - p)|) ρ ≤ (ex ch (Ed d) n t).av (oG fun r => r ^ 2) ρ := by
  have oa : Obs (E := Ed d) (oG fun r => |(|r| - p)|) := oG_obs (by fun_prop) (B := 2) fun r hr => by
    have := abs_le.mpr hr
    rw [abs_abs]; exact abs_le.mpr ⟨by linarith [abs_nonneg r], by linarith⟩
  refine (le_of_eq ?_).trans ((ex ch (Ed d) n t).av_mono hρ ((Obs.const (p ^ 2)).sub (oa.smul 2)) sq_obs fun σ hσ => oG_sq_low hσ h0 h1)
  rw [Ex.av_sub _ hρ (Obs.const _) (oa.smul 2), Ex.av_const _ hρ, Ex.av_smul]

section
variable [Nontrivial (Ed d)] {t : ℝ≥0} {b0 : Ed d} {η δ e : ℝ}

theorem nul {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {b : Ω → Ed d} (mb : Measurable b) (hb : ∀ ω, b ω ≠ 0) : (μ.prod (stdGaussian (Ed d))) {x | ⟪x.2, b x.1⟫ = 0} = 0 := by
  have mS : MeasurableSet {x : Ω × Ed d | ⟪x.2, b x.1⟫ = 0} := measurableSet_eq_fun (measurable_snd.inner (mb.comp measurable_fst)) measurable_const
  refine (Measure.measure_prod_null mS).mpr (Eventually.of_forall fun ω => ?_)
  exact measure_eq_zero_iff_ae_notMem.mpr (gauss_ne (hb ω))

theorem ga_sym (ch : Chan π h) (hS : Sy π h) (hp : 0 < p) (p1 : p ≤ 1) (hb : b0 ≠ 0) (h1 : ov ch (sphU (Ed d)) n t p ≤ e) (h2 : (ex ch (Ed d) n 0).av (oG fun r => |(|r| - p)|) (sphU (Ed d)) ≤ e)
    (e0 : 0 ≤ e) (η0 : 0 < η) (hη : η ≤ p / 2) (δ0 : 0 ≤ δ) (hδ : 10 * η ≤ δ ^ 2) (hδ' : 2 * δ < p) (e1 : δ ^ 2 + 4 * p * δ ≤ ε) (e2 : 4 * δ / p ≤ ε) :
    ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε x} ≤ ENNReal.ofReal (5 * e / η) := by
  have hρ := sphU_sph (E := Ed d)
  have := dl_prob ch n t hρ
  have M1 : Mb ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) (fun x => dv (dp ch (sphU (Ed d)) n t x.1) p) e := ((dv_mb ch hρ n t p).le h1).fst
  have M2 := (fd_eq ch hρ n t).le (B' := 4 * e) (by have := sq_up ch hρ n t hp.le p1; have := sq_low ch hρ n 0 hp.le p1; linarith)
  have E1 := M1.mk (fun _ => dv_nonneg _ _) η0
  have E2 := M2.mk (fun _ => fd_nn) η0
  have E3 := nul (μ := dl ch (sphU (Ed d)) n t) (bv_meas (n := n) ch t b0) (bv_ne ch t hb)
  refine (measure_mono (t := ({x | η < dv (dp ch (sphU (Ed d)) n t x.1) p} ∪ {x | η < fd (dp ch (sphU (Ed d)) n t x.1) (dp ch (sphU (Ed d)) n 0 (nz x))}) ∪ {x | ⟪x.2, bv ch d n t b0 x.1⟫ = 0}) ?_).trans ?_
  · intro x hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    exact hx (Ga.symm ch hS hp p1 hc.1.1 hc.1.2 hc.2 hη δ0 hδ hδ' e1 e2)
  · refine (measure_union_le _ _).trans ?_
    rw [E3, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add E1 E2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem ga_asym (ch : Chan π h) (hS : ¬ Sy π h) (hp : 0 < p) (p1 : p ≤ 1) (h1 : ov ch (sphU (Ed d)) n t p ≤ e) (h2 : ov ch (sphU (Ed d)) n 0 p ≤ e)
    (e0 : 0 ≤ e) (η0 : 0 < η) (hη : η ≤ p / 2) (e1 : 4 * η ≤ ε) (e2 : 8 * η / p ≤ ε) :
    ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε x} ≤ ENNReal.ofReal (4 * e / η) := by
  have hρ := sphU_sph (E := Ed d)
  have := dl_prob ch n t hρ
  have := dl_prob ch n 0 hρ
  have M1 : Mb ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) (fun x => dv (dp ch (sphU (Ed d)) n t x.1) p) e := ((dv_mb ch hρ n t p).le h1).fst
  have M0 : Mb ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) (fun x => dv (dp ch (sphU (Ed d)) n 0 (nz x)) p) e := ((dv_mb ch hρ n 0 p).le h2).map nz_meas (rem_dl ch hρ n t)
  have M2 := (md_eq ch hρ n t).le (B' := 2 * e) (by have := (abs_le.mp (qt_ov ch hρ n t p)).2; have := (abs_le.mp (qt_ov ch hρ n 0 p)).1; linarith)
  have E1 := M1.mk (fun _ => dv_nonneg _ _) η0
  have E0 := M0.mk (fun _ => dv_nonneg _ _) η0
  have E2 := M2.mk (fun _ => sq_nonneg _) η0
  refine (measure_mono (t := ({x | η < dv (dp ch (sphU (Ed d)) n t x.1) p} ∪ {x | η < dv (dp ch (sphU (Ed d)) n 0 (nz x)) p}) ∪ {x | η < ‖dm ch (sphU (Ed d)) n t x.1 - dm ch (sphU (Ed d)) n 0 (nz x)‖ ^ 2}) ?_).trans ?_
  · intro x hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    exact hx (Ga.asym ch hS hp p1 hc.1.2 hc.1.1 hc.2 hη e1 e2)
  · refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add E1 E0)) E2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
end

theorem ga_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l, ∀ b0 : Ed k.1, b0 ≠ 0 →
    ((dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)).prod (stdGaussian (Ed k.1))) {x | ¬ Ga ch p (sst (Ed k.1) s) b0 ε x} ≤ ENNReal.ofReal ε := by
  have p1 := hu.mem.2.le
  have pe : ε * p ≤ ε := mul_le_of_le_one_right hε.le p1
  by_cases hS : Sy π h
  · obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, δ ≤ p / 4 ∧ δ ≤ ε * p / 5 := ⟨min (p / 4) (ε * p / 5), by positivity, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨η, η0, η1, η2⟩ : ∃ η > 0, η ≤ p / 2 ∧ η ≤ δ ^ 2 / 10 := ⟨min (p / 2) (δ ^ 2 / 10), by positivity, min_le_left _ _, min_le_right _ _⟩
    have c1 : δ ^ 2 + 4 * p * δ ≤ ε := by
      have a : δ * (δ + 4 * p) ≤ δ * 5 := mul_le_mul_of_nonneg_left (by linarith) δ0.le
      linarith
    have c2 : 4 * δ / p ≤ ε := by rw [div_le_iff₀ hp]; linarith [mul_pos hε hp]
    have c3 : 5 * (η * ε / 5) / η = ε := by field_simp
    filter_upwards [ov_lim ch hl hu (show 0 < η * ε / 5 by positivity)] with s hs
    filter_upwards [hs, ov_abs ch hl hu hp hS (show 0 < η * ε / 5 by positivity), (Rg.dim hl).eventually_ge_atTop 1] with k h1 h2 d1 b0 hb
    have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
    have H := ga_sym (δ := δ) (ε := ε) ch hS hp p1 hb h1 h2 (by positivity) η0 η1 δ0.le (by linarith) (by linarith) c1 c2
    rwa [c3] at H
  · obtain ⟨η, η0, η1, η2⟩ : ∃ η > 0, η ≤ p / 2 ∧ η ≤ ε * p / 8 := ⟨min (p / 2) (ε * p / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
    have c2 : 8 * η / p ≤ ε := by rw [div_le_iff₀ hp]; linarith
    have c3 : 4 * (η * ε / 4) / η = ε := by field_simp
    filter_upwards [ov_lim ch hl hu (show 0 < η * ε / 4 by positivity)] with s hs
    filter_upwards [hs, ov_zero ch hl hu hp hS (show 0 < η * ε / 4 by positivity), (Rg.dim hl).eventually_ge_atTop 1] with k h1 h2 d1 b0 _
    have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
    have H := ga_asym (ε := ε) (b0 := b0) ch hS hp p1 h1 h2 (by positivity) η0 η1 (by linarith) c2
    rwa [c3] at H

/-- The direction aligns with the posterior mean direction. -/
theorem al_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    jd ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) {q | ε < |⟪q.1, es ch k.1 k.2 (sst (Ed k.1) s) q.2⟫ - √p|} ≤ ENNReal.ofReal ε := by
  have p1 := hu.mem.2.le
  set η := min (p / 2) (ε * p / 4) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ p / 2 := min_le_left _ _
  have η2 : η ≤ ε * p / 4 := min_le_right _ _
  filter_upwards [ov_lim ch hl hu (show 0 < η * ε / 2 by positivity)] with s hs
  filter_upwards [hs, (Rg.dim hl).eventually_ge_atTop 1] with k h1 d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  set t := sst (Ed k.1) s
  set ρ := sphU (Ed k.1) with hρ'
  have := dl_prob ch k.2 t hρ
  have := jd_prob ch hρ k.2 t
  have mm := dm_meas ch k.2 t hρ
  have M0 : Mb (jd ch ρ k.2 t) (fun q => dv (dp ch ρ k.2 t q.2) p) (η * ε / 2) := ((dv_mb ch hρ k.2 t p).le h1).map measurable_snd (jd_snd ch hρ k.2 t)
  have mF : Measurable fun q : Ed k.1 × Dt S (Ed k.1) k.2 => |⟪q.1, dm ch ρ k.2 t q.2⟫ - p| := ((measurable_fst.inner (mm.comp measurable_snd)).sub_const p).abs
  have M1 : Mb (jd ch ρ k.2 t) (fun q => |⟪q.1, dm ch ρ k.2 t q.2⟫ - p|) (η * ε / 2) := by
    refine Mb.of_lint mF (fun _ => abs_nonneg _) (by positivity) ?_
    rw [jd_po ch hρ k.2 t mF.ennreal_ofReal]
    refine le_trans (lintegral_mono fun ω => ?_) (((dv_mb ch hρ k.2 t p).le h1).lint fun _ => dv_nonneg _ _)
    have hs := dp_sph ch k.2 t hρ ω
    have := hs.prob
    have i1 : Integrable (fun v => |⟪v, dm ch ρ k.2 t ω⟫ - p|) (dp ch ρ k.2 t ω) := ((hs.ball.id_int.inner_const _).sub (integrable_const _)).abs
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hs.ball.mn_dv_avg p)
  refine (measure_mono (t := {q | η < dv (dp ch ρ k.2 t q.2) p} ∪ {q | η < |⟪q.1, dm ch ρ k.2 t q.2⟫ - p|}) ?_).trans ?_
  · intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    obtain ⟨a1, a2⟩ := hc
    refine not_lt.mpr ?_ (show ε < |⟪q.1, es ch k.1 k.2 t q.2⟫ - √p| from hq)
    obtain ⟨b1, b2⟩ := dm_pos ch hρ hp (a1.trans η1)
    have b3 := ((dp_sph ch k.2 t hρ q.2).ball.mn_dv p).trans a1
    set m := dm ch ρ k.2 t q.2 with hm
    have b3 : |‖m‖ ^ 2 - p| ≤ η := b3
    have m0 : 0 < ‖m‖ := norm_pos_iff.mpr b2
    have m1 : p / 2 ≤ ‖m‖ := by nlinarith
    have sp := Real.sqrt_pos.mpr hp
    have sq := Real.sq_sqrt hp.le
    have b4 : √p * |√p - ‖m‖| ≤ η := by
      have : |‖m‖ ^ 2 - p| = |√p - ‖m‖| * (√p + ‖m‖) := by
        rw [← abs_of_pos (show 0 < √p + ‖m‖ by positivity), ← abs_mul, abs_sub_comm]; congr 1; linarith
      have := mul_nonneg (abs_nonneg (√p - ‖m‖)) m0.le
      linarith
    have e : ⟪q.1, es ch k.1 k.2 t q.2⟫ - √p = ((⟪q.1, m⟫ - p) + √p * (√p - ‖m‖)) / ‖m‖ := by
      have : ⟪q.1, es ch k.1 k.2 t q.2⟫ = ⟪q.1, m⟫ / ‖m‖ := by
        change ⟪q.1, ‖m‖⁻¹ • m⟫ = _
        rw [real_inner_smul_right, inv_mul_eq_div]
      rw [this]; field_simp; linarith
    rw [e, abs_div, abs_of_pos m0, div_le_iff₀ m0]
    have f := abs_add_le (⟪q.1, m⟫ - p) (√p * (√p - ‖m‖))
    rw [abs_mul, abs_of_pos sp] at f
    have g := mul_le_mul_of_nonneg_left m1 hε.le
    linarith
  · refine (measure_union_le _ _).trans ((add_le_add (M0.mk (fun _ => dv_nonneg _ _) η0) (M1.mk (fun _ => abs_nonneg _) η0)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring
end Full
