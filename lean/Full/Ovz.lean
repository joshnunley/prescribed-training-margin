import Full.Sym
/-! **Overlap of two posterior draws without side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h ψ : S → ℝ → ℝ} {φ : ℝ → ℝ} {p l ε : ℝ} {A : Set S}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ}

theorem ex_dat (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {G : Measure E → ℝ} (oG : Obs G) : (ex ch E n t).av G ρ = ∫ ω, G (dp ch ρ n t ω) ∂(dl ch ρ n t) := by
  refine Eq.trans ?_ ((dat ch E n t).law_int hρ fun ω => G (dp ch ρ n t ω)).symm
  exact ((Ex.fam_iso (sd E t) (rw1 E ch) n).av hρ oG).symm

theorem ov_ex (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (p : ℝ) : ov ch ρ n t p = (ex ch E n t).av (fun σ => dv σ p) ρ := (ex_dat ch hρ n t (obs_dv p)).symm

/-- Splitting off the side observation. -/
theorem ex_split (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) {G : Measure E → ℝ} (oG : Obs G) : (ex ch E n t).av G ρ = (ex ch E n 0).av ((sd E t).av G) ρ := by
  have := (ex_add ch (E := E) n 0 ht).av hρ oG
  rw [zero_add] at this
  rw [← this, (ex ch E n 0).av_mul _ hρ oG]

theorem mex_side (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) (hp : 0 ≤ p) {δ : ℝ} (hδ : 0 < δ) : (ex ch E n 0).av (mex p) ρ ≤ 4 * δ + (2 / δ ^ 3 + 2) * ov ch ρ n t p := by
  have od := obs_dv (E := E) p
  have oa := (sd E t).obs_av od
  refine ((ex ch E n 0).av_mono hρ (mex_obs hp) ((Obs.const (4 * δ)).add (oa.smul (2 / δ ^ 3 + 2))) fun σ hσ => mex_le (sd E t) hp hσ hδ).trans (le_of_eq ?_)
  rw [(ex ch E n 0).av_add hρ (Obs.const _) (oa.smul _), (ex ch E n 0).av_const hρ, (ex ch E n 0).av_smul, ov_ex ch hρ, ex_split ch hρ n ht od]

/-- Continuous functions of the overlap of two draws. -/
def oG (G : ℝ → ℝ) (σ : Measure E) : ℝ := ∫ q, G ⟪q.1, q.2⟫ ∂(σ.prod σ)

theorem two_mem {σ : Measure E} (hσ : Sph σ) : ∀ᵐ q ∂(σ.prod σ), ⟪q.1, q.2⟫ ∈ Icc (-1:ℝ) 1 := hσ.ball.two_bd.mono fun _ hq => abs_le.mp (inner_le_one hq.1 hq.2)

theorem oG_int {G : ℝ → ℝ} (mG : Measurable G) {B : ℝ} (hB : ∀ r ∈ Icc (-1:ℝ) 1, |G r| ≤ B) {σ : Measure E} (hσ : Sph σ) : Integrable (fun q : E × E => G ⟪q.1, q.2⟫) (σ.prod σ) := by
  have := hσ.prob
  exact Integrable.of_bound (mG.comp (by fun_prop)).aestronglyMeasurable B ((two_mem hσ).mono fun q hq => hB _ hq)

theorem oG_obs {G : ℝ → ℝ} (mG : Measurable G) {B : ℝ} (hB : ∀ r ∈ Icc (-1:ℝ) 1, |G r| ≤ B) : Obs (E := E) (oG G) := by
  refine ⟨fun Ω _ κ _ => ?_, B, fun σ hσ => ?_⟩
  · have h : StronglyMeasurable fun q : Ω × (E × E) => G ⟪q.2.1, q.2.2⟫ := (mG.comp (by fun_prop : Measurable fun q : Ω × (E × E) => ⟪q.2.1, q.2.2⟫)).stronglyMeasurable
    have := (h.integral_kernel_prod_right' (κ := κ ×ₖ κ)).measurable
    simp_rw [Kernel.prod_apply] at this
    exact this
  · have := hσ.prob
    have h := norm_integral_le_of_norm_le (μ := σ.prod σ) (f := fun q : E × E => G ⟪q.1, q.2⟫) (integrable_const B) ((two_mem hσ).mono fun q hq => hB _ hq)
    simpa [oG] using h

theorem tst_fun (ch : Chan π h) (mψ : Measurable (Function.uncurry ψ)) (bψ : ∀ m u, |ψ m u| ≤ 1) {τ : Measure E} (hτ : Sph τ) {f : ℝ → ℝ} (ef : ∀ r ∈ Icc (-1:ℝ) 1, cc π h ψ r = f r) :
    (rw1 E ch).tst (rb ch ψ E) τ = oG f τ := by
  rw [tst_eq ch mψ bψ hτ]
  have := hτ.prob
  exact integral_congr_ae ((two_mem hτ).mono fun q hq => ef _ hq)
end

theorem sst_pos {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : 0 < sst (Ed d) s := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  unfold sst; rw [ed_dim, Real.toNNReal_pos]; positivity

/-- The excess tends to zero. -/
theorem mex_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hε : 0 < ε) : ∀ᶠ k in Rg l, (ex ch (Ed k.1) k.2 0).av (mex p) (sphU (Ed k.1)) ≤ ε := by
  set δ := ε / 8 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨s, hs, s0⟩ := ((ov_lim ch hl hu (show 0 < ε / (2 * (2 / δ ^ 3 + 2)) by positivity)).and self_mem_nhdsWithin).exists
  filter_upwards [hs, (Rg.dim hl).eventually_ge_atTop 1] with k hk d1
  have d1' : 1 ≤ k.1 := by exact_mod_cast d1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1'⟩⟩
  refine (mex_side ch sphU_sph k.2 (sst_pos d1' s0) hu.mem.1 δ0).trans ?_
  have := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 / δ ^ 3 + 2)
  have e : (2 / δ ^ 3 + 2) * (ε / (2 * (2 / δ ^ 3 + 2))) = ε / 2 := by field_simp
  rw [e] at this
  linarith

/-- **Limits of bounded tests without side observation.** -/
theorem tst_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (mψ : Measurable (Function.uncurry ψ)) (bψ : ∀ m u, |ψ m u| ≤ 1) {f : ℝ → ℝ} (cf : Continuous f) (ef : ∀ r ∈ Icc (-1:ℝ) 1, cc π h ψ r = f r) (hε : 0 < ε) :
    ∀ᶠ k in Rg l, |(ex ch (Ed k.1) k.2 0).av ((rw1 (Ed k.1) ch).tst (rb ch ψ (Ed k.1))) (sphU (Ed k.1)) - f p| ≤ ε := by
  have := ch.prob
  obtain ⟨A, A0, hA⟩ := cmpt_bd isCompact_Icc (K := Icc (-1:ℝ) 1) (G := fun r => |f r - f p|) (U := fun r => |r - p|) (by fun_prop) (by fun_prop) (fun r _ => abs_nonneg _)
    (fun r _ hr => by rw [sub_eq_zero.mp (abs_eq_zero.mp hr), sub_self, abs_zero]) (show 0 < ε / 4 by positivity)
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) cf.continuousOn
  set δ := ε / 16 with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨s, ⟨h1, h2⟩, s0⟩ := (((ov_lim ch hl hu (show 0 < ε / (4 * (A + 1)) by positivity)).and (nr_lim ch hl hu (show 0 < 2 * δ * (ε / 4) by positivity))).and self_mem_nhdsWithin).exists
  filter_upwards [h1, h2, (Rg.dim hl).eventually_ge_atTop 1] with k k1 k2 d1
  have d1' : 1 ≤ k.1 := by exact_mod_cast d1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1'⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  set T := (rw1 (Ed k.1) ch).tst (rb ch ψ (Ed k.1)) with hT
  have oT : Obs T := tst_obs ch mψ bψ
  set e := ex ch (Ed k.1) k.2 (sst (Ed k.1) s)
  have a1 := tst_av ch mψ bψ hρ k.2 (sst_pos d1' s0) δ0
  have a2 : (nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) - nr ch (sphU (Ed k.1)) k.2 0) / (2 * δ) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have od := obs_dv (E := Ed k.1) p
  have a3 : |e.av T (sphU (Ed k.1)) - f p| ≤ ε / 4 + A * ov ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) p := by
    have x : e.av T (sphU (Ed k.1)) - f p = e.av (fun σ => T σ - f p) (sphU (Ed k.1)) := by rw [e.av_sub hρ oT (Obs.const _), e.av_const hρ]
    rw [x]
    refine (e.av_abs _ _).trans ((e.av_mono hρ (oT.sub (Obs.const _)).abs ((Obs.const (ε / 4)).add (od.smul A)) fun σ hσ => ?_).trans (le_of_eq ?_))
    · have := hσ.prob
      have b : ∀ᵐ q ∂(σ.prod σ), |f ⟪q.1, q.2⟫ - f p| ≤ ε / 4 + A * |⟪q.1, q.2⟫ - p| := (two_mem hσ).mono fun q hq => hA _ hq
      have i2 : Integrable (fun q : Ed k.1 × Ed k.1 => ε / 4 + A * |⟪q.1, q.2⟫ - p|) (σ.prod σ) := (integrable_const _).fun_add ((hσ.ball.dv_int p).const_mul A)
      have i0 := oG_int cf.measurable hBf hσ
      have i1 : Integrable (fun q : Ed k.1 × Ed k.1 => f ⟪q.1, q.2⟫ - f p) (σ.prod σ) := i0.sub (integrable_const _)
      have y : T σ - f p = ∫ q, (f ⟪q.1, q.2⟫ - f p) ∂(σ.prod σ) := by
        rw [integral_sub i0 (integrable_const _), hT, tst_fun ch mψ bψ hσ ef]; simp [oG]
      rw [y]
      refine abs_integral_le_integral_abs.trans ((integral_mono_ae i1.abs i2 b).trans (le_of_eq ?_))
      rw [integral_add (integrable_const _) ((hσ.ball.dv_int p).const_mul A), integral_const_mul]; simp [dv]
    · rw [e.av_add hρ (Obs.const _) (od.smul A), e.av_const hρ, e.av_smul, ov_ex ch hρ]
  have a4 : A * ov ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) p ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left k1 A0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have a5 := abs_sub_le ((ex ch (Ed k.1) k.2 0).av T (sphU (Ed k.1))) (e.av T (sphU (Ed k.1))) (f p)
  rw [abs_sub_comm ((ex ch (Ed k.1) k.2 0).av T (sphU (Ed k.1))) (e.av T (sphU (Ed k.1)))] at a5
  linarith

/-- Overlaps concentrate where one test function is largest. -/
theorem conc (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (mψ : Measurable (Function.uncurry ψ)) (bψ : ∀ m u, |ψ m u| ≤ 1) {f : ℝ → ℝ} (cf : Continuous f) (ef : ∀ r ∈ Icc (-1:ℝ) 1, cc π h ψ r = f r) {a : ℝ}
    {G : ℝ → ℝ} (cG : Continuous G) (hf : ∀ r ∈ Icc (-p) p, a * f r ≤ a * f p) (hG : ∀ r ∈ Icc (-p) p, a * f r = a * f p → G r ≤ 0) (hε : 0 < ε) :
    ∀ᶠ k in Rg l, (ex ch (Ed k.1) k.2 0).av (oG G) (sphU (Ed k.1)) ≤ ε := by
  have := ch.prob
  obtain ⟨A, A0, B, B0, H⟩ := sel_ov (f := fun r => a * f r) (G := G) (by fun_prop) cG.continuousOn hu.mem.1 hu.mem.2.le hf hG (show 0 < ε / 3 by positivity)
  obtain ⟨BG, hBG⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) cG.continuousOn
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1) cf.continuousOn
  filter_upwards [tst_lim ch hl hu mψ bψ cf ef (show 0 < ε / (3 * (A * |a| + 1)) by positivity), mex_lim ch hl hu (show 0 < ε / (3 * (B + 1)) by positivity), (Rg.dim hl).eventually_ge_atTop 1] with k k1 k2 d1
  have d1' : 1 ≤ k.1 := by exact_mod_cast d1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1'⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  set T := (rw1 (Ed k.1) ch).tst (rb ch ψ (Ed k.1)) with hT
  have oT : Obs T := tst_obs ch mψ bψ
  have oM : Obs (E := Ed k.1) (mex p) := mex_obs hu.mem.1
  set e := ex ch (Ed k.1) k.2 0
  have o1 : Obs fun σ => a * f p - a * T σ := (Obs.const _).sub (oT.smul a)
  have b := e.av_mono hρ (oG_obs cG.measurable hBG) (((Obs.const (ε / 3)).add (o1.smul A)).add (oM.smul B)) fun σ hσ => by
    have := hσ.prob
    have i0 := oG_int cf.measurable hBf hσ
    have iE : Integrable (fun q : Ed k.1 × Ed k.1 => exc p q) (σ.prod σ) := Integrable.of_bound (exc_cont p).aestronglyMeasurable 1 (hσ.ball.two_bd.mono fun q hq => by
      rw [Real.norm_of_nonneg (exc_nn _ _)]; exact exc_le hu.mem.1 hq.1 hq.2)
    have i1 : Integrable (fun q : Ed k.1 × Ed k.1 => a * f p - a * f ⟪q.1, q.2⟫) (σ.prod σ) := (integrable_const _).sub (i0.const_mul a)
    have ia : ∫ q : Ed k.1 × Ed k.1, a * f ⟪q.1, q.2⟫ ∂(σ.prod σ) = a * oG f σ := integral_const_mul _ _
    refine (integral_mono_ae (oG_int cG.measurable hBG hσ) (((integrable_const (ε / 3)).fun_add (i1.const_mul A)).fun_add (iE.const_mul B)) ((two_mem hσ).mono fun q hq => H _ hq)).trans (le_of_eq ?_)
    rw [integral_add ((integrable_const (ε / 3)).fun_add (i1.const_mul A)) (iE.const_mul B), integral_add (integrable_const (ε / 3)) (i1.const_mul A), integral_const_mul, integral_const_mul,
      integral_sub (integrable_const _) (i0.const_mul a), ia, hT, tst_fun ch mψ bψ hσ ef]
    simp only [integral_const, probReal_univ, one_smul]; rfl
  rw [e.av_add hρ ((Obs.const (ε / 3)).add (o1.smul A)) (oM.smul B), e.av_add hρ (Obs.const (ε / 3)) (o1.smul A), e.av_const hρ, e.av_smul, e.av_smul, e.av_sub hρ (Obs.const _) (oT.smul a), e.av_const hρ, e.av_smul] at b
  have c1 : A * (a * f p - a * e.av T (sphU (Ed k.1))) ≤ ε / 3 := by
    have x : a * f p - a * e.av T (sphU (Ed k.1)) ≤ |a| * (ε / (3 * (A * |a| + 1))) := by
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left x A0).trans ?_
    rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have c2 : B * e.av (mex p) (sphU (Ed k.1)) ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left k2 B0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- The test function belonging to a non-constant transform is largest exactly at overlaps of size `p`. -/
theorem trig_max (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) (par : (∀ x, φ (-x) = φ x) ∨ (∀ x, φ (-x) = -φ x)) (hp : 0 < p) {t : ℝ} (ht : 0 < t) (hne : ltr π h φ A t ≠ ltr π h φ A 0) :
    ∃ w a : ℝ, 0 < a * (ltr π h φ A (w * p) - ltr π h φ A 0) ∧ ∀ r ∈ Icc (-p) p, a * ltr π h φ A (w * r) ≤ a * ltr π h φ A (w * p) ∧ (a * ltr π h φ A (w * r) = a * ltr π h φ A (w * p) → |r| = p) := by
  have cL := ltr_cont ch T mA
  obtain ⟨t0, h0, h1, h2⟩ := fpick cL ht hne
  set L := ltr π h φ A
  have e0 : t0 / p * p = t0 := by field_simp
  have q0 : 0 < |L t0 - L 0| := abs_pos.mpr (sub_ne_zero.mpr h1)
  obtain ⟨a, aa, a1⟩ : ∃ a : ℝ, a * (L t0 - L 0) = |L t0 - L 0| ∧ ∀ x, a * x ≤ |x| := by
    rcases abs_choice (L t0 - L 0) with e | e
    · exact ⟨1, by rw [one_mul, e], fun x => by rw [one_mul]; exact le_abs_self x⟩
    · exact ⟨-1, by rw [neg_one_mul, e], fun x => by rw [neg_one_mul]; exact neg_le_abs x⟩
  have key {r : ℝ} (hr : r ∈ Icc (-p) p) : a * (L (t0 / p * r) - L 0) ≤ |L t0 - L 0| ∧ (|r| < p → a * (L (t0 / p * r) - L 0) < |L t0 - L 0|) := by
    have w0 : 0 < t0 / p := by positivity
    have ab : |L (t0 / p * r) - L 0| = |L (t0 / p * |r|) - L 0| := by
      rcases abs_choice r with hr' | hr'
      · rw [hr']
      · rw [hr', mul_neg]; exact (ltr_par par _).symm
    have rp : |r| ≤ p := abs_le.mpr hr
    have st (hh : |r| < p) : a * (L (t0 / p * r) - L 0) < |L t0 - L 0| := by
      refine (a1 _).trans_lt ?_
      rw [ab]
      refine h2 _ (by positivity) ?_
      calc t0 / p * |r| < t0 / p * p := mul_lt_mul_of_pos_left hh w0
        _ = t0 := e0
    refine ⟨?_, st⟩
    rcases rp.lt_or_eq with hh | hh
    · exact (st hh).le
    · refine (a1 _).trans (le_of_eq ?_)
      rw [ab, hh, e0]
  refine ⟨t0 / p, a, by rw [e0, aa]; exact q0, fun r hr => ?_⟩
  obtain ⟨k1, k2⟩ := key hr
  rw [e0]
  rw [← aa] at k1 k2
  refine ⟨by linarith, fun he => ?_⟩
  by_contra hc
  have := k2 ((abs_le.mpr hr).lt_of_ne hc)
  linarith

theorem cc_ltr (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) (w : ℝ) : Continuous (fun r => Real.exp (-w ^ 2 / 2) * ltr π h φ A (w * r)) ∧
    ∀ r ∈ Icc (-1:ℝ) 1, cc π h (tf φ A w) r = Real.exp (-w ^ 2 / 2) * ltr π h φ A (w * r) := by
  have cL := ltr_cont ch T mA
  exact ⟨by fun_prop, fun r hr => cc_tf ch T mA w (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr))⟩

/-- **The absolute overlap concentrates at `p`.** -/
theorem ov_abs (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hS : Sy π h) (hε : 0 < ε) :
    ∀ᶠ k in Rg l, (ex ch (Ed k.1) k.2 0).av (oG fun r => |(|r| - p)|) (sphU (Ed k.1)) ≤ ε := by
  obtain ⟨A, mA, T, T0, hT⟩ := cos_test ch hl hu hp hS
  obtain ⟨w, a, -, h2⟩ := trig_max ch Tf.cos mA (Or.inl Real.cos_neg) hp T0 hT
  obtain ⟨c1, c2⟩ := cc_ltr ch Tf.cos mA w
  have ex0 := Real.exp_pos (-w ^ 2 / 2)
  refine conc ch hl hu (tf_meas Tf.cos mA w) (tf_le Tf.cos w) c1 c2 (a := a) (by fun_prop) (fun r hr => ?_) (fun r hr he => ?_) hε
  · have := mul_le_mul_of_nonneg_left (h2 r hr).1 ex0.le; linarith
  · rw [(h2 r hr).2 (mul_left_cancel₀ ex0.ne' (by linarith)), sub_self, abs_zero]

/-- **Without a sign symmetry the overlap concentrates at `p`.** -/
theorem ov_zero (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hS : ¬ Sy π h) (hε : 0 < ε) :
    ∀ᶠ k in Rg l, ov ch (sphU (Ed k.1)) k.2 0 p ≤ ε := by
  obtain ⟨A, mA, T, T0, hT⟩ := sin_test ch hS
  obtain ⟨w, a, h0, h2⟩ := trig_max ch Tf.sin mA (Or.inr Real.sin_neg) hp T0 hT
  obtain ⟨c1, c2⟩ := cc_ltr ch Tf.sin mA w
  have ex0 := Real.exp_pos (-w ^ 2 / 2)
  have H := conc ch hl hu (tf_meas Tf.sin mA w) (tf_le Tf.sin w) c1 c2 (a := a) (G := fun r => |r - p|) (by fun_prop) (fun r hr => by
    have := mul_le_mul_of_nonneg_left (h2 r hr).1 ex0.le; linarith) (fun r hr he => by
    have he := mul_left_cancel₀ ex0.ne' (by linarith : Real.exp (-w ^ 2 / 2) * (a * ltr π h Real.sin A (w * r)) = Real.exp (-w ^ 2 / 2) * (a * ltr π h Real.sin A (w * p)))
    have hr' := (h2 r hr).2 he
    rcases abs_choice r with e | e
    · rw [← e, hr', sub_self, abs_zero]
    · exfalso
      have rr : r = -p := by linarith
      have z : ltr π h Real.sin A 0 = 0 := by unfold ltr; rw [kt_sin_zero, mul_zero]
      have o : ltr π h Real.sin A (w * r) = -ltr π h Real.sin A (w * p) := by rw [rr, mul_neg]; unfold ltr; rw [kt_sin_neg, neg_sq, mul_neg]
      rw [o] at he
      rw [z] at h0
      linarith) hε
  filter_upwards [H, (Rg.dim hl).eventually_ge_atTop 1] with k hk d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  rw [ov_ex ch sphU_sph]; exact hk
end Full
