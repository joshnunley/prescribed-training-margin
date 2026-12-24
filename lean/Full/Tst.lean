import Full.Tvr
/-! **Bounded tests of the next row** and the overlap of two posterior draws. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {ψ : S → ℝ → ℝ}

/-- Mean of a test function of the mark and a correlated scalar. -/
def cc (π : Measure S) (h ψ : S → ℝ → ℝ) (r : ℝ) : ℝ := ∫ p : S × (ℝ × ℝ), h p.1 p.2.1 * ψ p.1 (r * p.2.1 + √(1 - r ^ 2) * p.2.2) ∂(π.prod (g1.prod g1))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_vv (v v' : E) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    (stdGaussian E).map (fun x => (⟪x, v⟫, ⟪x, v'⟫)) = (g1.prod g1).map fun p => (p.1, ⟪v, v'⟫ * p.1 + √(1 - ⟪v, v'⟫ ^ 2) * p.2) := by
  refine pair_map (by fun_prop) (by fun_prop) ?_ fun s t => ?_
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (inner_le_one hv.le hv'.le)
  · have h := charFun_stdGaussian (E := E) (s • v + t • v')
    rw [charFun_apply] at h
    simp_rw [inner_add_right, real_inner_smul_right] at h
    rw [h, ← Complex.ofReal_pow, @norm_add_sq_real, norm_smul, norm_smul, hv, hv', real_inner_smul_left, real_inner_smul_right]
    congr 4
    simp only [Real.norm_eq_abs, mul_one, sq_abs]; ring

theorem cc_vv (ch : Chan π h) (mψ : Measurable (Function.uncurry ψ)) (v v' : E) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
    ∫ y : S × E, h y.1 ⟪y.2, v⟫ * ψ y.1 ⟪y.2, v'⟫ ∂(π.prod (stdGaussian E)) = cc π h ψ ⟪v, v'⟫ := by
  have := ch.prob
  have mF : Measurable fun q : S × (ℝ × ℝ) => h q.1 q.2.1 * ψ q.1 q.2.2 :=
    (ch.meas.comp (by fun_prop : Measurable fun q : S × (ℝ × ℝ) => (q.1, q.2.1))).mul (mψ.comp (by fun_prop : Measurable fun q : S × (ℝ × ℝ) => (q.1, q.2.2)))
  have m1 : Measurable fun x : E => (⟪x, v⟫, ⟪x, v'⟫) := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => (p.1, ⟪v, v'⟫ * p.1 + √(1 - ⟪v, v'⟫ ^ 2) * p.2) := by fun_prop
  have a := Measure.map_prod_map π (stdGaussian E) measurable_id m1
  have b := Measure.map_prod_map π (g1.prod g1) measurable_id m2
  rw [pair_vv v v' hv hv', b] at a
  have i1 := integral_map (μ := π.prod (stdGaussian E)) (measurable_id.prodMap m1).aemeasurable mF.aestronglyMeasurable
  have i2 := integral_map (μ := π.prod (g1.prod g1)) (measurable_id.prodMap m2).aemeasurable mF.aestronglyMeasurable
  exact i1.symm.trans ((congrArg (fun μ => ∫ q, h q.1 q.2.1 * ψ q.1 q.2.2 ∂μ) a.symm).trans i2)

/-- The test function applied to the margin of the next row in a given direction. -/
def rb (ch : Chan π h) (ψ : S → ℝ → ℝ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (rw1 E ch).Ω → E → ℝ := fun (y : S × E) v => ψ y.1 ⟪y.2, v⟫

variable (ch : Chan π h) (mψ : Measurable (Function.uncurry ψ)) (bψ : ∀ m u, |ψ m u| ≤ 1)
include mψ

theorem rb_meas : Measurable (Function.uncurry (rb ch ψ E)) := mψ.comp (by fun_prop : Measurable fun q : (S × E) × E => (q.1.1, ⟪q.1.2, q.2⟫))

include bψ
theorem tst_eq {τ : Measure E} (hτ : Sph τ) : (rw1 E ch).tst (rb ch ψ E) τ = ∫ q, cc π h ψ ⟪q.1, q.2⟫ ∂(τ.prod τ) := by
  have := hτ.prob
  have mb := rb_meas (E := E) ch mψ
  have mL := (rw1 E ch).meas
  have i1 : Integrable (fun p : (rw1 E ch).Ω × (E × E) => (rw1 E ch).L p.1 p.2.1) ((rw1 E ch).P.prod (τ.prod τ)) := by
    have mp : MeasurePreserving (fun p : (rw1 E ch).Ω × (E × E) => (p.1, p.2.1)) ((rw1 E ch).P.prod (τ.prod τ)) ((rw1 E ch).P.prod τ) :=
      (MeasurePreserving.id _).prod measurePreserving_fst
    exact mp.integrable_comp_of_integrable ((rw1 E ch).joint hτ)
  have m2 : Measurable fun p : (rw1 E ch).Ω × (E × E) => rb ch ψ E p.1 p.2.2 := mb.comp (by fun_prop : Measurable fun p : (rw1 E ch).Ω × (E × E) => (p.1, p.2.2))
  have i2 : Integrable (Function.uncurry fun (ω : (rw1 E ch).Ω) (q : E × E) => (rw1 E ch).L ω q.1 * rb ch ψ E ω q.2) ((rw1 E ch).P.prod (τ.prod τ)) :=
    i1.mul_bdd (c := 1) m2.aestronglyMeasurable (Eventually.of_forall fun p => bψ _ _)
  have e1 : (rw1 E ch).tst (rb ch ψ E) τ = ∫ ω, ∫ q : E × E, (rw1 E ch).L ω q.1 * rb ch ψ E ω q.2 ∂(τ.prod τ) ∂(rw1 E ch).P :=
    integral_congr_ae (Eventually.of_forall fun ω => (integral_prod_mul _ _).symm)
  rw [e1, integral_integral_swap i2]
  refine integral_congr_ae ?_
  have a := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ)).ae hτ.nm
  have b := (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae hτ.nm
  filter_upwards [a, b] with q h1 h2
  exact cc_vv ch mψ q.1 q.2 h1 h2

theorem tst_bd {τ : Measure E} (hτ : Sph τ) : |(rw1 E ch).tst (rb ch ψ E) τ| ≤ 1 := by
  have := hτ.prob
  have bd (ω : (rw1 E ch).Ω) : |∫ v, rb ch ψ E ω v ∂τ| ≤ 1 := by
    have h := norm_integral_le_of_norm_le (μ := τ) (f := rb ch ψ E ω) (integrable_const 1) (Eventually.of_forall fun v => bψ _ _)
    simpa using h
  have h := norm_integral_le_of_norm_le (μ := (rw1 E ch).P) (f := fun ω => (rw1 E ch).ev τ ω * ∫ v, rb ch ψ E ω v ∂τ) ((rw1 E ch).ev_int hτ) (Eventually.of_forall fun ω => by
    rw [norm_mul, Real.norm_of_nonneg ((rw1 E ch).ev_nn _ _)]
    exact mul_le_of_le_one_right ((rw1 E ch).ev_nn _ _) (bd ω))
  rwa [(rw1 E ch).ev_one hτ] at h

theorem tst_obs : Obs ((rw1 E ch).tst (rb ch ψ E)) := by
  refine ⟨fun Ω _ κ _ => ?_, 1, fun σ hσ => tst_bd ch mψ bψ hσ⟩
  have m1 := (rw1 E ch).obs_ev Ω κ
  have m2 : Measurable fun p : Ω × (rw1 E ch).Ω => ∫ v, rb ch ψ E p.2 v ∂(κ p.1) := by
    let κ' : Kernel (Ω × (rw1 E ch).Ω) E := κ.comap Prod.fst measurable_fst
    have h : StronglyMeasurable fun q : (Ω × (rw1 E ch).Ω) × E => rb ch ψ E q.1.2 q.2 :=
      ((rb_meas ch mψ).comp (by fun_prop : Measurable fun q : (Ω × (rw1 E ch).Ω) × E => (q.1.2, q.2))).stronglyMeasurable
    exact (h.integral_kernel_prod_right' (κ := κ')).measurable
  exact ((m1.mul m2).stronglyMeasurable.integral_prod_right' (ν := (rw1 E ch).P)).measurable

/-- **Bounded tests hardly feel the side observation** if the entropy of the next row does not. -/
theorem tst_av {ρ : Measure E} (hρ : Sph ρ) (n : ℕ) {t : ℝ≥0} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    |(ex ch E n t).av ((rw1 E ch).tst (rb ch ψ E)) ρ - (ex ch E n 0).av ((rw1 E ch).tst (rb ch ψ E)) ρ| ≤ (nr ch ρ n t - nr ch ρ n 0) / (2 * δ) + 2 * δ := by
  set G := (rw1 E ch).tst (rb ch ψ E)
  have oG : Obs G := tst_obs ch mψ bψ
  have oi := (rw1 E ch).obs_inf
  have key {F : Measure E → ℝ} (oF : Obs F) : (ex ch E n t).av F ρ = (ex ch E n 0).av ((sd E t).av F) ρ := by
    have := (ex_add ch (E := E) n 0 ht).av hρ oF
    rw [zero_add] at this
    rw [← this, (ex ch E n 0).av_mul _ hρ oF]
  have e2 : nr ch ρ n t = (ex ch E n 0).av ((sd E t).av (rw1 E ch).inf) ρ := key oi
  rw [key oG, ← (ex ch E n 0).av_sub hρ ((sd E t).obs_av oG) oG]
  have o2 : Obs fun σ => ((sd E t).av (rw1 E ch).inf σ - (rw1 E ch).inf σ) * (1 / (2 * δ)) + 2 * δ := ((((sd E t).obs_av oi).sub oi).mul (Obs.const _)).add (Obs.const _)
  refine ((ex ch E n 0).av_abs _ ρ).trans (((ex ch E n 0).av_mono hρ (((sd E t).obs_av oG).sub oG).abs o2 fun σ hσ => ?_).trans (le_of_eq ?_))
  · have := (sd E t).tst_near (rw1 E ch) hσ (rb_meas ch mψ) (fun ω v => bψ _ _) hδ
    rw [(sd E t).law_int hσ] at this
    rw [mul_one_div]; exact this
  · rw [(ex ch E n 0).av_add hρ ((((sd E t).obs_av oi).sub oi).mul (Obs.const _)) (Obs.const _), (ex ch E n 0).av_const hρ]
    have c : (fun σ => ((sd E t).av (rw1 E ch).inf σ - (rw1 E ch).inf σ) * (1 / (2 * δ))) = fun σ => (1 / (2 * δ)) * ((sd E t).av (rw1 E ch).inf σ - (rw1 E ch).inf σ) := by
      funext σ; ring
    rw [c, (ex ch E n 0).av_smul, (ex ch E n 0).av_sub hρ ((sd E t).obs_av oi) oi, ← e2]; unfold nr; ring
end
end Full
