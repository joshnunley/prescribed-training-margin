import Full.Tan3
/-! **The equation of the posterior mean** in the proportional limit. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Second moment of the side observation. -/
theorem side_mom (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun ω : Dt S E n => ‖ω.2‖ ^ 2) (dl ch ρ n (sst E s)) ∧ ∫ ω, ‖ω.2‖ ^ 2 ∂(dl ch ρ n (sst E s)) ≤ 2 * (s + 1) * Module.finrank ℝ E := by
  have := hρ.prob
  set d := Module.finrank ℝ E
  have mF : Measurable fun ω : Dt S E n => ENNReal.ofReal (‖ω.2‖ ^ 2) := by fun_prop
  have key : ∫⁻ ω, ENNReal.ofReal (‖ω.2‖ ^ 2) ∂(dl ch ρ n (sst E s)) ≤ ENNReal.ofReal (2 * (s + 1) * d) := by
    let τ : E → Measure (Dt S E n) := (dat ch E n (sst E s)).tr
    have mτ : Measurable τ := (dat ch E n (sst E s)).tr_meas
    have e1 : dl ch ρ n (sst E s) = ρ.bind τ := (dat ch E n (sst E s)).law_bind hρ
    rw [e1, Measure.lintegral_bind mτ.aemeasurable mF.aemeasurable]
    have b : ∀ᵐ v ∂ρ, ∫⁻ ω, ENNReal.ofReal (‖ω.2‖ ^ 2) ∂(τ v) ≤ ENNReal.ofReal (2 * (s + 1) * d) := by
      filter_upwards [hρ.nm] with v hv
      have e2 : τ v = (Measure.pi fun _ : Fin n => (rw1 E ch).tr v).prod ((sd E (sst E s)).tr v) := Ex.fam_tr (sd E (sst E s)) (rw1 E ch) n hv
      have := (rw1 E ch).tr_prob hv
      have := (sd E (sst E s)).tr_prob hv
      rw [e2, ← side_eq hs v]
      have mT : Measurable fun g : E => √s • (√(Module.finrank ℝ E) • v) + g := by fun_prop
      have := Measure.isProbabilityMeasure_map (μ := stdGaussian E) mT.aemeasurable
      have mg : Measurable fun y : E => ENNReal.ofReal (‖y‖ ^ 2) := by fun_prop
      have e3 := lintegral_prod_mul (μ := Measure.pi fun _ : Fin n => (rw1 E ch).tr v) (ν := (stdGaussian E).map fun g : E => √s • (√(Module.finrank ℝ E) • v) + g)
        (f := fun _ => 1) (g := fun y => ENNReal.ofReal (‖y‖ ^ 2)) aemeasurable_const mg.aemeasurable
      simp only [one_mul, lintegral_const, measure_univ, mul_one] at e3
      refine (le_of_eq e3).trans ?_
      rw [lintegral_map mg mT]
      have i : Integrable (fun g : E => 2 * (s * d) + 2 * ‖g‖ ^ 2) (stdGaussian E) := (integrable_const _).fun_add (norm_sq_int.const_mul 2)
      have le (g : E) : ‖√s • (√(Module.finrank ℝ E) • v) + g‖ ^ 2 ≤ 2 * (s * d) + 2 * ‖g‖ ^ 2 := by
        have h1 : ‖√s • (√(Module.finrank ℝ E) • v)‖ ^ 2 = s * d := by
          rw [norm_smul, norm_smul, hv, mul_one, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hs, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [← h1]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (√s • (√(Module.finrank ℝ E) • v)) g) 2
        nlinarith [sq_nonneg (‖√s • (√(Module.finrank ℝ E) • v)‖ - ‖g‖)]
      refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (le g)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun g => by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [integral_add (integrable_const _) (norm_sq_int.const_mul 2), integral_const_mul 2 fun g : E => ‖g‖ ^ 2, norm_sq_mean]
      simp; ring
    exact (lintegral_mono_ae b).trans (by simp)
  have i : Integrable (fun ω : Dt S E n => ‖ω.2‖ ^ 2) (dl ch ρ n (sst E s)) := by
    refine ⟨(by fun_prop : Measurable fun ω : Dt S E n => ‖ω.2‖ ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ω => by positivity)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key

/-- Log likelihood of the data as a smooth function of the direction. -/
theorem Smo.dat_gr (T : Smo h h1 h2 c C Λ) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : ∃ B,
    Gr (fun v => ∑ i, Real.log (h (ω.1 i).1 ⟪(ω.1 i).2, v⟫) + ⟪√t • ω.2, v⟫) (fun v => ∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2) B := by
  have c0 := T.pos
  refine ⟨∑ i : Fin n, (|Real.log c| + |Real.log C|) + ∑ i, Λ / c * ‖(ω.1 i).2‖ + ‖√t • ω.2‖, ?_, ?_, ?_, ?_⟩
  · intro v
    have h1 (i : Fin n) : HasFDerivAt (fun v => Real.log (h (ω.1 i).1 ⟪(ω.1 i).2, v⟫)) (scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • innerSL ℝ (ω.1 i).2) v := by
      have a1 : HasFDerivAt (fun v : E => ⟪(ω.1 i).2, v⟫) (innerSL ℝ (ω.1 i).2) v := (innerSL ℝ (ω.1 i).2).hasFDerivAt
      have a2 := (T.d1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫).log (c0.trans_le (T.lo _ _)).ne'
      exact a2.comp_hasFDerivAt v a1
    have h2 : HasFDerivAt (fun v : E => ⟪√t • ω.2, v⟫) (innerSL ℝ (√t • ω.2)) v := (innerSL ℝ (√t • ω.2)).hasFDerivAt
    have h3 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1 i).fun_add h2
    refine h3.congr_fderiv ?_
    rw [map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  · refine (Finset.measurable_fun_sum _ fun i _ => Measurable.smul_const ?_ _).add_const _
    exact T.scr_meas.comp (by fun_prop : Measurable fun v : E => ((ω.1 i).1, ⟪(ω.1 i).2, v⟫))
  · intro v hv
    have a1 : |∑ i, Real.log (h (ω.1 i).1 ⟪(ω.1 i).2, v⟫)| ≤ ∑ i : Fin n, (|Real.log c| + |Real.log C|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have l1 := Real.log_le_log c0 (T.lo (ω.1 i).1 ⟪(ω.1 i).2, v⟫)
      have l2 := Real.log_le_log (c0.trans_le (T.lo (ω.1 i).1 ⟪(ω.1 i).2, v⟫)) ((le_abs_self _).trans ((T.bl (ω.1 i).1).bd ⟪(ω.1 i).2, v⟫))
      rw [abs_le]
      have := neg_abs_le (Real.log c); have := le_abs_self (Real.log C); have := abs_nonneg (Real.log c); have := abs_nonneg (Real.log C)
      constructor <;> linarith
    have a2 : |⟪√t • ω.2, v⟫| ≤ ‖√t • ω.2‖ := (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one])
    have a3 : 0 ≤ ∑ i, Λ / c * ‖(ω.1 i).2‖ := Finset.sum_nonneg fun i _ => mul_nonneg ((abs_nonneg _).trans (T.scr_bd (ω.1 i).1 0)) (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    linarith
  · intro v _
    have a1 : ‖∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2‖ ≤ ∑ i, Λ / c * ‖(ω.1 i).2‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (T.scr_bd _ _) (norm_nonneg _)
    have a3 : 0 ≤ ∑ i : Fin n, (|Real.log c| + |Real.log C|) := Finset.sum_nonneg fun i _ => by positivity
    refine (norm_add_le _ _).trans ?_
    linarith

/-- Balance of the gradient under the posterior law. -/
theorem Smo.dat_bal (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hr : Ex.Rot ρ) (n : ℕ) (t : ℝ≥0) : ∀ᵐ ω ∂(dl ch ρ n t), ∀ a : E,
    ∫ v, (⟪v, a⟫ • (∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2) -
      ⟪∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2, a⟫ • v) ∂(dp ch ρ n t ω) = 0 := by
  have := hρ.prob
  have g1 : ∀ᵐ ω ∂(dl ch ρ n t), 0 < (dat ch E n t).ev ρ ω := (dat ch E n t).law_pos
  have g2 : ∀ᵐ ω ∂(dl ch ρ n t), Integrable ((dat ch E n t).L ω) ρ := ((dat ch E n t).law_ac ρ).ae_le ((dat ch E n t).good hρ)
  filter_upwards [g1, g2] with ω p0 iL a
  obtain ⟨B, g⟩ := T.dat_gr n t ω
  have h3 := (dat ch E n t).po_smul iL fun v => ⟪v, a⟫ • (∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2) -
      ⟪∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2, a⟫ • v
  have h4 : ∫ v, (dat ch E n t).L ω v • (⟪v, a⟫ • (∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2) -
      ⟪∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2, a⟫ • v) ∂ρ = 0 := by
    have e : ∀ᵐ v ∂ρ, (dat ch E n t).L ω v = Real.exp (-(t / 2)) * Real.exp (∑ i, Real.log (h (ω.1 i).1 ⟪(ω.1 i).2, v⟫) + ⟪√t • ω.2, v⟫) := by
      filter_upwards [hρ.nm] with v hv
      change (∏ j, h (ω.1 j).1 ⟪(ω.1 j).2, v⟫) * Real.exp (en t (√t • ω.2) v) = _
      rw [Real.exp_add, Real.exp_sum]
      have : ∏ i, Real.exp (Real.log (h (ω.1 i).1 ⟪(ω.1 i).2, v⟫)) = ∏ j, h (ω.1 j).1 ⟪(ω.1 j).2, v⟫ :=
        Finset.prod_congr rfl fun i _ => Real.exp_log (T.pos.trans_le (T.lo _ _))
      rw [this, en, hv, sub_eq_add_neg, Real.exp_add]
      have e5 : -((t:ℝ) * 1 ^ 2 / 2) = -(t / 2) := by ring
      rw [e5]; ring
    have e6 := integral_congr_ae (e.mono fun v hv => congrArg (fun z : ℝ => z • (⟪v, a⟫ • (∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2) -
      ⟪∑ i, scr h h1 (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2 + √t • ω.2, a⟫ • v)) hv)
    refine e6.trans ?_
    simp_rw [mul_smul]
    rw [integral_smul, (g.bal hρ hr a).2, smul_zero]
  rw [h4] at h3
  exact (smul_eq_zero.mp h3).resolve_left p0.ne'

end
end Full
