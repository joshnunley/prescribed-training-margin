import Full.Ref1
/-! Transport inequality for the reference law, and the bound for the logarithm of the density of the data. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

instance [MeasurableEq S] : MeasurableEq (S × ℝ) := by
  refine ⟨?_⟩
  have h1 : MeasurableSet {q : (S × ℝ) × (S × ℝ) | q.1.1 = q.2.1} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {q : (S × ℝ) × (S × ℝ) | q.1.2 = q.2.2} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have e : diagonal (S × ℝ) = {q : (S × ℝ) × (S × ℝ) | q.1.1 = q.2.1} ∩ {q : (S × ℝ) × (S × ℝ) | q.1.2 = q.2.2} := by
    ext q; simp [Prod.ext_iff]
  rw [e]; exact h1.inter h2

/-- Cost of a change of the direction, the pairs, the side observation and the matrix. -/
def cb (a : ℝ) (q q' : Sb S E n × (Fin n → E)) : ℝ≥0∞ :=
  (sqE (a⁻¹ • q.1.1) (a⁻¹ • q'.1.1) + ((∑ i, dc (q.1.2.1 i) (q'.1.2.1 i)) + sqE q.1.2.2 q'.1.2.2)) + sqM q.2 q'.2

theorem dcs_meas [MeasurableEq S] : Measurable (Function.uncurry fun x y : Fin n → S × ℝ => ∑ i, dc (x i) (y i)) := by
  have h1 : Measurable fun q : (Fin n → S × ℝ) × (Fin n → S × ℝ) => ∑ i, Function.uncurry dc (q.1 i, q.2 i) :=
    Finset.measurable_sum _ fun i _ => (dc_meas (X := S × ℝ)).comp (by fun_prop : Measurable fun q : (Fin n → S × ℝ) × (Fin n → S × ℝ) => (q.1 i, q.2 i))
  exact h1

theorem cb_meas [MeasurableEq S] (a : ℝ) : Measurable (Function.uncurry (cb (S := S) (E := E) (n := n) a)) := by
  have m1 := (sqE_meas (E := E)).comp (by fun_prop : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => (a⁻¹ • q.1.1.1, a⁻¹ • q.2.1.1))
  have m2 := (dcs_meas (S := S) (n := n)).comp (by fun_prop : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => (q.1.1.2.1, q.2.1.2.1))
  have m3 := (sqE_meas (E := E)).comp (by fun_prop : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => (q.1.1.2.2, q.2.1.2.2))
  have m4 := (sqM_meas (E := E) (n := n)).comp (by fun_prop : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => (q.1.2, q.2.2))
  exact (m1.add (m2.add m3)).add m4

/-- Squared distance after a change of scale. -/
def sqs (a : ℝ) (x y : E) : ℝ≥0∞ := sqE (a⁻¹ • x) (a⁻¹ • y)

theorem sqs_meas (a : ℝ) : Measurable (Function.uncurry (sqs (E := E) a)) := (by fun_prop : Measurable fun q : E × E => ‖a⁻¹ • q.1 - a⁻¹ • q.2‖ ^ 2).ennreal_ofReal

theorem tc_scale {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) : TC ((stdGaussian E).map fun x => a • x) (sqs a) 3 (ENNReal.ofReal δ) := by
  obtain ⟨e, ee⟩ : ∃ e : E ≃ᵐ E, ∀ x, e x = a • x := ⟨(Homeomorph.smulOfNeZero a ha.ne').toMeasurableEquiv, fun _ => rfl⟩
  have e1 : (fun x : E => a • x) = e := by funext x; exact (ee x).symm
  have m1 : MeasurePreserving e (stdGaussian E) ((stdGaussian E).map fun x => a • x) := by rw [e1]; exact e.measurable.measurePreserving _
  refine TC.equiv (tc_std hδ) e m1 (sqs_meas a) fun x y => ?_
  rw [sqs, ee, ee, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, one_smul]

theorem TC.three {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {τ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] {c1 : X → X → ℝ≥0∞} {c2 : Y → Y → ℝ≥0∞} {c3 : Z → Z → ℝ≥0∞} {C δ1 δ2 δ3 : ℝ≥0∞} (t1 : TC μ c1 C δ1) (t2 : TC ν c2 C δ2) (t3 : TC τ c3 C δ3)
    (m1 : Measurable (Function.uncurry c1)) (m2 : Measurable (Function.uncurry c2)) (m3 : Measurable (Function.uncurry c3)) :
    TC (μ.prod (ν.prod τ)) (fun p q => c1 p.1 q.1 + (c2 p.2.1 q.2.1 + c3 p.2.2 q.2.2)) C (δ1 + (δ2 + δ3)) := by
  have m5 : Measurable (Function.uncurry fun p q : Y × Z => c2 p.1 q.1 + c3 p.2 q.2) :=
    (m2.comp (by fun_prop : Measurable fun q : (Y × Z) × (Y × Z) => (q.1.1, q.2.1))).add (m3.comp (by fun_prop : Measurable fun q : (Y × Z) × (Y × Z) => (q.1.2, q.2.2)))
  exact t1.prod (t2.prod t3 m2 m3) m1 m5

theorem three_meas {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {c1 : X → X → ℝ≥0∞} {c2 : Y → Y → ℝ≥0∞} {c3 : Z → Z → ℝ≥0∞}
    (m1 : Measurable (Function.uncurry c1)) (m2 : Measurable (Function.uncurry c2)) (m3 : Measurable (Function.uncurry c3)) :
    Measurable (Function.uncurry fun p q : X × (Y × Z) => c1 p.1 q.1 + (c2 p.2.1 q.2.1 + c3 p.2.2 q.2.2)) :=
  (m1.comp (by fun_prop : Measurable fun q : (X × (Y × Z)) × (X × (Y × Z)) => (q.1.1, q.2.1))).add
    ((m2.comp (by fun_prop : Measurable fun q : (X × (Y × Z)) × (X × (Y × Z)) => (q.1.2.1, q.2.2.1))).add (m3.comp (by fun_prop : Measurable fun q : (X × (Y × Z)) × (X × (Y × Z)) => (q.1.2.2, q.2.2.2))))

/-- **Transport inequality for the reference law.** -/
theorem Smo.tc_ref [MeasurableEq S] (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 < p) {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) (η1 : η ≤ 1) :
    TC ((ar π h h1 h2 p E n a).prod (be E n)) (cb a) (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal (η * (n + 3))) := by
  have := T.nu_prob hp h0 ch
  have pa : IsProbabilityMeasure ((stdGaussian E).map fun x => a • x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have o1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr η1
  have c3 : (3:ℝ≥0∞) ≤ ENNReal.ofReal (3 * η⁻¹) := by
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have cη : ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal (3 * η⁻¹) := ENNReal.ofReal_le_ofReal (by linarith)
  have t1 : TC ((stdGaussian E).map fun x => a • x) (sqs a) (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η) := (tc_scale (E := E) ha hη).mono c3 le_rfl
  have t2 : TC (Measure.pi fun _ : Fin n => nu π h h1 h2 p) (fun x y => ∑ i, dc (x i) (y i)) (ENNReal.ofReal (3 * η⁻¹)) (n * ENNReal.ofReal η) := ((tc_dis (μ := nu π h h1 h2 p) hη η1).pi dc_meas n).mono cη le_rfl
  have t3 : TC (stdGaussian E) sqE (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η) := (tc_std (E := E) hη).mono c3 le_rfl
  have t4 : TC (be E n) sqM (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η) := (tc_mat (E := E) (n := n) hη).mono c3 le_rfl
  have t6 := t1.three t2 t3 (sqs_meas a) dcs_meas sqE_meas
  have pr : IsProbabilityMeasure (ar π h h1 h2 p E n a) := by unfold ar; infer_instance
  have t7 := TC.prod (μ := ar π h h1 h2 p E n a) t6 t4 (three_meas (sqs_meas a) dcs_meas sqE_meas) sqM_meas
  refine TC.mono t7 le_rfl (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hη.le, ← ENNReal.ofReal_add hη.le (by positivity), ← ENNReal.ofReal_add (by positivity) hη.le]
  congr 1; ring

/-- The projected combination of rows does not depend on the margins. -/
theorem gv_row {u : E} (hu : ‖u‖ = 1) (f : Fin n → ℝ) (z : Fin n → ℝ) (w : Fin n → E) : gv u f (fun i => rwz u (z i) (w i)) = gv u f w := by
  rw [gv_eq, gv_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rwz_inner hu, rwz, add_sub_cancel_left]

theorem gv_pp (b : Sb S E n) (hb : b.1 ≠ 0) (w : Fin n → E) : gv (dr b.1) (hh h h1 p b) w = (√(∑ i, kvb h h1 p b i ^ 2))⁻¹ • pp b.1 (kvv h h1 p (Sp (b, w)).1 b.1) := by
  rw [← pp_smul, ← gv_row (dr_norm hb) (hh h h1 p b) (fun i => (b.2.1 i).2) w]
  have e : ∑ i, hh h h1 p b i • rwz (dr b.1) (b.2.1 i).2 (w i) = (√(∑ i, kvb h h1 p b i ^ 2))⁻¹ • kvv h h1 p (Sp (b, w)).1 b.1 := by
    rw [kvv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mar_inner]; rfl
  rw [gv, e]; rfl

/-- Upper bound for the logarithm of the density with respect to the reference law. `A` is the threshold and `a0` the limit for the mean square of the scores. -/
def g2 (h1 h2 : S → ℝ → ℝ) (p : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L b R a σ θ a0 : ℝ) (q : Dt S E n × E) : ℝ :=
  Real.log ((dat ch E n t).ev ρ q.1) + yl b R (AA h1 h2 p ch ρ n t L q.1) (dm ch ρ n t q.1) q.2 - xl E a q.2 - n * av (lr h h1 h2 p) q.1 (√p • dr q.2)
    + ((Module.finrank ℝ E : ℝ) - 1) * Real.log σ + ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * (|av (fun m w => ks h h1 p m w ^ 2) q.1 q.2 - a0| / ((1 - θ) * a0))
    + (σ ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ‖pp q.2 (kvv h h1 p q.1 q.2)‖ ^ 2

theorem g2_bd (ch : Chan π h) {ρ : Measure E} {t : ℝ≥0} (hn : 0 < n) (hd : 1 ≤ Module.finrank ℝ E) {L b R a σ θ a0 : ℝ} (hσ : 0 < σ) (θ0 : 0 < θ) (θ1 : θ < 1) (ha0 : 0 < a0)
    (q : Sb S E n × (Fin n → E)) (hx : q.1.1 ≠ 0) (hf : 0 < D1 h1 h2 p ch ρ n t L b R (Sp q)) :
    Real.log (D1 h1 h2 p ch ρ n t L b R (Sp q)) - Lb h h1 h2 p a (θ * a0 * n) σ q ≤ g2 h1 h2 p ch ρ n t L b R a σ θ a0 (Sp q) := by
  classical
  obtain ⟨b', w⟩ := q
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have d1 : (1:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have A0 : 0 < θ * a0 * n := by positivity
  have e0 : 0 < (dat ch E n t).ev ρ (Sp (b', w)).1 := by
    rcases ((dat ch E n t).ev_nn ρ (Sp (b', w)).1).eq_or_lt with h0 | h0
    · rw [D1, ← h0, zero_mul] at hf; exact absurd hf (lt_irrefl _)
    · exact h0
  have ex : (Sp (b', w)).2 = b'.1 := rfl
  have e1 : n * av (lr h h1 h2 p) (Sp (b', w)).1 (√p • dr b'.1) = ∑ i, lr h h1 h2 p (b'.2.1 i).1 (√p * (b'.2.1 i).2) := by
    rw [av, mul_div_cancel₀ _ n0.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⟪((Sp (b', w)).1.1 i).2, dr b'.1⟫ = (b'.2.1 i).2 := rwz_inner (dr_norm hx) _ _
    rw [real_inner_smul_right, this]; rfl
  have e2 : n * av (fun m w => ks h h1 p m w ^ 2) (Sp (b', w)).1 b'.1 = ∑ i, kvb h h1 p b' i ^ 2 := by
    rw [av, mul_div_cancel₀ _ n0.ne']
    exact Finset.sum_congr rfl fun i _ => by rw [mar_inner]; rfl
  rw [D1, Real.log_mul e0.ne' (Real.exp_pos _).ne', Real.log_exp, g2, Lb, la, ex, e1]
  set av2 := av (fun m w => ks h h1 p m w ^ 2) (Sp (b', w)).1 b'.1 with hav
  have q1 : 0 < 1 - θ := by linarith
  have k1 : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * (|av2 - a0| / ((1 - θ) * a0)) := mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
  have k2 : 0 ≤ (σ ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ‖pp b'.1 (kvv h h1 p (Sp (b', w)).1 b'.1)‖ ^ 2 := by positivity
  by_cases hb : b' ∈ Gd h h1 p (θ * a0 * n)
  · have s0 : 0 < ∑ i, kvb h h1 p b' i ^ 2 := A0.trans_le hb.2
    have e3 : ‖gv (dr b'.1) (hh h h1 p b') w‖ ^ 2 ≤ (θ * a0 * n)⁻¹ * ‖pp b'.1 (kvv h h1 p (Sp (b', w)).1 b'.1)‖ ^ 2 := by
      rw [gv_pp b' hx, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt s0.le]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ s0 A0).mpr hb.2) (sq_nonneg _)
    have e4 : ((σ ^ 2)⁻¹ - 1) / 2 * ‖gv (dr b'.1) (hh h h1 p b') w‖ ^ 2 ≤ (σ ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ‖pp b'.1 (kvv h h1 p (Sp (b', w)).1 b'.1)‖ ^ 2 := by
      calc _ ≤ (σ ^ 2)⁻¹ / 2 * ‖gv (dr b'.1) (hh h h1 p b') w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ (σ ^ 2)⁻¹ / 2 * ((θ * a0 * n)⁻¹ * ‖pp b'.1 (kvv h h1 p (Sp (b', w)).1 b'.1)‖ ^ 2) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by field_simp
    simp only [if_pos hb, lt]
    linarith
  · have e5 : ∑ i, kvb h h1 p b' i ^ 2 < θ * a0 * n := not_le.mp fun h3 => hb ⟨hx, h3⟩
    rw [← e2] at e5
    have e6 : av2 < θ * a0 := by nlinarith
    have e7 : 1 ≤ |av2 - a0| / ((1 - θ) * a0) := by
      rw [le_div_iff₀ (by positivity), abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have e8 : ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * 1 ≤ ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * (|av2 - a0| / ((1 - θ) * a0)) :=
      mul_le_mul_of_nonneg_left e7 (mul_nonneg (by linarith) (abs_nonneg _))
    have e9 : ((Module.finrank ℝ E : ℝ) - 1) * -|Real.log σ| ≤ ((Module.finrank ℝ E : ℝ) - 1) * Real.log σ := mul_le_mul_of_nonneg_left (neg_abs_le _) (by linarith)
    simp only [if_neg hb]
    linarith

/-- **Coupling of the data with the reference law.** -/
theorem Smo.cpl_ref [MeasurableEq S] [Nontrivial E] (T : Smo h h1 h2 c C Λ) (ch : Chan π h) {ρ : Measure E} (hρ : Sph ρ) {t : ℝ≥0} (hn : 0 < n) (hp : p < 1) (h0 : 0 < p) {L b R a σ θ a0 : ℝ}
    (hb : 0 < b) (hR : 0 < R) (ha : 0 < a) (hσ : 0 < σ) (θ0 : 0 < θ) (θ1 : θ < 1) (ha0 : 0 < a0) {η : ℝ} (hη : 0 < η) (η1 : η ≤ 1) {V : ℝ} (V0 : 0 ≤ V)
    (hV : Mb (P1 h1 h2 p ch ρ n t L b R) (g2 h1 h2 p ch ρ n t L b R a σ θ a0) V) :
    ∃ Γ : Measure ((Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E))), IsProbabilityMeasure Γ ∧ Γ.map (fun q => Sp (Tb h h1 p (θ * a0 * n) σ q.1)) = P1 h1 h2 p ch ρ n t L b R ∧
      Γ.map Prod.snd = (ar π h h1 h2 p E n a).prod (be E n) ∧ ∫⁻ q, cb a q.1 q.2 ∂Γ ≤ ENNReal.ofReal (3 * η⁻¹ * V + η * (n + 3)) := by
  have := ch.prob
  have := T.nu_prob hp h0 ch
  have pa : IsProbabilityMeasure ((stdGaussian E).map fun x => a • x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure (ar π h h1 h2 p E n a) := by unfold ar; infer_instance
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have mD := T.D1_meas (n := n) (t := t) (b := b) (R := R) ch hρ hp L
  have p1 := T.P1_prob (n := n) (t := t) ch hρ hp L hb hR
  have mDS : Measurable fun q : Sb S E n × (Fin n → E) => D1 h1 h2 p ch ρ n t L b R (Sp q) := mD.comp Sp_meas
  have e1 : (((al π E n).prod (be E n)).withDensity fun q => ENNReal.ofReal (D1 h1 h2 p ch ρ n t L b R (Sp q))).map Sp = P1 h1 h2 p ch ρ n t L b R := by
    rw [T.P1_eq ch hρ hp L hb hR]
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have m1 : Measurable fun q : Sb S E n × (Fin n → E) => F (Sp q) := mF.comp Sp_meas
    have m2 : Measurable fun q => ENNReal.ofReal (D1 h1 h2 p ch ρ n t L b R q) * F q := mD.ennreal_ofReal.mul mF
    rw [lintegral_map mF Sp_meas, lintegral_withDensity_eq_lintegral_mul _ mDS.ennreal_ofReal m1, lintegral_withDensity_eq_lintegral_mul _ mD.ennreal_ofReal mF]
    exact (Sp_mp (π := π)).lintegral_comp m2
  have p2 : IsProbabilityMeasure (((al π E n).prod (be E n)).withDensity fun q => ENNReal.ofReal (D1 h1 h2 p ch ρ n t L b R (Sp q))) := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure (Dt S E n × E) => μ univ) e1
    simp only [measure_univ] at this
    rwa [Measure.map_apply Sp_meas MeasurableSet.univ, preimage_univ] at this
  have hx : ∀ᵐ q : Sb S E n × (Fin n → E) ∂((al π E n).prod (be E n)), q.1.1 ≠ 0 := by
    have q1 : (al π E n).map Prod.fst = stdGaussian E := Measure.fst_prod
    have q2 : ((al π E n).prod (be E n)).map Prod.fst = al π E n := Measure.fst_prod
    have h3 := ne_zero_ae (E := E)
    rw [← q1] at h3
    have h4 := ae_of_ae_map measurable_fst.aemeasurable h3
    rw [← q2] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  obtain ⟨Γ, a1, a2, a3, a4⟩ := cpl_gen (T.tc_ref ch hp h0 ha hη η1) (cb_meas a) (T.Tb_meas hp (θ * a0 * n) σ) (T.Lb_meas hp h0 a (θ * a0 * n) σ) (T.Tb_law ch hp h0 ha (by positivity) hσ)
    mDS (fun q => mul_nonneg ((dat ch E n t).ev_nn ρ _) (Real.exp_pos _).le) rfl (g := fun q => g2 h1 h2 p ch ρ n t L b R a σ θ a0 (Sp q))
    (hx.mono fun q hq hf => g2_bd ch hn Module.finrank_pos hσ θ0 θ1 ha0 q hq hf) (hV.map Sp_meas e1)
  refine ⟨Γ, a1, ?_, a3, a4.trans (le_of_eq ?_)⟩
  · have m1 : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => Tb h h1 p (θ * a0 * n) σ q.1 := (T.Tb_meas hp _ _).comp measurable_fst
    rw [← e1, ← a2]; exact (Measure.map_map Sp_meas m1).symm
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
end Full
