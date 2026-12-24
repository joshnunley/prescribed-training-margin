import Full.Rep
import Full.Zer
/-! **Gaussian replacement and prediction** for `p = 0`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {l ε : ℝ} {d n : ℕ}

theorem fr_zero {σ : Measure (Ed d)} (hσ : Sph σ) : fr 0 σ 0 ≤ mex 0 σ := by
  have := hσ.prob
  have a : fr 0 σ 0 = oG (fun r => r ^ 2) σ := by rw [fr_eq hσ]; simp
  rw [a]
  have iE : Integrable (fun q : Ed d × Ed d => exc 0 q) (σ.prod σ) := Integrable.of_bound (exc_cont 0).aestronglyMeasurable 1 (hσ.ball.two_bd.mono fun q hq => by
    rw [Real.norm_of_nonneg (exc_nn _ _)]; exact exc_le le_rfl hq.1 hq.2)
  refine integral_mono_ae (oG_int (G := fun r => r ^ 2) (by fun_prop) (B := 1) (fun r hr => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr)) hσ) iE ((two_mem hσ).mono fun q hq => ?_)
  have h1 := abs_le.mpr hq
  have h0 := abs_nonneg ⟪q.1, q.2⟫
  change ⟪q.1, q.2⟫ ^ 2 ≤ max (|⟪q.1, q.2⟫| - 0) 0
  rw [sub_zero, max_eq_left h0, ← sq_abs, sq]
  exact mul_le_of_le_one_left h0 h1

theorem sq_bd0 {σ : Measure (Ed d)} (hs : Sph σ) {w : Ed d} (hw : ‖w‖ = 1) {ε1 : ℝ} (h : fr 0 σ 0 ≤ ε1) : ∫⁻ v, ENNReal.ofReal (⟪v, w⟫ ^ 2) ∂σ ≤ ENNReal.ofReal √ε1 := by
  have := hs.prob
  have a := (abs_le.mp (fr_quad hs 0 0 w)).2
  rw [hw, zero_mul, sub_zero, one_pow, mul_one] at a
  have i : Integrable (fun v : Ed d => ⟪v, w⟫ ^ 2) σ := Integrable.of_bound (by fun_prop) 1 (hs.nm.mono fun v hv => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (inner_le_one hv.le hw.le))
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (a.trans (Real.sqrt_le_sqrt h))

theorem jd_tail (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) {Ξ : Type} [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (A : Set (Dt S (Ed d) n)) :
    ((jd ch ρ n 0).prod κ) {q | q.1.2 ∈ A} ≤ dl ch ρ n 0 A := by
  have := jd_prob ch hρ n 0
  have a : ((jd ch ρ n 0).prod κ).map Prod.fst = jd ch ρ n 0 := by rw [Measure.map_fst_prod]; simp
  have b := Measure.le_map_apply (μ := (jd ch ρ n 0).prod κ) measurable_fst.aemeasurable {q : Ed d × Dt S (Ed d) n | q.2 ∈ A}
  have c := Measure.le_map_apply (μ := jd ch ρ n 0) measurable_snd.aemeasurable A
  rw [a] at b
  rw [jd_snd ch hρ n 0] at c
  exact b.trans c

theorem fr0_meas (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) : Measurable fun ω : Dt S (Ed d) n => fr 0 (dp ch ρ n 0 ω) 0 := by
  unfold fr
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  have a : Measurable fun ω : Dt S (Ed d) n => mo (dp ch ρ n 0 ω) i j := pe_meas ch hρ (f := fun v => v i * v j) (by fun_prop)
  exact (a.sub_const _).pow_const 2

/-- **Prediction for `p = 0`.** -/
theorem pred0 (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) {ε1 : ℝ} (e0 : 0 < ε1) (hε : 0 < ε) (h2 : ε1 + √ε1 / ε ^ 2 ≤ ε) (g : dl ch ρ n 0 {ω | ε1 < fr 0 (dp ch ρ n 0 ω) 0} ≤ ENNReal.ofReal ε1)
    {Ξ : Type} [MeasurableSpace Ξ] {κ : Measure Ξ} [IsProbabilityMeasure κ] {w : Dt S (Ed d) n × Ξ → Ed d} (mw : Measurable w) (hw : ∀ x, ‖w x‖ = 1) :
    ((jd ch ρ n 0).prod κ) {q | ε < |⟪w (q.1.2, q.2), q.1.1⟫|} ≤ ENNReal.ofReal ε := by
  classical
  have := hρ.prob
  have := jd_prob ch hρ n 0
  have := dl_prob ch n 0 hρ
  have mo' := fr0_meas (n := n) ch hρ
  set B : Set (Dt S (Ed d) n) := {ω | fr 0 (dp ch ρ n 0 ω) 0 ≤ ε1} with hB
  have mB : MeasurableSet B := measurableSet_le mo' measurable_const
  set r : Dt S (Ed d) n × Ξ → Ed d := fun x => if x.1 ∈ B then w x else 0 with hr
  have mr : Measurable r := Measurable.ite (measurable_fst mB) mw measurable_const
  have M := off_mb (κ := κ) ch hρ (n := n) mr (Real.sqrt_nonneg ε1) fun ω ξ => by
    by_cases hω : ω ∈ B
    · have er : r (ω, ξ) = w (ω, ξ) := if_pos hω
      rw [er]; exact sq_bd0 (dp_sph ch n 0 hρ ω) (hw _) hω
    · have er : r (ω, ξ) = 0 := if_neg hω
      simp [er]
  have E1 := M.mk (fun _ => sq_nonneg _) (show 0 < ε ^ 2 by positivity)
  have E2 : ((jd ch ρ n 0).prod κ) {q | ε1 < fr 0 (dp ch ρ n 0 q.1.2) 0} ≤ ENNReal.ofReal ε1 :=
    (jd_tail ch hρ κ {ω | ε1 < fr 0 (dp ch ρ n 0 ω) 0}).trans g
  have U : {q : (Ed d × Dt S (Ed d) n) × Ξ | ε < |⟪w (q.1.2, q.2), q.1.1⟫|} ⊆ {q | ε1 < fr 0 (dp ch ρ n 0 q.1.2) 0} ∪ {q | ε ^ 2 < ⟪q.1.1, r (q.1.2, q.2)⟫ ^ 2} := by
    intro q hq
    by_cases c1 : ε1 < fr 0 (dp ch ρ n 0 q.1.2) 0
    · exact Or.inl c1
    · right
      have er : r (q.1.2, q.2) = w (q.1.2, q.2) := if_pos (not_lt.mp c1)
      change ε ^ 2 < ⟪q.1.1, r (q.1.2, q.2)⟫ ^ 2
      rw [er, real_inner_comm, ← sq_abs ⟪_, _⟫]
      exact pow_lt_pow_left₀ hq hε.le two_ne_zero
  have V := (measure_mono U).trans ((measure_union_le _ _).trans (add_le_add E2 E1))
  rw [← ENNReal.ofReal_add e0.le (by positivity)] at V
  exact V.trans (ENNReal.ofReal_le_ofReal h2)

/-- **Gaussian replacement and prediction, `p = 0`.** -/
theorem rep_zero [MeasurableEq S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l 0) (hz : Psi π h 0 = 0) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (∃ Γ : Measure (Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl ch (sphU (Ed k.1)) k.2 0 ∧ Γ.map Prod.snd = nullLaw π (Ed k.1) k.2 ∧
      Γ {q | ¬ Nc ε q.1 q.2} ≤ ENNReal.ofReal ε) ∧
    dl ch (sphU (Ed k.1)) k.2 0 {ω | ε < fr 0 (dp ch (sphU (Ed k.1)) k.2 0 ω) 0} ≤ ENNReal.ofReal ε ∧
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (w : Dt S (Ed k.1) k.2 × Ξ → Ed k.1), Measurable w → (∀ x, ‖w x‖ = 1) →
      ((jd ch (sphU (Ed k.1)) k.2 0).prod κ) {q | ε < |⟪w (q.1.2, q.2), q.1.1⟫|} ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, δ0, δ2, δ3⟩ : ∃ δ > 0, δ ≤ ε ∧ δ + √δ / ε ^ 2 ≤ ε := by
    set a := min (ε / 2) ((ε ^ 3 / 2) ^ 2) with ha
    have a0 : 0 < a := by positivity
    have a2 : a ≤ ε / 2 := min_le_left _ _
    have a3 : a ≤ (ε ^ 3 / 2) ^ 2 := min_le_right _ _
    refine ⟨a, a0, by linarith, ?_⟩
    have a4 : √a ≤ ε ^ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, a3⟩
    have a5 : √a / ε ^ 2 ≤ ε / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [show ε / 2 * ε ^ 2 = ε ^ 3 / 2 by ring]
    linarith
  filter_upwards [zero_cpl ch hl hu hz hε, mex_lim ch hl hu (show 0 < δ * δ by positivity), (Rg.dim hl).eventually_ge_atTop 1] with k h1 h2 d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have := dl_prob ch k.2 0 hρ
  rw [sst_zero] at h1
  have om := mex_obs (E := Ed k.1) le_rfl
  have M : Mb (dl ch (sphU (Ed k.1)) k.2 0) (fun ω => mex 0 (dp ch (sphU (Ed k.1)) k.2 0 ω)) (δ * δ) := by
    obtain ⟨B, hB⟩ := om.bd
    refine ⟨Integrable.of_bound ((dat ch (Ed k.1) k.2 0).av_meas hρ om).aestronglyMeasurable B (Eventually.of_forall fun ω => hB _ (dp_sph ch k.2 0 hρ ω)), ?_⟩
    rw [← ex_dat ch hρ k.2 0 om]; exact h2
  have E : dl ch (sphU (Ed k.1)) k.2 0 {ω | δ < fr 0 (dp ch (sphU (Ed k.1)) k.2 0 ω) 0} ≤ ENNReal.ofReal δ := by
    refine (measure_mono fun ω (hω : δ < fr 0 (dp ch (sphU (Ed k.1)) k.2 0 ω) 0) => show δ < mex 0 (dp ch (sphU (Ed k.1)) k.2 0 ω) from hω.trans_le (fr_zero (dp_sph ch k.2 0 hρ ω))).trans ?_
    have := M.mk (fun ω => integral_nonneg fun q => exc_nn _ _) δ0
    rwa [mul_div_assoc, div_self δ0.ne', mul_one] at this
  exact ⟨h1, (measure_mono fun ω (hω : ε < _) => lt_of_le_of_lt δ2 hω).trans (E.trans (ENNReal.ofReal_le_ofReal δ2)), fun Ξ _ κ _ w mw hw => pred0 ch hρ δ0 hε δ3 E mw hw⟩
end Full
