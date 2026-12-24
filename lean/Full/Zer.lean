import Full.Fin7
/-! **The case `p = 0`: the data are close to independent marks and Gaussian rows.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {l : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Rows and marks of two samples are close. -/
structure Nc (ε : ℝ) (ω ω' : Dt S E n) : Prop where
  rows : ∑ i, ‖(ω.1 i).2 - (ω'.1 i).2‖ ^ 2 ≤ ε * n
  marks : ∃ N : Finset (Fin n), (∀ i, i ∉ N → (ω.1 i).1 = (ω'.1 i).1) ∧ (N.card : ℝ) ≤ ε * n

/-- Cost of a row. -/
def rc (p q : S × E) : ℝ≥0∞ := dc p.1 q.1 + sqE p.2 q.2
/-- Cost of a sample. -/
def sc' (ω ω' : Dt S E n) : ℝ≥0∞ := ∑ i, rc (ω.1 i) (ω'.1 i) + sqE ω.2 ω'.2

theorem rc_meas [MeasurableEq S] : Measurable (Function.uncurry (rc (S := S) (E := E))) :=
  (dc_meas.comp (by fun_prop : Measurable fun q : (S × E) × (S × E) => (q.1.1, q.2.1))).add (sqE_meas.comp (by fun_prop : Measurable fun q : (S × E) × (S × E) => (q.1.2, q.2.2)))

theorem rcs_meas [MeasurableEq S] : Measurable (Function.uncurry fun x y : Fin n → S × E => ∑ i, rc (x i) (y i)) :=
  Finset.measurable_sum _ fun i _ => rc_meas.comp (by fun_prop : Measurable fun q : (Fin n → S × E) × (Fin n → S × E) => (q.1 i, q.2 i))

theorem sc'_meas [MeasurableEq S] : Measurable (Function.uncurry (sc' (S := S) (E := E) (n := n))) :=
  (rcs_meas.comp (by fun_prop : Measurable fun q : Dt S E n × Dt S E n => (q.1.1, q.2.1))).add (sqE_meas.comp (by fun_prop : Measurable fun q : Dt S E n × Dt S E n => (q.1.2, q.2.2)))

theorem tc_null [MeasurableEq S] [IsProbabilityMeasure π] {η : ℝ} (hη : 0 < η) (η1 : η ≤ 1) : TC (nullLaw π E n) sc' (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal (η * (2 * n + 1))) := by
  have o1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr η1
  have c3 : (3:ℝ≥0∞) ≤ ENNReal.ofReal (3 * η⁻¹) := by
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have cη : ENNReal.ofReal η⁻¹ ≤ ENNReal.ofReal (3 * η⁻¹) := ENNReal.ofReal_le_ofReal (by linarith)
  have t1 : TC π dc (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η) := (tc_dis (μ := π) hη η1).mono cη le_rfl
  have t2 : TC (stdGaussian E) sqE (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η) := (tc_std (E := E) hη).mono c3 le_rfl
  have t3 : TC (π.prod (stdGaussian E)) rc (ENNReal.ofReal (3 * η⁻¹)) (ENNReal.ofReal η + ENNReal.ofReal η) := t1.prod t2 dc_meas sqE_meas
  have t4 : TC (Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) (fun x y => ∑ i, rc (x i) (y i)) (ENNReal.ofReal (3 * η⁻¹)) (n * (ENNReal.ofReal η + ENNReal.ofReal η)) := t3.pi rc_meas n
  have t5 : TC (nullLaw π E n) sc' (ENNReal.ofReal (3 * η⁻¹)) (n * (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η) := t4.prod t2 rcs_meas sqE_meas
  refine t5.mono le_rfl (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) hη.le]
  congr 1; ring

theorem nc_of {ε : ℝ} (hε : 0 ≤ ε) {ω ω' : Dt S E n} (H : sc' ω ω' ≤ ENNReal.ofReal (ε * n)) : Nc ε ω ω' := by
  have e0 : 0 ≤ ε * n := by positivity
  have h1 : ∑ i, rc (ω.1 i) (ω'.1 i) ≤ ENNReal.ofReal (ε * n) := le_self_add.trans H
  simp only [rc, Finset.sum_add_distrib] at h1
  refine ⟨?_, card_dc _ _ e0 (le_self_add.trans h1)⟩
  have h2 := le_add_self.trans h1
  simp only [sqE] at h2
  rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ENNReal.ofReal_le_ofReal_iff e0] at h2
end

/-- **Coupling at `p = 0`.** -/
theorem zero_cpl [MeasurableEq S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l 0) (hz : Psi π h 0 = 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l,
    ∃ Γ : Measure (Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) 0) ∧ Γ.map Prod.snd = nullLaw π (Ed k.1) k.2 ∧
      Γ {q | ¬ Nc ε q.1 q.2} ≤ ENNReal.ofReal ε := by
  have := ch.prob
  obtain ⟨η, η0, η1, hη⟩ : ∃ x > 0, x ≤ 1 ∧ 6 * x ≤ ε ^ 2 := by
    refine ⟨min 1 (ε ^ 2 / 6), by positivity, min_le_left _ _, ?_⟩
    linarith [min_le_right 1 (ε ^ 2 / 6)]
  have j0 : Jm (Psi π h) l 0 ≤ 0 := by
    obtain ⟨q, hq, h1, h2⟩ := jm_ex ch.psi_cont ch.psi_mono hl le_rfl
    rw [h2]
    refine (hu.max hq).trans (le_of_eq ?_)
    rw [Jp, hz]; simp
  have e1 : 0 < ε ^ 2 * η / 6 := by positivity
  filter_upwards [(At_lim ch hl le_rfl).eventually (Iic_mem_nhds (lt_of_le_of_lt j0 e1)), (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop 1] with k a1 d1 n1
  have n0 : (0:ℝ) < k.2 := by linarith
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have : Nontrivial (Ed k.1) := inferInstance
  have hρ : Sph (sphU (Ed k.1)) := sphU_sph
  set t := sst (Ed k.1) 0 with ht
  set e := dat ch (Ed k.1) k.2 t with he
  have pn : IsProbabilityMeasure (nullLaw π (Ed k.1) k.2) := by unfold nullLaw; infer_instance
  have f1 : ∫⁻ x, ENNReal.ofReal (e.ev (sphU (Ed k.1)) x) ∂(nullLaw π (Ed k.1) k.2) = 1 := by
    have := (e.law_prob hρ).measure_univ
    rwa [Ex.law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have := hρ.prob
  obtain ⟨Γ, g1, g2, g3, g4⟩ := (tc_null (π := π) (E := Ed k.1) (n := k.2) η0 η1).coup sc'_meas (f := e.ev (sphU (Ed k.1))) (e.ev_meas _) (e.ev_nn _) f1
  refine ⟨Γ, g1, g2, g3, ?_⟩
  have h1 : Ent (nullLaw π (Ed k.1) k.2) (e.ev (sphU (Ed k.1))) = ENNReal.ofReal (At ch (sphU (Ed k.1)) k.2 t) := by
    rw [← dat_inf ch hρ]
    exact (ofReal_integral_eq_lintegral_ofReal (e.inf_int hρ) (Eventually.of_forall fun ω => klFun_nonneg (e.ev_nn _ ω))).symm
  have a2 : At ch (sphU (Ed k.1)) k.2 t ≤ ε ^ 2 * η / 6 * k.2 := (div_le_iff₀ n0).mp a1
  have h2 : ∫⁻ q, sc' q.1 q.2 ∂Γ ≤ ENNReal.ofReal (ε * k.2 * ε) := by
    refine g4.trans ?_
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by have := Ex.inf_nn (ex ch (Ed k.1) k.2 t) (sphU (Ed k.1)); unfold At; positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have b1 : 3 * η⁻¹ * At ch (sphU (Ed k.1)) k.2 t ≤ 3 * η⁻¹ * (ε ^ 2 * η / 6 * k.2) := mul_le_mul_of_nonneg_left a2 (by positivity)
    have b2 : 3 * η⁻¹ * (ε ^ 2 * η / 6 * k.2) = ε ^ 2 / 2 * k.2 := by field_simp; norm_num
    have b3 : η * (2 * k.2 + 1) ≤ η * (3 * k.2) := mul_le_mul_of_nonneg_left (by linarith) η0.le
    have b4 := mul_le_mul_of_nonneg_right hη n0.le
    linarith
  have h3 : {q : Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2 | ¬ Nc ε q.1 q.2} ⊆ {q | ¬ sc' q.1 q.2 ≤ ENNReal.ofReal (ε * k.2)} := fun q hq hc => hq (nc_of hε.le hc)
  exact (measure_mono h3).trans (mk_lint sc'_meas (by positivity : 0 < ε * k.2) h2)
end Full
