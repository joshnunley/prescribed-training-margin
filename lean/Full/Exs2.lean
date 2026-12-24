import Full.Exs1
import Full.Flip
/-! **The examples of Section 3**: the labelled law of a link, the Gaussian location model, and uniqueness of the maximizer for all but countably many ratios. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {f ℓ : ℝ → ℝ} {d : ℕ}

theorem Cls.row_dens (C : Cls f) {v : Ed d} (hv : ‖v‖ = 1) : (rowLaw dU (U1 f) v).map Prod.snd = (stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (f ⟪u, v⟫) := by
  have ch := C.marg.chan
  rw [row_eq ch hv]
  change ((dU.prod (stdGaussian (Ed d))).withDensity fun q => ENNReal.ofReal (f ⟪q.2, v⟫)).map Prod.snd = _
  have m : Measurable fun u : Ed d => ENNReal.ofReal (f ⟪u, v⟫) := (C.meas.comp (by fun_prop)).ennreal_ofReal
  rw [dens_map _ measurable_snd m, Measure.map_snd_prod, measure_univ, one_smul]

/-- **Labelled law with density**: given `U` with density `f(⟪u, v⟫)` for the label `true` and the reflected law for `false`, each with probability one half. -/
theorem Cls.obv_two (C : Cls f) (v : Ed d) : obv f v = (2⁻¹ : ℝ≥0∞) • ((rowLaw dU (U1 f) v).map Prod.snd).map (fun x => (x, true)) + (2⁻¹ : ℝ≥0∞) • ((rowLaw dU (U1 f) v).map Prod.snd).map fun x => (-x, false) := by
  have := row_prob C.marg.chan v
  have ms := sgy_meas
  have m : Measurable fun q : (Unit × Ed d) × Bool => (sgy q.2 • q.1.2, q.2) := by fun_prop
  rw [C.obv_eq, coin, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul, Measure.prod_dirac, Measure.prod_dirac,
    Measure.map_map m (by fun_prop), Measure.map_map m (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  have e1 : (fun q : (Unit × Ed d) × Bool => (sgy q.2 • q.1.2, q.2)) ∘ (fun x => (x, true)) = (fun x => (x, true)) ∘ Prod.snd := by funext x; simp [sgy]
  have e2 : (fun q : (Unit × Ed d) × Bool => (sgy q.2 • q.1.2, q.2)) ∘ (fun x => (x, false)) = (fun x => (-x, false)) ∘ Prod.snd := by funext x; simp [sgy]
  rw [e1, e2]

/-- **Links**: the labelled model with density `2ℓ` is the model with standard Gaussian features and `P(Y = 1 | U) = ℓ(⟪U, v⟫)`. -/
theorem Link.law (L : Link ℓ) {v : Ed d} (hv : ‖v‖ = 1) : obv (fun x => 2 * ℓ x) v = lnk ℓ v := by
  have ml := L.mono.measurable
  have mt : Measurable fun x : Ed d => (x, true) := by fun_prop
  have mf : Measurable fun x : Ed d => (x, false) := by fun_prop
  have m1 : Measurable fun u : Ed d => ENNReal.ofReal (ℓ ⟪u, v⟫) := (ml.comp (by fun_prop)).ennreal_ofReal
  have h2 : (2⁻¹ : ℝ≥0∞) • ((rowLaw dU (U1 fun x => 2 * ℓ x) v).map Prod.snd) = (stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (ℓ ⟪u, v⟫) := by
    have m2 : Measurable fun u : Ed d => ENNReal.ofReal (2 * ℓ ⟪u, v⟫) := ((ml.comp (by fun_prop : Measurable fun u : Ed d => ⟪u, v⟫)).const_mul 2).ennreal_ofReal
    rw [L.cls.row_dens hv, ← withDensity_smul _ m2]
    congr 1; funext u
    change (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (2 * ℓ ⟪u, v⟫) = _
    rw [ENNReal.ofReal_mul zero_le_two, ← mul_assoc, ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h3 : ((stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (ℓ ⟪u, v⟫)).map (fun x => -x) = (stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (1 - ℓ ⟪u, v⟫) := by
    have m2 : Measurable fun u : Ed d => ENNReal.ofReal (ℓ (-⟪u, v⟫)) := (ml.comp (by fun_prop)).ennreal_ofReal
    have := dens_map (stdGaussian (Ed d)) measurable_neg m2
    rw [std_neg] at this
    simp only [inner_neg_left, neg_neg] at this
    refine this.trans (withDensity_congr_ae ?_)
    have n0 := g1_ne
    rw [g1, ← inner_law hv] at n0
    filter_upwards [ae_of_ae_map (by fun_prop) n0] with u hu
    rw [L.sym _ hu]
  have a (T : Ed d → Ed d × Bool) : (2⁻¹ : ℝ≥0∞) • ((rowLaw dU (U1 fun x => 2 * ℓ x) v).map Prod.snd).map T = ((stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (ℓ ⟪u, v⟫)).map T := by
    rw [← h2, Measure.map_smul]
  rw [L.cls.obv_two, a, a, lnk, ← h3, Measure.map_map mf measurable_neg]
  rfl

/-- **All but countably many ratios** `r = u²` have a unique maximizer `p`. -/
theorem unique_ratio (ch : Chan π h) : {r : ℝ | 0 < r ∧ ¬ ∃ p, Uni (Psi π h) r p}.Countable := by
  refine (TrainingMargin.Information.exceptional (Psi π h)).mono fun r ⟨hr, hn⟩ => ?_
  have e (q : ℝ) : Jp (Psi π h) r 0 q = Psi π h q + r * TrainingMargin.Information.slope q := by unfold Jp TrainingMargin.Information.slope; ring
  obtain ⟨p, hp, hm⟩ := jp_max ch.psi_cont ch.psi_mono hr le_rfl
  have op : TrainingMargin.Information.optimal (Psi π h) r p := ⟨hp, fun x hx => by rw [← e, ← e]; exact hm hx⟩
  have : ∃ q ∈ Ico (0:ℝ) 1, q ≠ p ∧ Jp (Psi π h) r 0 p ≤ Jp (Psi π h) r 0 q := by
    by_contra hc
    push Not at hc
    exact hn ⟨p, hp, hc⟩
  obtain ⟨q, hq, ne, le⟩ := this
  have oq : TrainingMargin.Information.optimal (Psi π h) r q := ⟨hq, fun x hx => by rw [← e, ← e]; exact (hm hx).trans le⟩
  rcases lt_or_gt_of_ne ne with a | a
  · exact ⟨q, p, oq, op, a⟩
  · exact ⟨p, q, op, oq, a⟩
end Full

#print axioms Full.Link.law
#print axioms Full.unique_ratio
