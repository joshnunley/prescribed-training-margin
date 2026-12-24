import Full.Main1
import Full.Nu4
import Full.Scalar
/-! The scalar variables `ζ = E[G | M, B] / √p` and `F = p / (1 - p) (ζ - B)` of the paper, with the conditional mean of Mathlib. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p : ℝ}

/-- Law of the mark `M`, the scalar `G` and the independent standard Gaussian variable `N`. -/
def scl (π : Measure S) (h : S → ℝ → ℝ) : Measure ((S × ℝ) × ℝ) := (markLaw π h).prod g1

/-- The mark and the scalar observation `B = √p G + √(1 - p) N`. -/
def mbo (p : ℝ) (ω : (S × ℝ) × ℝ) : S × ℝ := (ω.1.1, √p * ω.1.2 + √(1 - p) * ω.2)

/-- `ζ = E[G | M, B] / √p`. -/
def zet (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) (ω : (S × ℝ) × ℝ) : ℝ :=
  ((scl π h)[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance]) ω / √p

/-- Law of `(M, ζ, F)` with `F = p / (1 - p) (ζ - B)`. -/
def trip (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measure (S × ℝ × ℝ) :=
  (scl π h).map fun ω => (ω.1.1, zet π h p ω, p / (1 - p) * (zet π h p ω - (√p * ω.1.2 + √(1 - p) * ω.2)))

theorem mbo_meas (p : ℝ) : Measurable (mbo p : (S × ℝ) × ℝ → S × ℝ) := by unfold mbo; fun_prop

theorem scl_int (ch : Chan π h) {F : (S × ℝ) × ℝ → ℝ} : ∫ ω, F ω ∂(scl π h) = ∫ ω, h ω.1.1 ω.1.2 * F ω ∂((π.prod g1).prod g1) := by
  have := ch.prob
  have mh : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  rw [scl, markLaw, prod_withDensity_left mh, integral_withDensity_eq_integral_toReal_smul (f := fun z : (S × ℝ) × ℝ => ENNReal.ofReal (h z.1.1 z.1.2)) (mh.comp measurable_fst) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (ch.nn _ _)]

theorem rot_two [IsProbabilityMeasure π] (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    MeasurePreserving (fun q : (S × ℝ) × ℝ => ((q.1.1, √p * q.1.2 + √(1 - p) * q.2), √(1 - p) * q.1.2 - √p * q.2)) ((π.prod g1).prod g1) ((π.prod g1).prod g1) := by
  have a := rot_pair (π := π) h0 h1
  have n1 : MeasurePreserving (fun x : ℝ => -x) g1 g1 := ⟨measurable_neg, by rw [g1, gaussianReal_map_neg, neg_zero]⟩
  have b := ((MeasurePreserving.id (π.prod g1)).prod n1).comp a
  refine ⟨by fun_prop, Eq.trans ?_ b.map_eq⟩
  congr 1; funext q
  simp only [Function.comp, Prod.map, id]
  congr 1; ring

theorem mbo_law (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (scl π h).map (mbo p) = lw π h p := by
  change noisyLaw π h p = _
  rw [noisy_eq ch h0 h1]; rfl

theorem scl_prob (ch : Chan π h) : IsProbabilityMeasure (scl π h) := by
  have := mark_prob ch
  unfold scl; infer_instance

theorem scl_G (ch : Chan π h) : Integrable (fun ω : (S × ℝ) × ℝ => ω.1.2) (scl π h) := by
  have := mark_prob ch
  have a : Integrable (fun q : S × ℝ => q.2) (markLaw π h) := (mark_intble ch).mpr (ch.m1_int.congr (Eventually.of_forall fun q => mul_comm _ _))
  exact a.comp_fst g1

theorem sm_Rc (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ q : S × ℝ ∂(π.prod g1), sm h p q.1 q.2 * Rc h p q.1 q.2 = sm (m1f h) p q.1 q.2 := by
  filter_upwards [ch.gp 0 h0 h1] with q g
  by_cases h2 : sm h p q.1 q.2 = 0
  · have := g.cs ch.nn
    rw [h2, zero_mul] at this
    rw [h2, zero_mul]
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm this (sq_nonneg _)) |>.symm
  · rw [Rc]; field_simp

/-- **The conditional mean.** -/
theorem cm_ae (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (fun ω : (S × ℝ) × ℝ => Rc h p (mbo p ω).1 (mbo p ω).2) =ᵐ[scl π h] (scl π h)[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance] := by
  have := ch.prob
  have ps := scl_prob ch
  have mb : Measurable (mbo p : (S × ℝ) × ℝ → S × ℝ) := mbo_meas p
  have mR := Rc_meas ch.meas p
  have lb := mbo_law ch h0 h1
  have nn (q : S × ℝ) : 0 ≤ sm h p q.1 q.2 := sm_nn ch.nn _ _ _
  have ms : Measurable fun q : S × ℝ => ENNReal.ofReal (sm h p q.1 q.2) := (sm_meas' ch.meas p).ennreal_ofReal
  have i1 := (sm_ib (m1f_meas ch.meas) ch.m1_int h0 h1).2.1
  -- integrals over the law of the mark and the observation
  have L (F : S × ℝ → ℝ) : ∫ q, F q ∂(lw π h p) = ∫ q : S × ℝ, sm h p q.1 q.2 * F q ∂(π.prod g1) := by
    rw [lw, integral_withDensity_eq_integral_toReal_smul ms (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (nn q)]
  have iR : Integrable (fun q : S × ℝ => Rc h p q.1 q.2) (lw π h p) := by
    rw [lw, integrable_withDensity_iff_integrable_smul' ms (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine i1.congr ((sm_Rc ch h0 h1).mono fun q hq => ?_)
    simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (nn q)]; exact hq.symm
  have iR' : Integrable (fun ω : (S × ℝ) × ℝ => Rc h p (mbo p ω).1 (mbo p ω).2) (scl π h) := by
    rw [← lb] at iR; exact iR.comp_measurable mb
  refine ae_eq_condExp_of_forall_setIntegral_eq mb.comap_le (scl_G ch) (fun s _ _ => iR'.integrableOn) ?_ ?_
  · rintro s ⟨A, mA, rfl⟩ _
    have e1 : ∫ ω in mbo p ⁻¹' A, Rc h p (mbo p ω).1 (mbo p ω).2 ∂(scl π h) = ∫ q, A.indicator (fun q : S × ℝ => Rc h p q.1 q.2) q ∂(lw π h p) := by
      rw [← lb, integral_map mb.aemeasurable (mR.indicator mA).aestronglyMeasurable, ← integral_indicator (mb mA)]; rfl
    have e2 : ∫ q, A.indicator (fun q : S × ℝ => Rc h p q.1 q.2) q ∂(lw π h p) = ∫ q : S × ℝ, A.indicator (fun q : S × ℝ => sm (m1f h) p q.1 q.2) q ∂(π.prod g1) := by
      rw [L]
      refine integral_congr_ae ((sm_Rc ch h0 h1).mono fun q hq => ?_)
      by_cases hA : q ∈ A
      · simp only [indicator_of_mem hA]; exact hq
      · simp only [indicator_of_notMem hA, mul_zero]
    have R := rot_two (π := π) h0 h1
    have s1 := Real.sq_sqrt h0
    have s2 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
    let H : (S × ℝ) × ℝ → ℝ := fun ω => (mbo p ⁻¹' A).indicator (fun ω : (S × ℝ) × ℝ => m1f h ω.1.1 ω.1.2) ω
    have mm : Measurable fun q : S × ℝ => m1f h q.1 q.2 := m1f_meas ch.meas
    have mH : Measurable H := (mm.comp measurable_fst).indicator (mb mA)
    have e3 : ∫ ω in mbo p ⁻¹' A, ω.1.2 ∂(scl π h) = ∫ ω, H ω ∂((π.prod g1).prod g1) := by
      rw [← integral_indicator (mb mA), scl_int ch]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hA : ω ∈ mbo p ⁻¹' A
      · simp only [H, indicator_of_mem hA, m1f]; ring
      · simp only [H, indicator_of_notMem hA, mul_zero]
    have e4 (ω : (S × ℝ) × ℝ) : H ((ω.1.1, √p * ω.1.2 + √(1 - p) * ω.2), √(1 - p) * ω.1.2 - √p * ω.2) = A.indicator (fun _ => m1f h ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2)) ω.1 := by
      have : mbo p ((ω.1.1, √p * ω.1.2 + √(1 - p) * ω.2), √(1 - p) * ω.1.2 - √p * ω.2) = ω.1 := by
        have : √p * (√p * ω.1.2 + √(1 - p) * ω.2) + √(1 - p) * (√(1 - p) * ω.1.2 - √p * ω.2) = (√p ^ 2 + √(1 - p) ^ 2) * ω.1.2 := by ring
        rw [mbo]; simp only; rw [this, s1, s2]; ext <;> simp
      by_cases hA : ω.1 ∈ A
      · rw [indicator_of_mem hA]; exact indicator_of_mem (by rw [mem_preimage, this]; exact hA) _
      · rw [indicator_of_notMem hA]; exact indicator_of_notMem (by rw [mem_preimage, this]; exact hA) _
    rw [e1, e2, e3, ← R.map_eq, integral_map R.measurable.aemeasurable mH.aestronglyMeasurable]
    simp only [e4]
    have iH : Integrable (fun ω : (S × ℝ) × ℝ => A.indicator (fun _ => m1f h ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2)) ω.1) ((π.prod g1).prod g1) := by
      have a : Integrable H ((π.prod g1).prod g1) := (ch.m1_int.comp_fst g1).indicator (mb mA)
      exact (R.integrable_comp_of_integrable a).congr (Eventually.of_forall e4)
    rw [integral_prod _ iH]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    by_cases hA : q ∈ A
    · simp only [indicator_of_mem hA]; rfl
    · simp only [indicator_of_notMem hA, integral_zero]
  · have : Measurable[MeasurableSpace.comap (mbo p) inferInstance] fun ω : (S × ℝ) × ℝ => Rc h p (mbo p ω).1 (mbo p ω).2 := mR.comp (comap_measurable (mbo p))
    exact this.aestronglyMeasurable

/-- The law of `(M, ζ, F)` used in the proofs. -/
theorem trip_eq (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : trip π h p = nv π h p := by
  rw [nv, ← mbo_law ch h0 h1, Measure.map_map (Vt_meas ch.meas p) (mbo_meas p), trip]
  refine Measure.map_congr ((cm_ae ch h0 h1).mono fun ω hω => ?_)
  simp only [zet, ← hω, Function.comp, Vt, mbo]
end Full
