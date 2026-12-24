import Full.Fb1
/-! **The posterior mean of the scalar model** `B = c G + √q N` and identities for its score. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M ν : Measure ℝ} [IsProbabilityMeasure M] [IsProbabilityMeasure ν] {q c x : ℝ}

theorem msc_cont (hq : 0 < q) : Continuous (msc M q) := continuous_iff_continuousAt.mpr fun x => (msc_der hq x).continuousAt
theorem msd_cont (hq : 0 < q) : Continuous (msd M q) := by
  have c0 : Continuous (zm0 M q) := continuous_iff_continuousAt.mpr fun x => (zm0_der hq x).continuousAt
  have c1 : Continuous (zm1 M q) := continuous_iff_continuousAt.mpr fun x => (zm1_der hq x).continuousAt
  have c2 : Continuous (zm2 M q) := by
    have mg := gex_cont q
    refine continuous_of_dominated (F := fun x a => (((x - a) / q) ^ 2 - 1 / q) * gex q (x - a)) (bound := fun _ => 3 / q) (fun x => by fun_prop) (fun x => Eventually.of_forall fun a => gex_b2 hq _) (integrable_const _)
      (Eventually.of_forall fun a => by fun_prop)
  have z (x : ℝ) : zm0 M q x ≠ 0 := (zm0_pos hq x).ne'
  unfold msd
  exact continuous_const.add ((c2.div c0 z).sub ((c1.div c0 z).pow 2))

/-- Normalizing constant. -/
def kq (q : ℝ) : ℝ := (√(2 * Real.pi * q))⁻¹
theorem kq_pos (hq : 0 < q) : 0 < kq q := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

theorem g1_loc (hq : 0 < q) (a : ℝ) : g1.map (fun z => a + √q * z) = volume.withDensity fun x => ENNReal.ofReal (kq q * gex q (x - a)) := by
  have h1 : g1.map (fun z => √q * z) = gaussianReal 0 q.toNNReal := by
    rw [g1, gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hq.le, hq.le]
  have h2 : g1.map (fun z => a + √q * z) = gaussianReal a q.toNNReal := by
    have : (fun z => a + √q * z) = (fun y => a + y) ∘ fun z => √q * z := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_add, zero_add]
  rw [h2, gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hq).ne']
  congr 1
  funext x
  rw [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal _ hq.le]
  rfl

/-- The joint law of the location and the sum has a density. -/
theorem loc_law (hq : 0 < q) : (M.prod g1).map (fun p : ℝ × ℝ => (p.1, p.1 + √q * p.2)) = (M.prod volume).withDensity fun p => ENNReal.ofReal (kq q * gex q (p.2 - p.1)) := by
  have mg := gex_cont q
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have md : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (kq q * gex q (p.2 - p.1)) := by fun_prop
  rw [lintegral_map mF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ md mF, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun a => ?_
  have mF' : Measurable fun x => F (a, x) := by fun_prop
  have h := lintegral_map (μ := g1) mF' (show Measurable fun z => a + √q * z by fun_prop)
  rw [g1_loc hq a, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF'] at h
  exact h.symm

/-- **The posterior mean**: `E[A ψ(A + √q N)] = E[(B + q (φ(B) - B)) ψ(B)]` with the score `φ` of the mixture. -/
theorem post_mean (hq : 0 < q) {ψ : ℝ → ℝ} (mψ : Measurable ψ) (i1 : Integrable (fun p : ℝ × ℝ => p.1 * ψ (p.1 + √q * p.2)) (M.prod g1))
    (i2 : Integrable (fun p : ℝ × ℝ => ((1 - q) * (p.1 + √q * p.2) + q * msc M q (p.1 + √q * p.2)) * ψ (p.1 + √q * p.2)) (M.prod g1)) :
    ∫ p, p.1 * ψ (p.1 + √q * p.2) ∂(M.prod g1) = ∫ p, ((1 - q) * (p.1 + √q * p.2) + q * msc M q (p.1 + √q * p.2)) * ψ (p.1 + √q * p.2) ∂(M.prod g1) := by
  have mg := gex_cont q
  have cm := msc_cont (M := M) hq
  have mT : Measurable fun p : ℝ × ℝ => (p.1, p.1 + √q * p.2) := by fun_prop
  have md : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (kq q * gex q (p.2 - p.1)) := by fun_prop
  have key {F : ℝ × ℝ → ℝ} (mF : Measurable F) (iF : Integrable (fun p : ℝ × ℝ => F (p.1, p.1 + √q * p.2)) (M.prod g1)) :
      Integrable (fun p : ℝ × ℝ => kq q * gex q (p.2 - p.1) * F p) (M.prod volume) ∧ ∫ p, F (p.1, p.1 + √q * p.2) ∂(M.prod g1) = ∫ x, ∫ a, kq q * gex q (x - a) * F (a, x) ∂M := by
    have pd (p : ℝ × ℝ) : 0 ≤ kq q * gex q (p.2 - p.1) := (mul_pos (kq_pos hq) (gex_pos _ _)).le
    have j1 : Integrable F ((M.prod g1).map fun p : ℝ × ℝ => (p.1, p.1 + √q * p.2)) := (integrable_map_measure mF.aestronglyMeasurable mT.aemeasurable).mpr iF
    rw [loc_law hq, integrable_withDensity_iff_integrable_smul' md (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at j1
    have j2 : Integrable (fun p : ℝ × ℝ => kq q * gex q (p.2 - p.1) * F p) (M.prod volume) := j1.congr (Eventually.of_forall fun p => by simp only [ENNReal.toReal_ofReal (pd p), smul_eq_mul])
    refine ⟨j2, ?_⟩
    rw [← integral_map (μ := M.prod g1) mT.aemeasurable mF.aestronglyMeasurable, loc_law hq, integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Eq.trans ?_ (integral_prod_symm _ j2)
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [ENNReal.toReal_ofReal (pd p), smul_eq_mul])
  obtain ⟨k1, e1⟩ := key (F := fun p => p.1 * ψ p.2) (by fun_prop) i1
  obtain ⟨k2, e2⟩ := key (F := fun p => ((1 - q) * p.2 + q * msc M q p.2) * ψ p.2) (by fun_prop) i2
  rw [e1, e2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have z := zm0_pos (M := M) hq x
  have i0 := gex_i0 (M := M) hq x
  have i3 := gex_i1 (M := M) hq x
  have h1 (a : ℝ) : kq q * gex q (x - a) * (a * ψ x) = kq q * ψ x * (x * gex q (x - a) + q * (-((x - a) / q) * gex q (x - a))) := by field_simp; ring
  have h2 (a : ℝ) : kq q * gex q (x - a) * (((1 - q) * x + q * msc M q x) * ψ x) = kq q * ψ x * ((1 - q) * x + q * msc M q x) * gex q (x - a) := by ring
  simp only [h1, h2]
  rw [integral_const_mul, integral_const_mul, integral_add (i0.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
  have e0 : ∫ a, gex q (x - a) ∂M = zm0 M q x := rfl
  have e3 : ∫ a, -((x - a) / q) * gex q (x - a) ∂M = zm1 M q x := rfl
  rw [e0, e3, msc]; field_simp; ring
end Full
