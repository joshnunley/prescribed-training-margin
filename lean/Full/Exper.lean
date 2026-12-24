import Full.Overlap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
/-! Statistical experiments with a direction as parameter: posterior law and chain rule. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem kl_mul' {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    klFun (z * r) = z * klFun r + r * klFun z + (z - 1) * (r - 1) := by
  rw [kl_mul hz hr, klFun, klFun]; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability law on the unit sphere. -/
structure Sph (ρ : Measure E) : Prop where
  prob : IsProbabilityMeasure ρ
  nm : ∀ᵐ v ∂ρ, ‖v‖ = 1

theorem Sph.ball {ρ : Measure E} (h : Sph ρ) : Ball ρ := ⟨h.prob, h.nm.mono fun _ h => h.le⟩

/-- An experiment: null law `P`, likelihood ratio `L`, and a bound `J` for the relative entropies. -/
structure Ex (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] where
  Ω : Type
  ms : MeasurableSpace Ω
  P : Measure Ω
  L : Ω → E → ℝ
  J : ℝ
  prob : IsProbabilityMeasure P
  meas : Measurable (Function.uncurry L)
  nn : ∀ ω v, 0 ≤ L ω v
  one : ∀ v, ‖v‖ = 1 → ∫ ω, L ω v ∂P = 1
  ent : ∀ v, ‖v‖ = 1 → Integrable (fun ω => klFun (L ω v)) P
  le : ∀ v, ‖v‖ = 1 → ∫ ω, klFun (L ω v) ∂P ≤ J

attribute [instance] Ex.ms Ex.prob

namespace Ex
variable (e e' : Ex E) {ρ : Measure E}

/-- Averaged likelihood. -/
def ev (ρ : Measure E) (ω : e.Ω) : ℝ := ∫ v, e.L ω v ∂ρ
/-- Posterior law. -/
def po (ρ : Measure E) (ω : e.Ω) : Measure E :=
  if 0 < e.ev ρ ω then ρ.withDensity fun v => ENNReal.ofReal ((e.ev ρ ω)⁻¹ * e.L ω v) else ρ
/-- Relative entropy of the data from the null law. -/
def inf (ρ : Measure E) : ℝ := ∫ ω, klFun (e.ev ρ ω) ∂e.P
/-- Average of a function of the posterior law. -/
def av (G : Measure E → ℝ) (ρ : Measure E) : ℝ := ∫ ω, e.ev ρ ω * G (e.po ρ ω) ∂e.P

theorem meas_left (v : E) : Measurable fun ω => e.L ω v := e.meas.comp (measurable_id.prodMk measurable_const)
theorem meas_right (ω : e.Ω) : Measurable (e.L ω) := e.meas.comp (measurable_const.prodMk measurable_id)

theorem int (v : E) (hv : ‖v‖ = 1) : Integrable (fun ω => e.L ω v) e.P := by
  by_contra h
  have := e.one v hv
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem joint (hρ : Sph ρ) : Integrable (Function.uncurry e.L) (e.P.prod ρ) := by
  have := hρ.prob
  rw [integrable_prod_iff' e.meas.aestronglyMeasurable]
  refine ⟨hρ.nm.mono fun v hv => e.int v hv, (integrable_const (1:ℝ)).congr (hρ.nm.mono fun v hv => ?_)⟩
  simp only [Function.uncurry]
  rw [← e.one v hv]
  exact integral_congr_ae (Eventually.of_forall fun ω => (Real.norm_of_nonneg (e.nn ω v)).symm)

theorem good (hρ : Sph ρ) : ∀ᵐ ω ∂e.P, Integrable (e.L ω) ρ := by
  have := hρ.prob; exact (e.joint hρ).prod_right_ae

theorem ev_nn (ρ : Measure E) (ω : e.Ω) : 0 ≤ e.ev ρ ω := integral_nonneg (e.nn ω)

theorem ev_meas (ρ : Measure E) [SFinite ρ] : Measurable (e.ev ρ) :=
  (e.meas.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

theorem ev_int (hρ : Sph ρ) : Integrable (e.ev ρ) e.P := by
  have := hρ.prob; exact (e.joint hρ).integral_prod_left

theorem ev_one (hρ : Sph ρ) : ∫ ω, e.ev ρ ω ∂e.P = 1 := by
  have := hρ.prob
  have h := integral_integral_swap (f := e.L) (μ := e.P) (ν := ρ) (e.joint hρ)
  unfold ev
  rw [h, integral_congr_ae (hρ.nm.mono fun v hv => e.one v hv)]; simp

theorem L_int {ω : e.Ω} (h : 0 < e.ev ρ ω) : Integrable (e.L ω) ρ := by
  by_contra h'
  rw [ev, integral_undef h'] at h; exact lt_irrefl _ h

theorem po_pos {ω : e.Ω} (h : 0 < e.ev ρ ω) : e.po ρ ω = ρ.withDensity fun v => ENNReal.ofReal ((e.ev ρ ω)⁻¹ * e.L ω v) := if_pos h

theorem po_neg {ω : e.Ω} (h : ¬ 0 < e.ev ρ ω) : e.po ρ ω = ρ := if_neg h

theorem po_prob [IsProbabilityMeasure ρ] (ω : e.Ω) : IsProbabilityMeasure (e.po ρ ω) := by
  by_cases h : 0 < e.ev ρ ω
  · rw [e.po_pos h]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      ((e.L_int h).const_mul _) (Eventually.of_forall fun v => mul_nonneg (inv_nonneg.mpr h.le) (e.nn ω v)), integral_const_mul]
    change ENNReal.ofReal ((e.ev ρ ω)⁻¹ * e.ev ρ ω) = 1
    rw [inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]
  · rwa [e.po_neg h]

theorem po_sph (hρ : Sph ρ) (ω : e.Ω) : Sph (e.po ρ ω) := by
  have := hρ.prob
  refine ⟨e.po_prob ω, ?_⟩
  by_cases h : 0 < e.ev ρ ω
  · rw [e.po_pos h]; exact (withDensity_absolutelyContinuous _ _).ae_le hρ.nm
  · rw [e.po_neg h]; exact hρ.nm

theorem po_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : e.Ω} (h : Integrable (e.L ω) ρ) (f : E → F) :
    e.ev ρ ω • ∫ v, f v ∂(e.po ρ ω) = ∫ v, e.L ω v • f v ∂ρ := by
  rcases (e.ev_nn ρ ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_smul]
    have := (integral_eq_zero_iff_of_nonneg (e.nn ω) h).mp h0.symm
    rw [integral_eq_zero_of_ae]
    exact this.mono fun v hv => by simp only [hv, Pi.zero_apply, zero_smul]
  · rw [po, if_pos h0, integral_withDensity_eq_integral_toReal_smul ((e.meas_right ω).const_mul _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr h0.le) (e.nn ω v)), smul_smul, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

theorem po_meas (ρ : Measure E) [SFinite ρ] : Measurable (e.po ρ) := by
  unfold po
  refine Measurable.ite (measurableSet_lt measurable_const (e.ev_meas ρ)) ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [withDensity_apply _ hs]
  have h : Measurable fun p : e.Ω × E => ENNReal.ofReal ((e.ev ρ p.1)⁻¹ * e.L p.1 p.2) :=
    (((e.ev_meas ρ).comp measurable_fst).inv.mul e.meas).ennreal_ofReal
  exact h.lintegral_prod_right'

/-- The posterior law as a kernel. -/
def pk (ρ : Measure E) [SFinite ρ] : Kernel e.Ω E := ⟨e.po ρ, e.po_meas ρ⟩

theorem pk_markov (hρ : Sph ρ) [SFinite ρ] : IsMarkovKernel (e.pk ρ) := ⟨fun ω => (e.po_sph hρ ω).prob⟩

end Ex

/-- A bounded function of a law on the sphere, measurable along kernels. -/
structure Obs (G : Measure E → ℝ) : Prop where
  nice : ∀ (Ω : Type) [MeasurableSpace Ω] (κ : Kernel Ω E) [IsMarkovKernel κ], Measurable fun ω => G (κ ω)
  bd : ∃ B, ∀ σ, Sph σ → |G σ| ≤ B

namespace Obs
variable {G G' : Measure E → ℝ}
theorem const (c : ℝ) : Obs (E := E) fun _ => c := ⟨fun _ _ _ _ => measurable_const, |c|, fun _ _ => le_rfl⟩
theorem add (h : Obs G) (h' : Obs G') : Obs fun σ => G σ + G' σ := by
  obtain ⟨B, hB⟩ := h.bd
  obtain ⟨B', hB'⟩ := h'.bd
  exact ⟨fun Ω _ κ _ => (h.nice Ω κ).add (h'.nice Ω κ), B + B', fun σ hσ => (abs_add_le _ _).trans (add_le_add (hB σ hσ) (hB' σ hσ))⟩
theorem mul (h : Obs G) (h' : Obs G') : Obs fun σ => G σ * G' σ := by
  obtain ⟨B, hB⟩ := h.bd
  obtain ⟨B', hB'⟩ := h'.bd
  refine ⟨fun Ω _ κ _ => (h.nice Ω κ).mul (h'.nice Ω κ), B * B', fun σ hσ => ?_⟩
  rw [abs_mul]; exact mul_le_mul (hB σ hσ) (hB' σ hσ) (abs_nonneg _) ((abs_nonneg _).trans (hB σ hσ))
theorem smul (h : Obs G) (c : ℝ) : Obs fun σ => c * G σ := (const c).mul h
theorem sub (h : Obs G) (h' : Obs G') : Obs fun σ => G σ - G' σ := by
  have := h.add (h'.smul (-1)); simpa [sub_eq_add_neg] using this
theorem abs (h : Obs G) : Obs fun σ => |G σ| := by
  obtain ⟨B, hB⟩ := h.bd
  exact ⟨fun Ω _ κ _ => (h.nice Ω κ).abs, B, fun σ hσ => by rw [abs_abs]; exact hB σ hσ⟩
end Obs

namespace Ex
variable (e e' : Ex E) {ρ : Measure E} {G G' : Measure E → ℝ}

theorem av_meas (hρ : Sph ρ) (hG : Obs G) : Measurable fun ω => G (e.po ρ ω) := by
  have := hρ.prob
  have := e.pk_markov hρ
  exact hG.nice e.Ω (e.pk ρ)

theorem av_int (hρ : Sph ρ) (hG : Obs G) : Integrable (fun ω => e.ev ρ ω * G (e.po ρ ω)) e.P := by
  have := hρ.prob
  obtain ⟨B, hB⟩ := hG.bd
  refine ((e.ev_int hρ).mul_const B).mono' ((e.ev_meas ρ).mul (e.av_meas hρ hG)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_of_nonneg (e.ev_nn ρ ω)]
  exact mul_le_mul_of_nonneg_left (hB _ (e.po_sph hρ ω)) (e.ev_nn ρ ω)

theorem av_mono (hρ : Sph ρ) (hG : Obs G) (hG' : Obs G') (h : ∀ σ, Sph σ → G σ ≤ G' σ) : e.av G ρ ≤ e.av G' ρ :=
  integral_mono (e.av_int hρ hG) (e.av_int hρ hG') fun ω => mul_le_mul_of_nonneg_left (h _ (e.po_sph hρ ω)) (e.ev_nn ρ ω)

theorem av_const (hρ : Sph ρ) (c : ℝ) : e.av (fun _ => c) ρ = c := by
  unfold av; rw [integral_mul_const, e.ev_one hρ, one_mul]

theorem av_add (hρ : Sph ρ) (hG : Obs G) (hG' : Obs G') : e.av (fun σ => G σ + G' σ) ρ = e.av G ρ + e.av G' ρ := by
  unfold av; simp_rw [mul_add]; exact integral_add (e.av_int hρ hG) (e.av_int hρ hG')

theorem av_sub (hρ : Sph ρ) (hG : Obs G) (hG' : Obs G') : e.av (fun σ => G σ - G' σ) ρ = e.av G ρ - e.av G' ρ := by
  unfold av; simp_rw [mul_sub]; exact integral_sub (e.av_int hρ hG) (e.av_int hρ hG')

theorem av_smul (c : ℝ) (G : Measure E → ℝ) (ρ : Measure E) : e.av (fun σ => c * G σ) ρ = c * e.av G ρ := by
  unfold av; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

theorem av_congr (hρ : Sph ρ) (h : ∀ σ, Sph σ → G σ = G' σ) : e.av G ρ = e.av G' ρ :=
  integral_congr_ae (Eventually.of_forall fun ω => by simp only; rw [h _ (e.po_sph hρ ω)])

theorem av_abs (G : Measure E → ℝ) (ρ : Measure E) : |e.av G ρ| ≤ e.av (fun σ => |G σ|) ρ := by
  refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_)))
  simp only; rw [abs_mul, abs_of_nonneg (e.ev_nn ρ ω)]

end Ex
end Full
