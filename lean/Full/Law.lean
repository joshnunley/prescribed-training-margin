import Full.Entropy
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
/-! The law of the observed data as a measure, its relative entropy, and arrays of independent rows. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

namespace Ex
variable (e : Ex E)

/-- Law of the data when the direction has law `ρ`. -/
def law (ρ : Measure E) : Measure e.Ω := e.P.withDensity fun ω => ENNReal.ofReal (e.ev ρ ω)

theorem law_ac (ρ : Measure E) : e.law ρ ≪ e.P := withDensity_absolutelyContinuous _ _

theorem law_prob (hρ : Sph ρ) : IsProbabilityMeasure (e.law ρ) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (e.ev_int hρ)
    (Eventually.of_forall fun ω => e.ev_nn ρ ω), e.ev_one hρ, ENNReal.ofReal_one]

theorem law_int (hρ : Sph ρ) (F : e.Ω → ℝ) : ∫ ω, F ω ∂(e.law ρ) = ∫ ω, e.ev ρ ω * F ω ∂e.P := by
  have := hρ.prob
  rw [law, integral_withDensity_eq_integral_toReal_smul (e.ev_meas ρ).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (e.ev_nn ρ ω), smul_eq_mul]

/-- The likelihood ratio is the averaged likelihood. -/
theorem law_rn (hρ : Sph ρ) : (e.law ρ).rnDeriv e.P =ᵐ[e.P] fun ω => ENNReal.ofReal (e.ev ρ ω) := by
  have := hρ.prob
  exact Measure.rnDeriv_withDensity _ (e.ev_meas ρ).ennreal_ofReal

/-- The relative entropy of the data. -/
theorem law_kl (hρ : Sph ρ) : klDiv (e.law ρ) e.P = ENNReal.ofReal (e.inf ρ) := by
  have := e.law_prob hρ
  rw [klDiv_eq_lintegral_klFun_of_ac (e.law_ac ρ), inf, ofReal_integral_eq_lintegral_ofReal (e.inf_int hρ)
    (Eventually.of_forall fun ω => klFun_nonneg (e.ev_nn ρ ω))]
  refine lintegral_congr_ae ((e.law_rn hρ).mono fun ω h => ?_)
  simp only [h, ENNReal.toReal_ofReal (e.ev_nn ρ ω)]

theorem tr_meas : Measurable e.tr := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [tr, withDensity_apply _ hs]
  exact (e.meas.ennreal_ofReal).lintegral_prod_left'

/-- The law of the data is the mixture of the laws given the direction. -/
theorem law_bind (hρ : Sph ρ) : e.law ρ = ρ.bind e.tr := by
  have := hρ.prob
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs e.tr_meas.aemeasurable, law, withDensity_apply _ hs]
  simp_rw [tr, withDensity_apply _ hs]
  have hm : Measurable (Function.uncurry fun ω v => ENNReal.ofReal (e.L ω v)) := e.meas.ennreal_ofReal
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ᵐ ω ∂(e.P.restrict s), Integrable (e.L ω) ρ := ae_restrict_of_ae (e.good hρ)
  exact lintegral_congr_ae (h1.mono fun ω hω => ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall (e.nn ω)))

/-- The same experiment on a larger data space. -/
def pull {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → e.Ω) (hT : MeasurePreserving T P e.P) (L : Ω → E → ℝ)
    (hL : ∀ ω v, L ω v = e.L (T ω) v) : Ex E where
  Ω := Ω
  ms := inferInstance
  P := P
  L := L
  J := e.J
  prob := ⟨by
    have := hT.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rwa [preimage_univ, e.prob.measure_univ] at this⟩
  meas := by
    have : Function.uncurry L = fun p : Ω × E => e.L (T p.1) p.2 := funext fun p => hL p.1 p.2
    rw [this]
    exact e.meas.comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd)
  nn := fun ω v => by rw [hL]; exact e.nn _ v
  one := fun v hv => by
    simp_rw [hL]
    rw [← e.one v hv, ← hT.map_eq, integral_map hT.measurable.aemeasurable (e.meas_left v).aestronglyMeasurable]
  ent := fun v hv => by
    simp_rw [hL]
    exact hT.integrable_comp_of_integrable (e.ent v hv)
  le := fun v hv => by
    simp_rw [hL]
    refine le_of_eq_of_le ?_ (e.le v hv)
    conv_rhs => rw [← hT.map_eq]
    have hm : Measurable fun ω => klFun (e.L ω v) := measurable_klFun.comp (e.meas_left v)
    rw [integral_map hT.measurable.aemeasurable hm.aestronglyMeasurable]

variable (r : Ex E)

/-- Stacking the entries of an array of rows. -/
def stk : (n : ℕ) → (Fin n → r.Ω) × e.Ω → (tow r e n).Ω
  | 0, ω => ω.2
  | n + 1, ω => (ω.1 0, stk n (fun i => ω.1 (Fin.succAbove 0 i), ω.2))

theorem stk_mp (n : ℕ) : MeasurePreserving (stk e r n) ((Measure.pi fun _ : Fin n => r.P).prod e.P) (tow r e n).P := by
  induction n with
  | zero =>
    have := e.prob
    exact measurePreserving_snd (μ := Measure.pi fun _ : Fin 0 => r.P) (ν := e.P)
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => r.P) 0).prod (MeasurePreserving.id e.P)
    have h2 := measurePreserving_prodAssoc r.P (Measure.pi fun _ : Fin n => r.P) e.P
    exact ((MeasurePreserving.id r.P).prod ih).comp (h2.comp h1)

theorem stk_L (n : ℕ) (ω : (Fin n → r.Ω) × e.Ω) (v : E) : (∏ i, r.L (ω.1 i) v) * e.L ω.2 v = (tow r e n).L (stk e r n ω) v := by
  induction n with
  | zero => simp [stk, tow]
  | succ n ih =>
    have := ih (fun i => ω.1 (Fin.succAbove 0 i), ω.2)
    change _ = r.L (ω.1 0) v * (tow r e n).L (stk e r n (fun i => ω.1 (Fin.succAbove 0 i), ω.2)) v
    rw [← this, Fin.prod_univ_succ, mul_assoc]
    simp only [Fin.zero_succAbove]

/-- An array of `n` independent rows together with one more experiment. -/
def fam (n : ℕ) : Ex E :=
  (tow r e n).pull ((Measure.pi fun _ : Fin n => r.P).prod e.P) (stk e r n) (stk_mp e r n) (fun ω v => (∏ i, r.L (ω.1 i) v) * e.L ω.2 v)
    (stk_L e r n)

theorem fam_iso (n : ℕ) : Iso (fam e r n) (tow r e n) := ⟨stk e r n, stk_mp e r n, fun ω v => (stk_L e r n ω v).symm⟩

end Ex

theorem pi_dens {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) (h1 : IsProbabilityMeasure (μ.withDensity f)) :
    (Measure.pi fun _ : ι => μ).withDensity (fun ω => ∏ i, f (ω i)) = Measure.pi fun _ : ι => μ.withDensity f := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hi (i : ι) : Measurable ((s i).indicator f) := hf.indicator (hs i)
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : ι => μ) Finset.univ (fun i ω => (s i).indicator f (ω i))
    (iIndepFun_pi fun i => (hi i).aemeasurable) (fun i => (hi i).comp (measurable_pi_apply i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine Eq.trans (lintegral_congr fun ω => ?_) (h2.trans (Finset.prod_congr rfl fun i _ => ?_))
  · by_cases h : ω ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) f).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, ω i ∉ s i := by simpa [mem_univ_pi] using h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
  · rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
    exact (measurePreserving_eval (fun _ : ι => μ) i).lintegral_comp (hi i)

/-- Given the direction the rows are independent. -/
theorem Ex.fam_tr (e r : Ex E) (n : ℕ) {v : E} (hv : ‖v‖ = 1) :
    (e.fam r n).tr v = (Measure.pi fun _ : Fin n => r.tr v).prod (e.tr v) := by
  have h1 := r.tr_prob hv
  have h2 := e.tr_prob hv
  have hr := (r.meas_left v).ennreal_ofReal
  have hp : Measurable fun ω : Fin n → r.Ω => ∏ i, ENNReal.ofReal (r.L (ω i) v) :=
    Finset.measurable_fun_prod _ fun i _ => hr.comp (measurable_pi_apply i)
  have key := prod_withDensity (μ := Measure.pi fun _ : Fin n => r.P) (ν := e.P) hp (e.meas_left v).ennreal_ofReal
  rw [pi_dens r.P hr h1] at key
  refine Eq.trans ?_ key.symm
  change ((Measure.pi fun _ : Fin n => r.P).prod e.P).withDensity _ = _
  refine congrArg _ (funext fun ω => ?_)
  change ENNReal.ofReal ((∏ i, r.L (ω.1 i) v) * e.L ω.2 v) = _
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => r.nn _ v), ENNReal.ofReal_prod_of_nonneg fun i _ => r.nn _ v]

end Full
