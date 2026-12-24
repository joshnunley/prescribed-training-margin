import Full.Row3
import Full.Over2
/-! The data as rows added one after the other: law of a row given the others, posterior means as a martingale. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

namespace Ex
variable (e e' : Ex E)

theorem ev_of {e e' : Ex E} {T : e.Ω → e'.Ω} (h : ∀ ω v, e'.L (T ω) v = e.L ω v) (ρ : Measure E) (ω : e.Ω) : e'.ev ρ (T ω) = e.ev ρ ω := by
  unfold ev; simp_rw [h]

theorem po_of {e e' : Ex E} {T : e.Ω → e'.Ω} (h : ∀ ω v, e'.L (T ω) v = e.L ω v) (ρ : Measure E) (ω : e.Ω) : e'.po ρ (T ω) = e.po ρ ω := by
  unfold po; simp_rw [ev_of h, h]

theorem law_lint [SFinite ρ] {F : e.Ω → ℝ≥0∞} (mF : Measurable F) : ∫⁻ ω, F ω ∂(e.law ρ) = ∫⁻ ω, ENNReal.ofReal (e.ev ρ ω) * F ω ∂e.P := by
  rw [law, lintegral_withDensity_eq_lintegral_mul _ (e.ev_meas ρ).ennreal_ofReal mF]; rfl

theorem law_pos [SFinite ρ] : ∀ᵐ ω ∂(e.law ρ), 0 < e.ev ρ ω := by
  have m := (e.ev_meas ρ).ennreal_ofReal
  rw [law, ae_withDensity_iff m]
  exact Eventually.of_forall fun ω h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)

theorem law_of {e e' : Ex E} {T : e.Ω → e'.Ω} (hT : MeasurePreserving T e.P e'.P) (h : ∀ ω v, e'.L (T ω) v = e.L ω v) (ρ : Measure E) [SFinite ρ] :
    MeasurePreserving T (e.law ρ) (e'.law ρ) := by
  refine ⟨hT.measurable, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have mG : Measurable fun ω => ENNReal.ofReal (e'.ev ρ ω) * F ω := ((e'.ev_meas ρ).ennreal_ofReal).mul mF
  have mFT : Measurable fun ω => F (T ω) := mF.comp hT.measurable
  rw [lintegral_map mF hT.measurable, e.law_lint mFT, e'.law_lint mF, ← hT.map_eq, lintegral_map mG hT.measurable]
  exact lintegral_congr fun ω => by rw [ev_of h]

/-- Law of the second observation given the first. -/
def nx (hρ : Sph ρ) : Kernel e.Ω e'.Ω :=
  ⟨fun ω => e'.law (e.po ρ ω), by
    have := hρ.prob
    let κ : Kernel e.Ω E := ⟨e.po ρ, e.po_meas ρ⟩
    have : IsMarkovKernel κ := ⟨fun ω => e.po_prob ω⟩
    have m := (e'.obs_ev e.Ω κ).ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [law, withDensity_apply _ hs]
    exact m.lintegral_prod_right'⟩

theorem nx_apply (hρ : Sph ρ) (ω : e.Ω) : e.nx e' hρ ω = e'.law (e.po ρ ω) := rfl

theorem nx_prob (hρ : Sph ρ) : IsMarkovKernel (e.nx e' hρ) := ⟨fun ω => e'.law_prob (e.po_sph hρ ω)⟩

/-- **Two observations in turn.** -/
theorem law_mul (hρ : Sph ρ) {F : (e.mul e').Ω → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ p, F p ∂((e.mul e').law ρ) = ∫⁻ ω, ∫⁻ ω', F (e.pr e' ω ω') ∂(e.nx e' hρ ω) ∂(e.law ρ) := by
  have := hρ.prob
  have := e.nx_prob e' hρ
  have mF' : Measurable fun q : e.Ω × e'.Ω => F (e.pr e' q.1 q.2) := mF
  have m2 : Measurable fun ω => ∫⁻ ω', F (e.pr e' ω ω') ∂(e.nx e' hρ ω) := mF'.lintegral_kernel_prod_right' (κ := e.nx e' hρ)
  rw [(e.mul e').law_lint mF, e.law_lint m2]
  have mG : Measurable fun p : (e.mul e').Ω => ENNReal.ofReal ((e.mul e').ev ρ p) * F p := (((e.mul e').ev_meas ρ).ennreal_ofReal).mul mF
  refine (lintegral_prod (μ := e.P) (ν := e'.P) _ mG.aemeasurable).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [e.ev_mul e' hρ] with ω h1
  have mFω : Measurable fun ω' => F (e.pr e' ω ω') := mF'.comp measurable_prodMk_left
  have := e.po_prob (ρ := ρ) ω
  change ∫⁻ ω', ENNReal.ofReal ((e.mul e').ev ρ (e.pr e' ω ω')) * F (e.pr e' ω ω') ∂e'.P = ENNReal.ofReal (e.ev ρ ω) * ∫⁻ ω', F (e.pr e' ω ω') ∂(e.nx e' hρ ω)
  have mG : Measurable fun ω' => ENNReal.ofReal (e'.ev (e.po ρ ω) ω') * F (e.pr e' ω ω') := ((e'.ev_meas _).ennreal_ofReal).mul mFω
  rw [nx_apply, e'.law_lint mFω, ← lintegral_const_mul _ mG]
  refine lintegral_congr fun ω' => ?_
  have := h1 ω'
  rw [this, ENNReal.ofReal_mul (e.ev_nn _ _), mul_assoc]

theorem law_comp (hρ : Sph ρ) : (e.mul e').law ρ = (e.law ρ) ⊗ₘ (e.nx e' hρ) := by
  have := hρ.prob
  have := e.nx_prob e' hρ
  have := e.law_prob hρ
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  exact (e.law_mul e' hρ mF).trans (Measure.lintegral_compProd (μ := e.law ρ) (κ := e.nx e' hρ) mF).symm

theorem po_mul_ae (hρ : Sph ρ) : ∀ᵐ p ∂((e.mul e').law ρ), (e.mul e').po ρ p = e'.po (e.po ρ p.1) p.2 := by
  have := hρ.prob
  have h1 := (e.mul e').law_pos (ρ := ρ)
  have h2 : ∀ᵐ p ∂((e.mul e').law ρ), ∀ ω', 0 < (e.mul e').ev ρ (e.pr e' p.1 ω') → (e.mul e').po ρ (e.pr e' p.1 ω') = e'.po (e.po ρ p.1) ω' :=
    ((e.mul e').law_ac ρ).ae_le (Measure.quasiMeasurePreserving_fst.ae (e.po_mul e' hρ))
  filter_upwards [h1, h2] with p a b
  exact b p.2 a

/-- Joint law of the data and a posterior draw. -/
theorem law_draw (hρ : Sph ρ) {F : e.Ω × E → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ω, ∫⁻ v, F (ω, v) ∂(e.po ρ ω) ∂(e.law ρ) = ∫⁻ v, ∫⁻ ω, F (ω, v) ∂(e.tr v) ∂ρ := by
  have := hρ.prob
  let κ : Kernel e.Ω E := ⟨e.po ρ, e.po_meas ρ⟩
  have : IsMarkovKernel κ := ⟨fun ω => e.po_prob ω⟩
  have m2 : Measurable fun ω => ∫⁻ v, F (ω, v) ∂(e.po ρ ω) := mF.lintegral_kernel_prod_right' (κ := κ)
  have mL : Measurable fun q : e.Ω × E => ENNReal.ofReal (e.L q.1 q.2) := e.meas.ennreal_ofReal
  rw [e.law_lint m2]
  have a1 : ∀ᵐ ω ∂e.P, ENNReal.ofReal (e.ev ρ ω) * ∫⁻ v, F (ω, v) ∂(e.po ρ ω) = ∫⁻ v, ENNReal.ofReal (e.L ω v) * F (ω, v) ∂ρ := by
    filter_upwards [e.good hρ] with ω hω
    have mFω : Measurable fun v => F (ω, v) := mF.comp measurable_prodMk_left
    have mLω : Measurable fun v => ENNReal.ofReal (e.L ω v) := mL.comp measurable_prodMk_left
    rcases (e.ev_nn ρ ω).eq_or_lt with h0 | h0
    · rw [← h0, ENNReal.ofReal_zero, zero_mul]
      have := (integral_eq_zero_iff_of_nonneg (e.nn ω) hω).mp h0.symm
      have h2 : ∀ᵐ v ∂ρ, ENNReal.ofReal (e.L ω v) * F (ω, v) = 0 := this.mono fun v hv => by simp only [hv, Pi.zero_apply, ENNReal.ofReal_zero, zero_mul]
      rw [lintegral_congr_ae h2, lintegral_zero]
    · rw [e.po_pos h0, lintegral_withDensity_eq_lintegral_mul _ ((e.meas_right ω).const_mul _).ennreal_ofReal mFω,
        ← lintegral_const_mul _ ((((e.meas_right ω).const_mul _).ennreal_ofReal).mul mFω)]
      refine lintegral_congr fun v => ?_
      rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul h0.le, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  rw [lintegral_congr_ae a1, lintegral_lintegral_swap (mL.mul mF).aemeasurable]
  refine lintegral_congr fun v => ?_
  have mv : Measurable fun ω => F (ω, v) := mF.comp measurable_prodMk_right
  rw [tr, lintegral_withDensity_eq_lintegral_mul _ (e.meas_left v).ennreal_ofReal mv]; rfl

/-- Averages of the posterior mean after a further observation. -/
theorem nx_mean (hρ : Sph ρ) (ω : e.Ω) (x : E) : ∫ ω', ⟪x, mn (e'.po (e.po ρ ω) ω')⟫ ∂(e.nx e' hρ ω) = ⟪x, mn (e.po ρ ω)⟫ := by
  have hσ := e.po_sph hρ ω
  have := hσ.prob
  set σ := e.po ρ ω with hs
  rw [nx_apply, e'.law_int hσ]
  have o : ∀ᵐ ω' ∂e'.P, e'.ev σ ω' * ⟪x, mn (e'.po σ ω')⟫ = ∫ v, e'.L ω' v * ⟪x, v⟫ ∂σ := by
    filter_upwards [e'.good hσ] with ω' hω'
    have := e'.po_smul hω' (fun v => ⟪x, v⟫)
    rw [← mn_inner (e'.po_sph hσ ω').ball x]; exact this
  rw [integral_congr_ae o]
  have mm : Measurable (Function.uncurry fun (ω' : e'.Ω) (v : E) => e'.L ω' v * ⟪x, v⟫) := e'.meas.mul (by fun_prop)
  have j : Integrable (Function.uncurry fun (ω' : e'.Ω) (v : E) => e'.L ω' v * ⟪x, v⟫) (e'.P.prod σ) := by
    refine ((e'.joint hσ).mul_const ‖x‖).mono' mm.aestronglyMeasurable ?_
    have : ∀ᵐ q ∂(e'.P.prod σ), ‖q.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hσ.nm
    filter_upwards [this] with q hq
    simp only [Function.uncurry]
    rw [norm_mul, Real.norm_of_nonneg (e'.nn _ _)]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (le_of_eq ?_)) (e'.nn _ _)
    rw [hq, mul_one]
  rw [integral_integral_swap j, ← mn_inner hσ.ball x]
  refine integral_congr_ae (hσ.nm.mono fun v hv => ?_)
  simp only
  rw [integral_mul_const, e'.one v hv, one_mul]

/-- Orthogonality of increments. -/
theorem _root_.Full.mart0 {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [IsProbabilityMeasure μ] {κ : Kernel A B} [IsMarkovKernel κ]
    {U : A × B → ℝ} {V N : A → ℝ} (mU : Measurable U) (mV : Measurable V) (iN : Integrable (fun a => N a ^ 2) μ)
    (bU : ∀ p, |U p| ≤ N p.1) (bV : ∀ a, |V a| ≤ N a) (h : ∀ᵐ a ∂μ, ∫ b, U (a, b) ∂(κ a) = V a) :
    Integrable (fun p => U p ^ 2) (μ ⊗ₘ κ) ∧ ∫ p, (U p - V p.1) ^ 2 ∂(μ ⊗ₘ κ) = ∫ p, U p ^ 2 ∂(μ ⊗ₘ κ) - ∫ a, V a ^ 2 ∂μ := by
  have fst_mp : MeasurePreserving (fun p : A × B => p.1) (μ ⊗ₘ κ) μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have iN' : Integrable (fun p : A × B => N p.1 ^ 2) (μ ⊗ₘ κ) := fst_mp.integrable_comp_of_integrable iN
  have mV' : Measurable fun p : A × B => V p.1 := mV.comp measurable_fst
  have N0 (a : A) : 0 ≤ N a := (abs_nonneg _).trans (bV a)
  have sqb {W : A × B → ℝ} (mW : Measurable W) (h : ∀ p, |W p| ≤ N p.1 * N p.1) : Integrable W (μ ⊗ₘ κ) :=
    iN'.mono' mW.aestronglyMeasurable (Eventually.of_forall fun p => by rw [pow_two]; exact h p)
  have iUU : Integrable (fun p => U p ^ 2) (μ ⊗ₘ κ) := sqb (mU.pow_const 2) fun p => by
    rw [pow_two, abs_mul]; exact mul_le_mul (bU p) (bU p) (abs_nonneg _) (N0 _)
  have iVV : Integrable (fun p : A × B => V p.1 ^ 2) (μ ⊗ₘ κ) := sqb (mV'.pow_const 2) fun p => by
    rw [pow_two, abs_mul]; exact mul_le_mul (bV _) (bV _) (abs_nonneg _) (N0 _)
  have iUV : Integrable (fun p : A × B => U p * V p.1) (μ ⊗ₘ κ) := sqb (mU.mul mV') fun p => by
    rw [abs_mul]; exact mul_le_mul (bU p) (bV _) (abs_nonneg _) (N0 _)
  refine ⟨iUU, ?_⟩
  have cross : ∫ p : A × B, U p * V p.1 ∂(μ ⊗ₘ κ) = ∫ p : A × B, V p.1 ^ 2 ∂(μ ⊗ₘ κ) := by
    rw [Measure.integral_compProd iUV, Measure.integral_compProd iVV]
    refine integral_congr_ae (h.mono fun a ha => ?_)
    simp only
    rw [integral_mul_const, ha, integral_const, probReal_univ, one_smul, pow_two]
  have e4 : ∫ a, V a ^ 2 ∂μ = ∫ p : A × B, V p.1 ^ 2 ∂(μ ⊗ₘ κ) := by
    conv_lhs => rw [← fst_mp.map_eq]
    rw [integral_map measurable_fst.aemeasurable (mV.pow_const 2).aestronglyMeasurable]
  have e3 : ∫ p : A × B, (U p - V p.1) ^ 2 ∂(μ ⊗ₘ κ) = ∫ p : A × B, (U p ^ 2 - 2 * (U p * V p.1) + V p.1 ^ 2) ∂(μ ⊗ₘ κ) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  rw [e3, e4, integral_add (int_sub iUU (iUV.const_mul 2)) iVV, integral_sub iUU (iUV.const_mul 2), integral_const_mul, cross]
  ring

/-- **The posterior mean is a martingale**: squared increments along vectors determined by the earlier data. -/
theorem mart (hρ : Sph ρ) {X : e.Ω → E} (mX : Measurable X) (iX : Integrable (fun ω => ‖X ω‖ ^ 2) (e.law ρ)) :
    Integrable (fun p : (e.mul e').Ω => ⟪X p.1, mn ((e.mul e').po ρ p)⟫ ^ 2) ((e.mul e').law ρ) ∧
    ∫ p, (⟪X p.1, mn ((e.mul e').po ρ p)⟫ - ⟪X p.1, mn (e.po ρ p.1)⟫) ^ 2 ∂((e.mul e').law ρ) =
      ∫ p, ⟪X p.1, mn ((e.mul e').po ρ p)⟫ ^ 2 ∂((e.mul e').law ρ) - ∫ ω, ⟪X ω, mn (e.po ρ ω)⟫ ^ 2 ∂(e.law ρ) := by
  have := hρ.prob
  have := e.nx_prob e' hρ
  have := e.law_prob hρ
  have m1 : Measurable fun ω => mn (e.po ρ ω) := e.po_mn_meas ρ
  have m2 : Measurable fun p => mn ((e.mul e').po ρ p) := (e.mul e').po_mn_meas ρ
  have mU : Measurable fun p : e.Ω × e'.Ω => ⟪X p.1, mn ((e.mul e').po ρ (e.pr e' p.1 p.2))⟫ := (mX.comp measurable_fst).inner m2
  have hm : ∀ᵐ ω ∂(e.law ρ), ∫ ω', ⟪X ω, mn ((e.mul e').po ρ (e.pr e' ω ω'))⟫ ∂(e.nx e' hρ ω) = ⟪X ω, mn (e.po ρ ω)⟫ := by
    have h1 : ∀ᵐ p ∂((e.law ρ) ⊗ₘ (e.nx e' hρ)), (e.mul e').po ρ (e.pr e' p.1 p.2) = e'.po (e.po ρ p.1) p.2 := by
      have := e.po_mul_ae e' hρ
      rw [e.law_comp e' hρ] at this; exact this
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with ω hω
    rw [← e.nx_mean e' hρ ω (X ω)]
    exact integral_congr_ae (hω.mono fun ω' h => by simp only [h])
  have key := mart0 (μ := e.law ρ) (κ := e.nx e' hρ) mU (mX.inner m1) iX
    (fun p => (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm ((e.mul e').po_sph hρ _).ball)))
    (fun ω => (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm (e.po_sph hρ ω).ball))) hm
  rw [e.law_comp e' hρ]
  exact key

end Ex
end Full
