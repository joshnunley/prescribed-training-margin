import Full.Coup
/-! From a likely event to the mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Relative entropy of the conditional law. -/
theorem ent_cond [IsProbabilityMeasure μ] {G : Set X} (mG : MeasurableSet G) {β : ℝ} (hβ : 0 < β) (h : ENNReal.ofReal β ≤ μ G) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ G → f x = 0) ∧ ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1 ∧ Ent μ f ≤ ENNReal.ofReal (-Real.log β) := by
  set p := μ.real G with hp
  have bp : β ≤ p := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h
  have p0 : 0 < p := hβ.trans_le bp
  have p1 : p ≤ 1 := measureReal_le_one
  have mf : Measurable (G.indicator fun _ => p⁻¹ : X → ℝ) := measurable_const.indicator mG
  have f0 (x) : 0 ≤ (G.indicator fun _ => p⁻¹ : X → ℝ) x := indicator_nonneg (fun _ _ => (inv_pos.mpr p0).le) x
  refine ⟨G.indicator fun _ => p⁻¹, mf, f0, fun x hx => indicator_of_notMem hx _, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_const _).indicator mG) (Eventually.of_forall f0), integral_indicator_const _ mG, smul_eq_mul, ← hp, mul_inv_cancel₀ p0.ne', ENNReal.ofReal_one]
  · have e (x) : klFun ((G.indicator fun _ => p⁻¹ : X → ℝ) x) = (G.indicator fun _ => klFun p⁻¹ - 1 : X → ℝ) x + 1 := by
      by_cases hx : x ∈ G
      · rw [indicator_of_mem hx, indicator_of_mem hx]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, klFun_apply]; simp
    have i1 : Integrable (G.indicator fun _ => klFun p⁻¹ - 1 : X → ℝ) μ := (integrable_const _).indicator mG
    have i2 : Integrable (fun x => klFun ((G.indicator fun _ => p⁻¹ : X → ℝ) x)) μ := (i1.add (integrable_const 1)).congr (Eventually.of_forall fun x => (e x).symm)
    rw [Ent, ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun x => klFun_nonneg (f0 x))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [e]
    rw [integral_add i1 (integrable_const 1), integral_indicator_const _ mG, ← hp, integral_const, probReal_univ, one_smul, smul_eq_mul, klFun_apply, Real.log_inv]
    have : p * (p⁻¹ * -Real.log p + 1 - p⁻¹ - 1) + 1 = -Real.log p := by field_simp; ring
    rw [this]
    exact neg_le_neg (Real.log_le_log hβ bp)
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Mean of the determinant over a Gaussian matrix. -/
def Fd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c L : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → E, Ph c (Om L t y) ∂(Measure.pi fun _ : Fin n => stdGaussian E)

theorem rows_int : Integrable (fun y : Fin n → E => ∑ i, ‖y i‖ ^ 2) (Measure.pi fun _ : Fin n => stdGaussian E) ∧
    ∫ y : Fin n → E, ∑ i, ‖y i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussian E) = n * Module.finrank ℝ E := by
  have e (i : Fin n) := measurePreserving_eval (fun _ : Fin n => stdGaussian E) i
  have h1 (i : Fin n) : Integrable (fun y : Fin n → E => ‖y i‖ ^ 2) (Measure.pi fun _ : Fin n => stdGaussian E) := (e i).integrable_comp_of_integrable (norm_sq_int (E := E))
  have h2 (i : Fin n) : ∫ y : Fin n → E, ‖y i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussian E) = Module.finrank ℝ E := by
    have a : (Measure.pi fun _ : Fin n => stdGaussian E).map (fun y : Fin n → E => y i) = stdGaussian E := (e i).map_eq
    rw [← norm_sq_mean (E := E)]
    conv_rhs => rw [← a]
    rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem Ph_meas1 (c L : ℝ) (t : Fin n → ℝ) : Measurable fun y : Fin n → E => Ph c (Om L t y) :=
  Measurable.comp (g := fun q : (Fin n → ℝ) × (Fin n → E) => Ph c (Om L q.1 q.2)) (f := fun y : Fin n → E => (t, y)) (Ph_meas c L) (measurable_const.prodMk measurable_id)

theorem Fd_int {c : ℝ} (hc : 0 < c) (L : ℝ) (t : Fin n → ℝ) : Integrable (fun y : Fin n → E => Ph c (Om L t y)) (Measure.pi fun _ : Fin n => stdGaussian E) := by
  have m := Ph_meas1 (E := E) c L t
  set T := ∑ i, |t i| with hT
  have b (y : Fin n → E) : |Ph c (Om L t y)| ≤ (Module.finrank ℝ E * |Real.log c| + Module.finrank ℝ E * |Real.log (L ^ 2 + c ^ 2) / 2|) + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * ∑ i, ‖y i‖ ^ 2)) := by
    have h1 := Ph_low hc (Om_symm L t y)
    have h2 := Ph_up hc L t y
    have h3 : ∑ i, |t i| * ‖y i‖ ^ 2 ≤ T * ∑ i, ‖y i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => |t i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
    have h4 : (2 * c)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |t i| * ‖y i‖ ^ 2) ≤ (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * ∑ i, ‖y i‖ ^ 2)) := by gcongr
    have h5 : 0 ≤ (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * ∑ i, ‖y i‖ ^ 2)) := by
      have : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg _
      have : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      positivity
    have d0 : (0:ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c)) d0
    have h7 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (L ^ 2 + c ^ 2) / 2)) d0
    have h8 := mul_nonneg d0 (abs_nonneg (Real.log c))
    have h9 := mul_nonneg d0 (abs_nonneg (Real.log (L ^ 2 + c ^ 2) / 2))
    rw [abs_le]; constructor <;> linarith
  exact ((integrable_const _).add (((rows_int.1.const_mul T).const_mul _).const_mul _)).mono' m.aestronglyMeasurable (Eventually.of_forall b)

theorem young {D a b r : ℝ} (hr : 0 < r) : D * (a + b) ≤ r / 2 * D ^ 2 + (a ^ 2 + b ^ 2) / r := by
  have e : r / 2 * D ^ 2 + (a ^ 2 + b ^ 2) / r - D * (a + b) = ((r * D - (a + b)) ^ 2 + (a - b) ^ 2) / (2 * r) := by field_simp; ring
  have : 0 ≤ ((r * D - (a + b)) ^ 2 + (a - b) ^ 2) / (2 * r) := by positivity
  linarith

/-- **From an event to the mean.** -/
theorem cond_int {c L T C0 U β r : ℝ} (hc : 0 < c) {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ T) (hr : 0 < r) (hβ : 0 < β) (hβ1 : β ≤ 1) (T0 : 0 ≤ T)
    {G : Set (Fin n → E)} (mG : MeasurableSet G) (hG : ENNReal.ofReal β ≤ (Measure.pi fun _ : Fin n => stdGaussian E) G)
    (h1 : ∀ x ∈ G, ‖rm x‖ ^ 2 ≤ C0 * n) (h2 : ∀ x ∈ G, Ph c (Om L t x) ≤ U) :
    Fd E c L t ≤ U + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * (r / 2 * (3 * -Real.log β + 1) + (Module.finrank ℝ E * (C0 * n) + n * Module.finrank ℝ E) / r))) := by
  set R := Measure.pi fun _ : Fin n => stdGaussian E with hR
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨f, mf, f0, fG, f1, f2⟩ := ent_cond mG hβ hG
  obtain ⟨γ, pγ, g1', g2, g3⟩ := (tc_mat (E := E) (n := n) one_pos).coup sqM_meas mf f0 f1
  have lb : 0 ≤ -Real.log β := by have := Real.log_nonpos hβ.le hβ1; linarith
  -- the first matrix is in the event
  have aeG : ∀ᵐ q ∂γ, q.1 ∈ G := by
    have : ∀ᵐ x ∂(γ.map Prod.fst), x ∈ G := by
      rw [g1', ae_withDensity_iff mf.ennreal_ofReal]
      refine Eventually.of_forall fun x hx => ?_
      by_contra h
      rw [fG x h, ENNReal.ofReal_zero] at hx; exact hx rfl
    exact ae_of_ae_map measurable_fst.aemeasurable this
  -- the distance
  set S : (Fin n → E) × (Fin n → E) → ℝ := fun q => ∑ i, ‖q.1 i - q.2 i‖ ^ 2 with hS
  have mS : Measurable S := by fun_prop
  have S0 (q) : 0 ≤ S q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have eS (q) : sqM q.1 q.2 = ENNReal.ofReal (S q) := by rw [sqM, hS, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]; rfl
  have lS : ∫⁻ q, ENNReal.ofReal (S q) ∂γ ≤ ENNReal.ofReal (3 * -Real.log β + 1) := by
    simp_rw [eS] at g3
    refine g3.trans ?_
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)]
    gcongr
    norm_num
  have iS : Integrable S γ := ⟨mS.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall S0)]; exact lS.trans_lt ENNReal.ofReal_lt_top⟩
  have bS : ∫ q, S q ∂γ ≤ 3 * -Real.log β + 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal iS (Eventually.of_forall S0)] at lS
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp lS
  -- the second matrix
  have mp2 : MeasurePreserving (Prod.snd : (Fin n → E) × (Fin n → E) → Fin n → E) γ R := ⟨measurable_snd, g2⟩
  have trans {F : (Fin n → E) → ℝ} (mF : Measurable F) : ∫ q, F q.2 ∂γ = ∫ y, F y ∂R := by
    have := integral_map (μ := γ) measurable_snd.aemeasurable (f := F) mF.aestronglyMeasurable
    rw [← this, mp2.map_eq]
  have iN : Integrable (fun q : (Fin n → E) × (Fin n → E) => ∑ i, ‖q.2 i‖ ^ 2) γ := mp2.integrable_comp_of_integrable rows_int.1
  have eN : ∫ q : (Fin n → E) × (Fin n → E), ∑ i, ‖q.2 i‖ ^ 2 ∂γ = n * d := by
    rw [trans (F := fun y => ∑ i, ‖y i‖ ^ 2) (by fun_prop)]; exact rows_int.2
  have iP : Integrable (fun q : (Fin n → E) × (Fin n → E) => Ph c (Om L t q.2)) γ := mp2.integrable_comp_of_integrable (Fd_int hc L t)
  have eP : Fd E c L t = ∫ q : (Fin n → E) × (Fin n → E), Ph c (Om L t q.2) ∂γ := (trans (Ph_meas1 c L t)).symm
  have iB : Integrable (fun q : (Fin n → E) × (Fin n → E) => r / 2 * S q + (d * (C0 * n) + ∑ i, ‖q.2 i‖ ^ 2) / r) γ := (iS.const_mul _).add (((integrable_const _).add iN).div_const _)
  have iB2 : Integrable (fun q : (Fin n → E) × (Fin n → E) => (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * (r / 2 * S q + (d * (C0 * n) + ∑ i, ‖q.2 i‖ ^ 2) / r)))) γ := ((iB.const_mul _).const_mul _).const_mul _
  have iB3 : Integrable (fun q : (Fin n → E) × (Fin n → E) => (d * (C0 * n) + ∑ i, ‖q.2 i‖ ^ 2) / r) γ := ((integrable_const _).add iN).div_const _
  have pt : ∀ᵐ q ∂γ, Ph c (Om L t q.2) ≤ U + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * (T * (r / 2 * S q + (d * (C0 * n) + ∑ i, ‖q.2 i‖ ^ 2) / r))) := by
    filter_upwards [aeG] with q hq
    have h3 := Om_lip hc L t t q.1 q.2
    simp only [sub_self, abs_zero, zero_mul, zero_add] at h3
    refine h3.trans (add_le_add (h2 _ hq) ?_)
    have h4 : ∑ i, |t i| * (‖q.2 i - q.1 i‖ * (‖q.1 i‖ + ‖q.2 i‖)) ≤ T * (r / 2 * S q + (d * (C0 * n) + ∑ i, ‖q.2 i‖ ^ 2) / r) := by
      have h5 : ∀ i ∈ Finset.univ, |t i| * (‖q.2 i - q.1 i‖ * (‖q.1 i‖ + ‖q.2 i‖)) ≤ T * (r / 2 * ‖q.1 i - q.2 i‖ ^ 2 + (‖q.1 i‖ ^ 2 + ‖q.2 i‖ ^ 2) / r) := fun i _ => by
        rw [norm_sub_rev (q.2 i)]
        exact mul_le_mul (ht i) (young hr) (by positivity) T0
      refine (Finset.sum_le_sum h5).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      have h6 : ∑ i, ‖q.1 i‖ ^ 2 ≤ d * (C0 * n) := (rows_sq q.1).trans (mul_le_mul_of_nonneg_left (h1 _ hq) d0)
      gcongr
    gcongr
  have h7 := integral_mono_ae iP ((integrable_const U).add iB2) pt
  rw [eP]
  refine h7.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const U) iB2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul, integral_add (iS.const_mul _) iB3,
    integral_const_mul, integral_div, integral_add (integrable_const _) iN, integral_const, probReal_univ, one_smul, eN]
  gcongr

end Full
