import Full.Tau2
/-! The null law written with the direction of the auxiliary vector, the margins along it and an independent Gaussian matrix. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Direction of a vector. -/
def dr (x : E) : E := ‖x‖⁻¹ • x

theorem dr_norm {x : E} (hx : x ≠ 0) : ‖dr x‖ = 1 := by
  rw [dr, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
theorem dr_le (x : E) : ‖dr x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, dr, smul_zero, norm_zero]; exact zero_le_one
  · exact (dr_norm hx).le
theorem dr_meas : Measurable (dr : E → E) := by unfold dr; fun_prop
theorem norm_dr (x : E) : ‖x‖ • dr x = x := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_smul]
  · rw [dr, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem ne_zero_ae [Nontrivial E] : ∀ᵐ x ∂(stdGaussian E), x ≠ 0 := by
  have h := (sphU_sph (E := E)).nm
  rw [sphU, ae_map_iff (by fun_prop) (by measurability)] at h
  exact h.mono fun x hx h0 => by simp [h0] at hx

variable (S E n) in
/-- Auxiliary vector, marks with margins, side observation. -/
abbrev Sb := E × ((Fin n → S × ℝ) × E)

variable (π E n) in
/-- Null law of these variables. -/
def al : Measure (Sb S E n) := (stdGaussian E).prod ((Measure.pi fun _ : Fin n => π.prod g1).prod (stdGaussian E))
variable (E n) in
/-- Gaussian matrix. -/
def be : Measure (Fin n → E) := Measure.pi fun _ : Fin n => stdGaussian E

instance [IsProbabilityMeasure π] : IsProbabilityMeasure (al π E n) := by unfold al; infer_instance
instance : IsProbabilityMeasure (be E n) := by unfold be; infer_instance

/-- Row with margin `z` along `u`. -/
def rwz (u : E) (z : ℝ) (w : E) : E := z • u + (w - ⟪w, u⟫ • u)

theorem rwz_inner {u : E} (hu : ‖u‖ = 1) (z : ℝ) (w : E) : ⟪rwz u z w, u⟫ = z := by
  simp only [rwz, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring

theorem rwz_sub {u : E} (hu : ‖u‖ ≤ 1) (z : ℝ) (w : E) : ‖rwz u z w - w‖ ^ 2 ≤ 2 * z ^ 2 + 2 * ⟪w, u⟫ ^ 2 := by
  have e : rwz u z w - w = (z - ⟪w, u⟫) • u := by simp only [rwz, sub_smul]; abel
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (z - ⟪w, u⟫)), sq_nonneg (z + ⟪w, u⟫)]

/-- The data and the auxiliary vector as a function of the independent variables. -/
def Sp (q : Sb S E n × (Fin n → E)) : Dt S E n × E := ((fun i => ((q.1.2.1 i).1, rwz (dr q.1.1) (q.1.2.1 i).2 (q.2 i)), q.1.2.2), q.1.1)

theorem Sp_meas : Measurable (Sp : Sb S E n × (Fin n → E) → Dt S E n × E) := by
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => dr q.1.1 := dr_meas.comp (by fun_prop)
  unfold Sp rwz
  fun_prop

theorem rows_split [IsProbabilityMeasure π] {u : E} (hu : ‖u‖ = 1) {F : (Fin n → S × E) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ a, ∫⁻ w, F (fun i => ((a i).1, rwz u (a i).2 (w i))) ∂(be E n) ∂(Measure.pi fun _ : Fin n => π.prod g1) = ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) := by
  have h1 : MeasurePreserving (fun p : (S × ℝ) × E => (p.1.1, rwz u p.1.2 p.2)) ((π.prod g1).prod (stdGaussian E)) (π.prod (stdGaussian E)) := by
    have a1 : MeasurePreserving (fun p : ℝ × E => rwz u p.1 p.2) (g1.prod (stdGaussian E)) (stdGaussian E) := ⟨by unfold rwz; fun_prop, split_dir hu⟩
    exact ((MeasurePreserving.id π).prod a1).comp (measurePreserving_prodAssoc π g1 (stdGaussian E))
  have h2 := measurePreserving_pi (fun _ : Fin n => (π.prod g1).prod (stdGaussian E)) (fun _ : Fin n => π.prod (stdGaussian E)) fun _ => h1
  have h3 := (measurePreserving_arrowProdEquivProdArrow (S × ℝ) E (Fin n) (fun _ => π.prod g1) (fun _ => stdGaussian E)).symm
  have h4 := h2.comp h3
  rw [← h4.lintegral_comp mF, be]
  exact (lintegral_prod _ (mF.comp h4.measurable).aemeasurable).symm

/-- **The null law** in the new variables. -/
theorem Sp_mp [Nontrivial E] [IsProbabilityMeasure π] : MeasurePreserving (Sp : Sb S E n × (Fin n → E) → Dt S E n × E) ((al π E n).prod (be E n)) ((nullLaw π E n).prod (stdGaussian E)) := by
  have : IsProbabilityMeasure (nullLaw π E n) := by unfold nullLaw; infer_instance
  refine ⟨Sp_meas, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have mG : Measurable fun q : Sb S E n × (Fin n → E) => F (Sp q) := mF.comp Sp_meas
  rw [lintegral_map mF Sp_meas, lintegral_prod _ mG.aemeasurable, al, lintegral_prod _ mG.lintegral_prod_right'.aemeasurable, lintegral_prod_symm' _ mF]
  refine lintegral_congr_ae (ne_zero_ae.mono fun x hx => ?_)
  have hu := dr_norm hx
  have mF1 : Measurable fun ω : Dt S E n => F (ω, x) := mF.comp measurable_prodMk_right
  have mG1 : Measurable fun q : (Fin n → S × ℝ) × E => ∫⁻ w, F (Sp ((x, q), w)) ∂(be E n) := mG.lintegral_prod_right'.comp measurable_prodMk_left
  beta_reduce
  rw [nullLaw, lintegral_prod_symm' _ mF1]
  refine (lintegral_prod_symm' _ mG1).trans (lintegral_congr fun y => ?_)
  exact rows_split hu (F := fun a => F ((a, y), x)) (mF1.comp measurable_prodMk_right)

end Full
