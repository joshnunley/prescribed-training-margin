import Full.Val2
/-! Couplings of Gaussian matrices, and the change of the determinant between two matrices. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {c : X → X → ℝ≥0∞} {C δ : ℝ≥0∞}

/-- Transport inequality in the form of a coupling. -/
theorem TC.coup [IsProbabilityMeasure μ] (h : TC μ c C δ) (mc : Measurable (Function.uncurry c)) {f : X → ℝ} (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x) (f1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) :
    ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ.withDensity (fun x => ENNReal.ofReal (f x)) ∧ γ.map Prod.snd = μ ∧
      ∫⁻ q, c q.1 q.2 ∂γ ≤ C * Ent μ f + δ := by
  obtain ⟨K, hK, K1, K2⟩ := h Unit (fun _ => f) (mf.comp measurable_snd) (fun _ => f0) fun _ => f1
  have mo := mf.ennreal_ofReal
  set ν := μ.withDensity fun x => ENNReal.ofReal (f x) with hν
  have pν : IsProbabilityMeasure ν := ⟨by rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, f1]⟩
  let κ : Kernel X X := K.comap (fun x => ((), x)) (by fun_prop)
  have ap (x : X) : κ x = K ((), x) := Kernel.comap_apply _ _ _
  have pκ : IsMarkovKernel κ := ⟨fun x => by rw [ap]; infer_instance⟩
  have int {F : X × X → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(ν ⊗ₘ κ) = ∫⁻ x, ENNReal.ofReal (f x) * ∫⁻ y, F (x, y) ∂(K ((), x)) ∂μ := by
    rw [Measure.lintegral_compProd mF, hν, lintegral_withDensity_eq_lintegral_mul _ mo (mF.lintegral_kernel_prod_right')]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, ap]
  refine ⟨ν ⊗ₘ κ, inferInstance, Measure.fst_compProd ν κ, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun G mG => ?_
    rw [lintegral_map mG measurable_snd]
    exact (int (mG.comp measurable_snd)).trans (K1 () G mG)
  · exact (int mc).le.trans (K2 ())
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Squared distance of two vectors. -/
def sqE (x y : E) : ℝ≥0∞ := ENNReal.ofReal (‖x - y‖ ^ 2)

theorem sqE_meas : Measurable (Function.uncurry (sqE (E := E))) := (by fun_prop : Measurable fun p : E × E => ‖p.1 - p.2‖ ^ 2).ennreal_ofReal

theorem tc_std {δ : ℝ} (hδ : 0 < δ) : TC (stdGaussian E) sqE 3 (ENNReal.ofReal δ) := by
  set d := Module.finrank ℝ E with hd
  set b := stdOrthonormalBasis ℝ E
  have h1 := (tc_g1 (by positivity : 0 < δ / (d + 1))).pi sqd_meas d
  set e : (Fin d → ℝ) ≃ᵐ E := ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.measurableEquiv.symm) with he
  have ea (x : Fin d → ℝ) : e x = ∑ i, x i • b i := by
    rw [b.sum_repr_symm]; rfl
  have mp : MeasurePreserving e (Measure.pi fun _ : Fin d => g1) (stdGaussian E) := by
    refine ⟨e.measurable, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    congr 1
    funext x; exact ea x
  have h2 := h1.equiv e mp sqE_meas fun x y => by
    rw [sqE, ea, ea, ← Finset.sum_sub_distrib, ← b.sum_sq_inner_right, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sqd]; congr 2
    simp only [← sub_smul, inner_sum, real_inner_smul_right, b.inner_eq_ite]; simp
  -- weaken the constant
  intro A _ f mf f0 f1
  obtain ⟨K, hK, K1, K2⟩ := h2 A f mf f0 f1
  refine ⟨K, hK, K1, fun a => (K2 a).trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

/-- Squared distance of two matrices. -/
def sqM (x y : Fin n → E) : ℝ≥0∞ := ∑ i, sqE (x i) (y i)

theorem sqM_meas : Measurable (Function.uncurry (sqM (E := E) (n := n))) := by
  have : Measurable fun p : (Fin n → E) × (Fin n → E) => ∑ i, Function.uncurry sqE (p.1 i, p.2 i) := Finset.measurable_sum _ fun i _ => sqE_meas.comp (by fun_prop : Measurable fun p : (Fin n → E) × (Fin n → E) => (p.1 i, p.2 i))
  exact this

theorem tc_mat {δ : ℝ} (hδ : 0 < δ) : TC (Measure.pi fun _ : Fin n => stdGaussian E) sqM 3 (ENNReal.ofReal δ) := by
  have h1 := (tc_std (E := E) (by positivity : 0 < δ / (n + 1))).pi sqE_meas n
  intro A _ f mf f0 f1
  obtain ⟨K, hK, K1, K2⟩ := h1 A f mf f0 f1
  refine ⟨K, hK, K1, fun a => (K2 a).trans ?_⟩
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

/-- **Change of the determinant** between two matrices with weights. -/
theorem Om_lip {c : ℝ} (hc : 0 < c) (L : ℝ) (t t' : Fin n → ℝ) (x x' : Fin n → E) :
    Ph c (Om L t' x') ≤ Ph c (Om L t x) + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, (|t' i - t i| * ‖x' i‖ ^ 2 + |t i| * (‖x' i - x i‖ * (‖x i‖ + ‖x' i‖)))) := by
  set D := Om L t' x' - Om L t x with hD
  have sD (v w : E) : ⟪D v, w⟫ = ⟪v, D w⟫ := by
    simp only [hD, sub_apply, inner_sub_left, inner_sub_right, Om_symm]
  let u : Fin n ⊕ Fin n ⊕ Fin n → E := Sum.elim (fun i => (-((n : ℝ)⁻¹ * (t' i - t i))) • x' i)
    (Sum.elim (fun i => (-((n : ℝ)⁻¹ * t i)) • (x' i - x i)) fun i => (-((n : ℝ)⁻¹ * t i)) • x i)
  let w : Fin n ⊕ Fin n ⊕ Fin n → E := Sum.elim (fun i => x' i) (Sum.elim (fun i => x' i) fun i => x' i - x i)
  have hu (v : E) : D v = ∑ j, ⟪u j, v⟫ • w j := by
    simp only [hD, sub_apply, Om_apply, Fintype.sum_sum_type, u, w, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [real_inner_smul_left, inner_sub_left, smul_sub, smul_smul]
    module
  have h := Ph_lip hc (Om_symm L t x) sD hu
  have e : Om L t x + D = Om L t' x' := by rw [hD]; abel
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  simp only [Fintype.sum_sum_type, u, w, Sum.elim_inl, Sum.elim_inr, norm_smul, norm_neg, norm_mul, norm_inv, Real.norm_eq_abs, Nat.abs_cast]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The determinant is a measurable function of weights and matrix. -/
theorem Ph_meas (c L : ℝ) : Measurable fun q : (Fin n → ℝ) × (Fin n → E) => Ph c (Om L q.1 q.2) := by
  have m : StronglyMeasurable fun q : ((Fin n → ℝ) × (Fin n → E)) × E => Real.exp (‖q.2‖ ^ 2 / 2 - qf c (Om L q.1.1 q.1.2) q.2 / 2) := by
    refine Continuous.stronglyMeasurable ?_
    simp only [qf, Om_apply]; fun_prop
  exact (Real.measurable_log.comp (m.integral_prod_right' (ν := stdGaussian E)).measurable).neg

/-- Lower bound. -/
theorem Ph_low {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) : Module.finrank ℝ E * Real.log c ≤ Ph c A := by
  obtain ⟨e, a, h⟩ := spec A hA
  rw [Ph_eq hc h]
  have : (Module.finrank ℝ E : ℝ) * Real.log c = ∑ _k : Fin (Module.finrank ℝ E), Real.log c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [this]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : Real.log (c ^ 2) ≤ Real.log (a k ^ 2 + c ^ 2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (a k)])
  rw [Real.log_pow] at h1; push_cast at h1; linarith

/-- Upper bound. -/
theorem Ph_up {c : ℝ} (hc : 0 < c) (L : ℝ) (t : Fin n → ℝ) (x : Fin n → E) :
    Ph c (Om L t x) ≤ Module.finrank ℝ E * (Real.log (L ^ 2 + c ^ 2) / 2) + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |t i| * ‖x i‖ ^ 2) := by
  have h := Om_lip hc L (fun _ => 0) t x x
  simp only [sub_zero, abs_zero, zero_mul, add_zero] at h
  have e : Ph c (Om L (fun _ => 0) x) = Module.finrank ℝ E * (Real.log (L ^ 2 + c ^ 2) / 2) := by
    set b := stdOrthonormalBasis ℝ E
    rw [Ph_eq (e := b) (a := fun _ => L) hc fun v => ?_, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Om_apply, dg]
    simp only [zero_mul, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, mul_smul, ← Finset.smul_sum]
    congr 1
    have := b.sum_repr v
    simp only [b.repr_apply_apply] at this
    exact this.symm
  rw [e] at h; exact h

/-- Sum of the squared lengths of the rows. -/
theorem rows_sq (x : Fin n → E) : ∑ i, ‖x i‖ ^ 2 ≤ Module.finrank ℝ E * ‖rm x‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have e : ∑ i, ‖x i‖ ^ 2 = ∑ k, ∑ i, ⟪x i, b k⟫ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (b.sum_sq_inner_left (x i)).symm
  rw [e]
  refine (Finset.sum_le_sum fun k _ => rm_sum x (b k)).trans (le_of_eq ?_)
  simp [b.norm_eq_one]

end Full
