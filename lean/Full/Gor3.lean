import Full.Gor2
import Full.Spl
/-! **Gordon's inequality for a Gaussian matrix**, finite index sets. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
namespace Gor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Two lists of variables with the same characteristic function have the same law. -/
theorem law_gram {P Ω Ω' : Type} [Fintype P] [DecidableEq P] [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → P → ℝ} {Y : Ω' → P → ℝ}
    (mX : Measurable X) (mY : Measurable Y) (h : ∀ t : P → ℝ, ∫ ω, Complex.exp (((∑ p, t p * X ω p : ℝ) : ℂ) * Complex.I) ∂μ = ∫ ω, Complex.exp (((∑ p, t p * Y ω p : ℝ) : ℂ) * Complex.I) ∂ν) :
    μ.map X = ν.map Y := by
  have := Measure.isProbabilityMeasure_map (μ := μ) mX.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := ν) mY.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  have hL (x : P → ℝ) : L x = ∑ p, L (Pi.single p 1) * x p := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (Pi.single p (x p) : P → ℝ) = x p • Pi.single p 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply, integral_map mX.aemeasurable (by fun_prop), integral_map mY.aemeasurable (by fun_prop)]
  obtain ⟨s, hs⟩ : ∃ s : P → ℝ, ∀ x : P → ℝ, L x = ∑ p, s p * x p := ⟨_, hL⟩
  simp only [hs]
  exact h s

theorem cf_pi {ρ : Type} [Fintype ρ] (s : ρ → ℝ) : ∫ ω, Complex.exp (((∑ r, s r * ω r : ℝ) : ℂ) * Complex.I) ∂(G ρ) = Complex.exp (((-(∑ r, s r ^ 2) / 2 : ℝ) : ℂ)) := by
  have e (ω : ρ → ℝ) : Complex.exp (((∑ r, s r * ω r : ℝ) : ℂ) * Complex.I) = ∏ r, Complex.exp (((s r * ω r : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp only [e]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ρ => g1) (f := fun r x => Complex.exp (((s r * x : ℝ) : ℂ) * Complex.I))]
  simp only [cf_g1]
  rw [← Complex.exp_sum]; congr 1; push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The matrix process, with an independent scalar. -/
def XA (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (q : (Fin n → E) × ℝ) (p : P) : ℝ := ∑ i, y p i * ⟪q.1 i, x p⟫ + q.2 * ‖y p‖
/-- The vector process. -/
def XB (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (q : (Fin n → ℝ) × E) (p : P) : ℝ := ∑ i, y p i * q.1 i + ‖y p‖ * ⟪q.2, x p⟫

theorem XA_meas (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) : Measurable (XA x y) := by unfold XA; fun_prop
theorem XB_meas (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) : Measurable (XB x y) := by unfold XB; fun_prop

theorem cf_std (u : E) : ∫ x, Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian E) = Complex.exp (((-(‖u‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have h := charFun_stdGaussian (E := E) u
  rw [charFun_apply] at h
  rw [h]; congr 1; push_cast; ring

theorem XA_cf (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (t : P → ℝ) :
    ∫ q, Complex.exp (((∑ p, t p * XA x y q p : ℝ) : ℂ) * Complex.I) ∂((be E n).prod g1) = Complex.exp (((-(∑ i, ‖∑ p, (t p * y p i) • x p‖ ^ 2 + (∑ p, t p * ‖y p‖) ^ 2) / 2 : ℝ) : ℂ)) := by
  have e (q : (Fin n → E) × ℝ) : Complex.exp (((∑ p, t p * XA x y q p : ℝ) : ℂ) * Complex.I) =
      (∏ i, Complex.exp (((⟪q.1 i, ∑ p, (t p * y p i) • x p⟫ : ℝ) : ℂ) * Complex.I)) * Complex.exp ((((∑ p, t p * ‖y p‖) * q.2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 3
    simp only [XA, inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_prod_mul (fun q : Fin n → E => ∏ i, Complex.exp (((⟪q i, ∑ p, (t p * y p i) • x p⟫ : ℝ) : ℂ) * Complex.I)) (fun z : ℝ => Complex.exp ((((∑ p, t p * ‖y p‖) * z : ℝ) : ℂ) * Complex.I)), cf_g1, be,
    integral_fintype_prod_eq_prod (μ := fun _ : Fin n => stdGaussian E) (f := fun i z => Complex.exp (((⟪z, ∑ p, (t p * y p i) • x p⟫ : ℝ) : ℂ) * Complex.I))]
  simp only [cf_std]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1; push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]; ring

theorem XB_cf (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (t : P → ℝ) :
    ∫ q, Complex.exp (((∑ p, t p * XB x y q p : ℝ) : ℂ) * Complex.I) ∂((G (Fin n)).prod (stdGaussian E)) = Complex.exp (((-(∑ i, (∑ p, t p * y p i) ^ 2 + ‖∑ p, (t p * ‖y p‖) • x p‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have e (q : (Fin n → ℝ) × E) : Complex.exp (((∑ p, t p * XB x y q p : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((∑ i, (∑ p, t p * y p i) * q.1 i : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪q.2, ∑ p, (t p * ‖y p‖) • x p⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    simp only [XB, inner_sum, real_inner_smul_right, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  simp only [e]
  rw [integral_prod_mul (fun q : Fin n → ℝ => Complex.exp (((∑ i, (∑ p, t p * y p i) * q i : ℝ) : ℂ) * Complex.I)) (fun z : E => Complex.exp (((⟪z, ∑ p, (t p * ‖y p‖) • x p⟫ : ℝ) : ℂ) * Complex.I)), cf_pi, cf_std,
    ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Coordinates used for both processes. -/
abbrev Rr' (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Type := ((Fin n × Fin (Module.finrank ℝ E)) ⊕ Unit) ⊕ (Fin n ⊕ Fin (Module.finrank ℝ E))
def ca (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (p : P) : Rr' E n → ℝ :=
  Sum.elim (Sum.elim (fun q => y p q.1 * ⟪stdOrthonormalBasis ℝ E q.2, x p⟫) fun _ => ‖y p‖) fun _ => 0
def cb (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (p : P) : Rr' E n → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => y p i) fun k => ‖y p‖ * ⟪stdOrthonormalBasis ℝ E k, x p⟫)

theorem lc_cf {ρ : Type} [Fintype ρ] (a : P → ρ → ℝ) (t : P → ℝ) : ∫ ω, Complex.exp (((∑ p, t p * lc (a p) ω : ℝ) : ℂ) * Complex.I) ∂(G ρ) = Complex.exp (((-(∑ r, (∑ p, t p * a p r) ^ 2) / 2 : ℝ) : ℂ)) := by
  rw [← cf_pi]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  congr 3
  simp only [lc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

theorem basis_sq (u : E) : ∑ k, ⟪stdOrthonormalBasis ℝ E k, u⟫ ^ 2 = ‖u‖ ^ 2 := by
  have := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right u
  simpa using this
theorem basis_in (u w : E) : ∑ k, ⟪stdOrthonormalBasis ℝ E k, u⟫ * ⟪stdOrthonormalBasis ℝ E k, w⟫ = ⟪u, w⟫ := by
  rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner u w]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]

theorem XA_law (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) : ((be E n).prod g1).map (XA x y) = (G (Rr' E n)).map fun ω p => lc (ca x y p) ω := by
  refine law_gram (XA_meas x y) (measurable_pi_lambda _ fun p => lc_meas _) fun t => ?_
  rw [XA_cf, lc_cf]
  congr 4
  simp only [Fintype.sum_sum_type, ca, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← basis_sq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [real_inner_smul_right]; ring

theorem XB_law (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) : ((G (Fin n)).prod (stdGaussian E)).map (XB x y) = (G (Rr' E n)).map fun ω p => lc (cb x y p) ω := by
  refine law_gram (XB_meas x y) (measurable_pi_lambda _ fun p => lc_meas _) fun t => ?_
  rw [XB_cf, lc_cf]
  congr 4
  simp only [Fintype.sum_sum_type, cb, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  congr 1
  rw [← basis_sq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [real_inner_smul_right]; ring

theorem ca_cov (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (p q : P) : ∑ r, ca x y p r * ca x y q r = ⟪y p, y q⟫ * ⟪x p, x q⟫ + ‖y p‖ * ‖y q‖ := by
  simp only [Fintype.sum_sum_type, ca, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  rw [← basis_in (x p) (x q), PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem cb_cov (x : P → E) (y : P → EuclideanSpace ℝ (Fin n)) (p q : P) : ∑ r, cb x y p r * cb x y q r = ⟪y p, y q⟫ + ‖y p‖ * ‖y q‖ * ⟪x p, x q⟫ := by
  simp only [Fintype.sum_sum_type, cb, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
  congr 1
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; ring
  · rw [← basis_in, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Gordon's inequality for a Gaussian matrix**, finite index sets. -/
theorem gordon_fin {x : I × J → E} {y : I × J → EuclideanSpace ℝ (Fin n)} (c : I × J → ℝ) (hx : ∀ p, ‖x p‖ = 1) (same : ∀ i j j', x (i, j) = x (i, j') ∨ y (i, j) = y (i, j')) {η : ℝ} (hη : 0 < η) :
    ((G (Fin n)).prod (stdGaussian E)).real {q | ∀ i, ∃ j, η ≤ XB x y q (i, j) + c (i, j)} ≤ ((be E n).prod g1).real {q | ∀ i, ∃ j, -η < XA x y q (i, j) + c (i, j)} := by
  have df (p q : I × J) : ∑ r, ca x y p r * ca x y q r - ∑ r, cb x y p r * cb x y q r = (1 - ⟪x p, x q⟫) * (‖y p‖ * ‖y q‖ - ⟪y p, y q⟫) := by rw [ca_cov, cb_cov]; ring
  have key := gordon (a := ca x y) (b := cb x y) (c := c) (fun p q => by simp [Fintype.sum_sum_type, ca, cb]) (fun i j j' => ?_) (fun p q => ?_) hη
  · have mm (z : I × J → Rr' E n → ℝ) : Measurable fun (ω : Rr' E n → ℝ) p => lc (z p) ω := measurable_pi_lambda _ fun p => lc_meas _
    have mB : MeasurableSet {z : I × J → ℝ | ∀ i, ∃ j, η ≤ z (i, j) + c (i, j)} := by
      have : {z : I × J → ℝ | ∀ i, ∃ j, η ≤ z (i, j) + c (i, j)} = ⋂ i, ⋃ j, {z | η ≤ z (i, j) + c (i, j)} := by ext; simp
      rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_le measurable_const (by fun_prop)
    have mA : MeasurableSet {z : I × J → ℝ | ∀ i, ∃ j, -η < z (i, j) + c (i, j)} := by
      have : {z : I × J → ℝ | ∀ i, ∃ j, -η < z (i, j) + c (i, j)} = ⋂ i, ⋃ j, {z | -η < z (i, j) + c (i, j)} := by ext; simp
      rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (by fun_prop)
    have a1 := map_measureReal_apply (μ := (G (Fin n)).prod (stdGaussian E)) (XB_meas x y) mB
    have a2 := map_measureReal_apply (μ := (be E n).prod g1) (XA_meas x y) mA
    have a3 := map_measureReal_apply (μ := G (Rr' E n)) (mm (cb x y)) mB
    have a4 := map_measureReal_apply (μ := G (Rr' E n)) (mm (ca x y)) mA
    rw [← XB_law] at a3
    rw [← XA_law] at a4
    exact (a1.symm.trans a3).le.trans (key.trans (a4.symm.trans a2).le)
  · have := df (i, j) (i, j')
    rcases same i j j' with h | h
    · rw [h, real_inner_self_eq_norm_sq, hx] at this
      linarith
    · rw [h, real_inner_self_eq_norm_sq] at this
      nlinarith
  · have := df p q
    have h1 : ⟪x p, x q⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by rw [hx, hx, one_mul])
    have h2 := real_inner_le_norm (y p) (y q)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
end Gor
end Full
