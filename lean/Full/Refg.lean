import Full.Nu4
/-! The reference matrix for a general scalar law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {g h h1 h2 : S → ℝ → ℝ} {p c C Λ l ε : ℝ}

/-- Axis, triples (mark, fitted value, left vector) and Gaussian matrix. -/
abbrev Rf (S E : Type) (n : ℕ) := E × (Fin n → S × ℝ × ℝ) × (Fin n → E)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Law of axis, triples and Gaussian matrix. -/
def rl (ν : Measure (S × ℝ × ℝ)) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : Measure (Rf S E n) :=
  (sphU E).prod ((Measure.pi fun _ : Fin n => ν).prod (be E n))

/-- Rows of the reference matrix `z e₀ᵀ + P_f^⊥ W P_{e₀}^⊥`. -/
def X0 (q : Rf S E n) (i : Fin n) : E := Mt q.1 (fun i => (q.2.1 i).2.1) (unv fun i => (q.2.1 i).2.2) 0 q.2.2 i

/-- The data and the axis are close to the reference. -/
structure Ng (ε : ℝ) (D : Fin n → S × E) (e : E) (q : Rf S E n) : Prop where
  rows : ∑ i, ‖(D i).2 - X0 q i‖ ^ 2 ≤ ε * n
  axis : ‖e - q.1‖ ^ 2 ≤ ε
  marks : ∃ N : Finset (Fin n), (∀ i, i ∉ N → (D i).1 = (q.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n

theorem unv_smul (F : Fin n → ℝ) {a : ℝ} (ha : 0 < a) : (unv fun i => a * F i) = unv F := by
  funext i
  have : ∑ j, (a * F j) ^ 2 = a ^ 2 * ∑ j, F j ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  rw [unv, unv, this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_inv]
  field_simp

theorem dr_smul (x : E) {a : ℝ} (ha : 0 < a) : dr (a • x) = dr x := by
  rw [dr, dr, norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

/-- From the smooth reference to the general one. -/
def tr3 (h h1 : S → ℝ → ℝ) (p : ℝ) (q : S × ℝ) : S × ℝ × ℝ := (q.1, q.2, √p * ks h h1 p q.1 (√p * q.2))
def toR (h h1 : S → ℝ → ℝ) (p : ℝ) (q : Sb S E n × (Fin n → E)) : Rf S E n := (dr q.1.1, (fun i => tr3 h h1 p (q.1.2.1 i)), q.2)

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem tr3_meas (hp : p < 1) : Measurable (tr3 h h1 p) := by
  have := (T.ks_meas hp).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
  exact measurable_fst.prodMk (measurable_snd.prodMk (this.const_mul √p))

theorem toR_meas (hp : p < 1) : Measurable (toR h h1 p : Sb S E n × (Fin n → E) → Rf S E n) := by
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => dr q.1.1 := dr_meas.comp (by fun_prop)
  have m2 : Measurable fun q : Sb S E n × (Fin n → E) => fun i => tr3 h h1 p (q.1.2.1 i) := measurable_pi_lambda _ fun i => (T.tr3_meas hp).comp (by fun_prop)
  exact m1.prodMk (m2.prodMk measurable_snd)

omit T in
theorem toR_X0 (h0 : 0 < p) (q : Sb S E n × (Fin n → E)) (i : Fin n) : X0 (toR h h1 p q) i = Xr h h1 p q i := by
  unfold X0 Xr toR tr3
  simp only
  rw [unv_smul _ (Real.sqrt_pos.mpr h0)]

/-- The two scalar laws agree for smooth channels. -/
theorem nu_nv (ch : Chan π h) (h0 : 0 < p) (hp : p < 1) : (nu π h h1 h2 p).map (tr3 h h1 p) = nv π h p := by
  have m := T.tr3_meas hp
  have s0 := (Real.sqrt_pos.mpr h0).ne'
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have m1 : Measurable fun q => G (tr3 h h1 p q) := mG.comp m
  have m2 : Measurable fun q => G (Vt h p q) := mG.comp (Vt_meas ch.meas p)
  rw [lintegral_map mG m, T.nu_lint hp h0 ch m1, nv, lintegral_map mG (Vt_meas ch.meas p), lw_lint ch.meas m2]
  refine lintegral_congr fun q => ?_
  rw [T.vt_eq h0 hp]
  simp only [tr3]
  rw [← mul_assoc, mul_inv_cancel₀ s0, one_mul, T.ks_rg hp, rg]
  congr 3
  field_simp

theorem toR_law (ch : Chan π h) (h0 : 0 < p) (hp : p < 1) {a : ℝ} (ha : 0 < a) : ((ar π h h1 h2 p E n a).prod (be E n)).map (toR h h1 p) = rl (nv π h p) E n := by
  have := T.nu_prob hp h0 ch
  have pa : IsProbabilityMeasure ((stdGaussian E).map fun x => a • x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have m3 := T.tr3_meas hp
  have e1 : ((stdGaussian E).map fun x => a • x).map dr = sphU E := by
    rw [Measure.map_map dr_meas (by fun_prop), sphU]
    congr 1; funext x; exact dr_smul x ha
  have e2 : (Measure.pi fun _ : Fin n => nu π h h1 h2 p).map (fun x i => tr3 h h1 p (x i)) = Measure.pi fun _ : Fin n => nv π h p := by
    have p3 : IsProbabilityMeasure ((nu π h h1 h2 p).map (tr3 h h1 p)) := Measure.isProbabilityMeasure_map m3.aemeasurable
    rw [← T.nu_nv ch h0 hp]
    exact Measure.pi_map_pi fun _ => m3.aemeasurable
  have m4 : Measurable fun (x : Fin n → S × ℝ) i => tr3 h h1 p (x i) := measurable_pi_lambda _ fun i => m3.comp (by fun_prop)
  have r1 : MeasurePreserving (fun q : Sb S E n => (q.1, q.2.1)) (ar π h h1 h2 p E n a) (((stdGaussian E).map fun x => a • x).prod (Measure.pi fun _ : Fin n => nu π h h1 h2 p)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have r2 : MeasurePreserving (fun q : E × (Fin n → S × ℝ) => (dr q.1, fun i => tr3 h h1 p (q.2 i))) (((stdGaussian E).map fun x => a • x).prod (Measure.pi fun _ : Fin n => nu π h h1 h2 p))
      ((sphU E).prod (Measure.pi fun _ : Fin n => nv π h p)) := by
    have x1 : MeasurePreserving (dr : E → E) ((stdGaussian E).map fun x => a • x) (sphU E) := ⟨dr_meas, e1⟩
    have x2 : MeasurePreserving (fun (x : Fin n → S × ℝ) i => tr3 h h1 p (x i)) (Measure.pi fun _ : Fin n => nu π h h1 h2 p) (Measure.pi fun _ : Fin n => nv π h p) := ⟨m4, e2⟩
    have : IsProbabilityMeasure (nv π h p) := by rw [← T.nu_nv ch h0 hp]; exact Measure.isProbabilityMeasure_map m3.aemeasurable
    exact x1.prod x2
  have pn : IsProbabilityMeasure (nv π h p) := by rw [← T.nu_nv ch h0 hp]; exact Measure.isProbabilityMeasure_map m3.aemeasurable
  have pa' : IsProbabilityMeasure (ar π h h1 h2 p E n a) := by unfold ar; infer_instance
  have ps : IsProbabilityMeasure (sphU E) := by rw [← e1]; exact Measure.isProbabilityMeasure_map dr_meas.aemeasurable
  have r3 := (r2.comp r1).prod (MeasurePreserving.id (be E n))
  have r4 := measurePreserving_prodAssoc (sphU E) (Measure.pi fun _ : Fin n => nv π h p) (be E n)
  exact (r4.comp r3).map_eq
end Smo
end

/-- A sum of independent squares is at least of order `n`. -/
theorem low_sum {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {F : X → ℝ} (mF : Measurable F) (h0 : ¬ ∀ᵐ x ∂ν, F x = 0) :
    ∃ a > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => ν) {x | ∑ i, F (x i) ^ 2 ≤ a * n} ≤ ENNReal.ofReal ε := by
  have mE : Measurable fun x => Real.exp (-F x ^ 2) := by fun_prop
  have b (x) : Real.exp (-F x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (F x)])
  have iE : Integrable (fun x => Real.exp (-F x ^ 2)) ν := Integrable.of_bound mE.aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact b x)
  set r := ∫ x, Real.exp (-F x ^ 2) ∂ν with hr
  have r0 : 0 < r := integral_exp_pos iE
  have r1 : r < 1 := by
    have i1 : 0 ≤ ∫ x, (1 - Real.exp (-F x ^ 2)) ∂ν := integral_nonneg fun x => sub_nonneg.mpr (b x)
    have e1 : ∫ x, (1 - Real.exp (-F x ^ 2)) ∂ν = 1 - r := by rw [integral_sub (integrable_const _) iE]; simp [hr]
    rcases i1.eq_or_lt with h | h
    · exfalso
      refine h0 ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (b x)) ((integrable_const _).sub iE)).mp h.symm] with x hx
      have : Real.exp (-F x ^ 2) = 1 := by have : 1 - Real.exp (-F x ^ 2) = 0 := hx; linarith
      rw [Real.exp_eq_one_iff] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    · linarith
  set a := -Real.log r / 2 with ha
  have a0 : 0 < a := by have := Real.log_neg r0 r1; rw [ha]; linarith
  refine ⟨a, a0, fun ε hε => ?_⟩
  have t : Tendsto (fun n : ℕ => Real.exp (-a) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  filter_upwards [t.eventually (eventually_le_nhds hε)] with n hn
  have mP : Measurable fun x : Fin n → X => ∏ i, ENNReal.ofReal (Real.exp (-F (x i) ^ 2)) := Finset.measurable_fun_prod _ fun i _ => (mE.comp (measurable_pi_apply i)).ennreal_ofReal
  have e2 : ∫⁻ x : Fin n → X, ∏ i, ENNReal.ofReal (Real.exp (-F (x i) ^ 2)) ∂(Measure.pi fun _ : Fin n => ν) = ENNReal.ofReal (r ^ n) := by
    rw [lint_pi (F := fun _ x => ENNReal.ofReal (Real.exp (-F x ^ 2))) fun _ => mE.ennreal_ofReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ofReal_integral_eq_lintegral_ofReal iE (Eventually.of_forall fun x => (Real.exp_pos _).le), ← ENNReal.ofReal_pow r0.le]
  have h1 : ENNReal.ofReal (Real.exp (-(a * n))) * (Measure.pi fun _ : Fin n => ν) {x | ∑ i, F (x i) ^ 2 ≤ a * n} ≤ ENNReal.ofReal (r ^ n) := by
    rw [← e2]
    refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _) (mul_meas_ge_le_lintegral mP _)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by rw [Finset.sum_neg_distrib]; linarith))
  have e3 : r ^ n = Real.exp (-(a * n)) * Real.exp (-a) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log r0, ← Real.exp_nat_mul]
    congr 1; rw [ha]; ring
  rw [e3, ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  have e4 : ENNReal.ofReal (Real.exp (-(a * n))) ≠ 0 := by simpa using Real.exp_pos _
  exact ((ENNReal.mul_le_mul_iff_right e4 ENNReal.ofReal_ne_top).mp h1).trans (ENNReal.ofReal_le_ofReal hn)
end Full
