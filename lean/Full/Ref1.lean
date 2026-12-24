import Full.Cpg
/-! The reference law: independent pairs of marks and conditional means, an independent Gaussian direction and an independent Gaussian matrix. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Law of the mark and the conditional mean of the hidden coordinate in standard units. -/
def nu (π : Measure S) (h h1 h2 : S → ℝ → ℝ) (p : ℝ) : Measure (S × ℝ) := (π.prod g1).withDensity fun q => ENNReal.ofReal (Real.exp (lr h h1 h2 p q.1 (√p * q.2)))

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (hp : p < 1) (h0 : 0 < p)
include T hp h0

theorem lrs_meas : Measurable fun q : S × ℝ => lr h h1 h2 p q.1 (√p * q.2) := by
  obtain ⟨K, L, q⟩ := T.lr_qd hp h0
  exact q.meas.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))

theorem nu_lint (ch : Chan π h) {F : S × ℝ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(nu π h h1 h2 p) =
    ∫⁻ q, ENNReal.ofReal (gm (h q.1) p (√p * q.2)) * F (q.1, (√p)⁻¹ * rg h h1 p q.1 (√p * q.2)) ∂(π.prod g1) := by
  have := ch.prob
  have m1 : Measurable fun q : S × ℝ => ENNReal.ofReal (Real.exp (lr h h1 h2 p q.1 (√p * q.2))) := (Real.measurable_exp.comp (T.lrs_meas hp h0)).ennreal_ofReal
  have m2 : Measurable fun q : S × ℝ => ENNReal.ofReal (Real.exp (lr h h1 h2 p q.1 (√p * q.2))) * F q := m1.mul mF
  have m3 : Measurable fun q : S × ℝ => ENNReal.ofReal (gm (h q.1) p (√p * q.2)) := ((gmm_meas ch.meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))).ennreal_ofReal
  have m4 : Measurable fun q : S × ℝ => F (q.1, (√p)⁻¹ * rg h h1 p q.1 (√p * q.2)) := by
    have m5 := (T.rg_meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
    exact mF.comp (measurable_fst.prodMk (m5.const_mul (√p)⁻¹))
  have m6 : Measurable fun q : S × ℝ => ENNReal.ofReal (gm (h q.1) p (√p * q.2)) * F (q.1, (√p)⁻¹ * rg h h1 p q.1 (√p * q.2)) := m3.mul m4
  rw [nu, lintegral_withDensity_eq_lintegral_mul _ m1 mF, lintegral_prod _ m6.aemeasurable]
  refine (lintegral_prod _ m2.aemeasurable).trans (lintegral_congr fun m => ?_)
  exact T.lr_cv hp h0 m (mF.comp measurable_prodMk_left)

theorem nu_prob (ch : Chan π h) : IsProbabilityMeasure (nu π h h1 h2 p) := by
  have := ch.prob
  have := noisy_prob (h := h) ch p
  have h1 := T.nu_lint hp h0 ch (F := fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at h1
  refine ⟨h1.trans ?_⟩
  have h2 : noisyLaw π h p univ = 1 := measure_univ
  rwa [noisy_eq ch h0.le hp.le, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
end Smo

variable (E) in
/-- Logarithm of the density of a scaled Gaussian vector. -/
def xl (c : ℝ) (x : E) : ℝ := -(Module.finrank ℝ E * Real.log c) + ‖x‖ ^ 2 / 2 - ‖x‖ ^ 2 / (2 * c ^ 2)

theorem xr_eq {c : ℝ} (hc : 0 < c) : (stdGaussian E).map (fun x => c • x) = (stdGaussian E).withDensity fun x => ENNReal.ofReal (Real.exp (xl E c x)) := by
  set e := stdOrthonormalBasis ℝ E
  have h1 := dg_law (e := e) (b := fun _ => c) fun _ => hc
  have e1 : (dg e fun _ => c) = fun x : E => c • x := by
    funext x
    conv_rhs => rw [← e.sum_repr' x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  have e2 (x : E) : ld e (fun _ => c) x = xl E c x := by
    have e3 : ‖x‖ ^ 2 = ∑ k, ⟪e k, x⟫ ^ 2 := (e.sum_sq_inner_right x).symm
    rw [ld, xl, e3, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    simp
  rw [e1] at h1
  simp_rw [e2] at h1
  exact h1

/-- Law of the direction, the pairs and the side observation. -/
def ar (π : Measure S) (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) (c : ℝ) : Measure (Sb S E n) :=
  ((stdGaussian E).map fun x => c • x).prod ((Measure.pi fun _ : Fin n => nu π h h1 h2 p).prod (stdGaussian E))

/-- Logarithm of its density. -/
def la (h h1 h2 : S → ℝ → ℝ) (p c : ℝ) (b : Sb S E n) : ℝ := xl E c b.1 + ∑ i, lr h h1 h2 p (b.2.1 i).1 (√p * (b.2.1 i).2)

theorem Smo.la_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (h0 : 0 < p) (a : ℝ) : Measurable (la h h1 h2 p a : Sb S E n → ℝ) := by
  refine Measurable.add ?_ (Finset.measurable_fun_sum _ fun i _ => ?_)
  · unfold xl; fun_prop
  · exact (T.lrs_meas hp h0).comp (by fun_prop : Measurable fun b : Sb S E n => b.2.1 i)

theorem Smo.ar_eq (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 < p) {a : ℝ} (ha : 0 < a) :
    ar π h h1 h2 p E n a = (al π E n).withDensity fun b => ENNReal.ofReal (Real.exp (la h h1 h2 p a b)) := by
  have := ch.prob
  have := T.nu_prob hp h0 ch
  have m1 : Measurable fun q : S × ℝ => ENNReal.ofReal (Real.exp (lr h h1 h2 p q.1 (√p * q.2))) := (Real.measurable_exp.comp (T.lrs_meas hp h0)).ennreal_ofReal
  have m2 : Measurable fun x : E => ENNReal.ofReal (Real.exp (xl E a x)) := by unfold xl; fun_prop
  have m3 : Measurable fun q : Fin n → S × ℝ => ∏ i, ENNReal.ofReal (Real.exp (lr h h1 h2 p (q i).1 (√p * (q i).2))) := Finset.measurable_fun_prod _ fun i _ => m1.comp (measurable_pi_apply i)
  have k1 : (Measure.pi fun _ : Fin n => nu π h h1 h2 p) = (Measure.pi fun _ : Fin n => π.prod g1).withDensity fun q => ∏ i, ENNReal.ofReal (Real.exp (lr h h1 h2 p (q i).1 (√p * (q i).2))) :=
    (pi_dens' (π.prod g1) (fun _ => m1) fun _ => T.nu_prob hp h0 ch).symm
  have p1 : IsProbabilityMeasure ((Measure.pi fun _ : Fin n => π.prod g1).withDensity fun q => ∏ i, ENNReal.ofReal (Real.exp (lr h h1 h2 p (q i).1 (√p * (q i).2)))) := by rw [← k1]; infer_instance
  have m4 : Measurable fun q : (Fin n → S × ℝ) × E => ∏ i, ENNReal.ofReal (Real.exp (lr h h1 h2 p (q.1 i).1 (√p * (q.1 i).2))) := m3.comp measurable_fst
  rw [ar, xr_eq ha, k1, prod_withDensity_left m3, prod_withDensity m2 m4, al]
  refine withDensity_congr_ae (Eventually.of_forall fun b => ?_)
  show ENNReal.ofReal _ * ∏ i, ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]; rfl

/-- Scores at the auxiliary vector. -/
def kvb (h h1 : S → ℝ → ℝ) (p : ℝ) (b : Sb S E n) (i : Fin n) : ℝ := ks h h1 p (b.2.1 i).1 (‖b.1‖ * (b.2.1 i).2)

theorem Smo.kvb_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (i : Fin n) : Measurable fun b : Sb S E n => kvb h h1 p b i :=
  (T.ks_meas hp).comp (by fun_prop : Measurable fun b : Sb S E n => ((b.2.1 i).1, ‖b.1‖ * (b.2.1 i).2))

/-- The scores are not small. -/
def Gd (h h1 : S → ℝ → ℝ) (p a : ℝ) : Set (Sb S E n) := {b | b.1 ≠ 0 ∧ a ≤ ∑ i, kvb h h1 p b i ^ 2}

theorem Smo.Gd_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (a : ℝ) : MeasurableSet (Gd h h1 p a : Set (Sb S E n)) := by
  refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ => (T.kvb_meas hp i).pow_const 2))
  exact (measurableSet_singleton (0:E)).compl.preimage measurable_fst

/-- Direction of the scores. -/
def hh (h h1 : S → ℝ → ℝ) (p : ℝ) (b : Sb S E n) (i : Fin n) : ℝ := (√(∑ i, kvb h h1 p b i ^ 2))⁻¹ * kvb h h1 p b i

theorem Smo.hh_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (i : Fin n) : Measurable fun b : Sb S E n => hh h h1 p b i :=
  (Finset.measurable_fun_sum _ fun i _ => (T.kvb_meas hp i).pow_const 2).sqrt.inv.mul (T.kvb_meas hp i)

theorem hh_one {a : ℝ} (ha : 0 < a) {b : Sb S E n} (hb : b ∈ Gd h h1 p a) : ∑ i, hh h h1 p b i ^ 2 = 1 := by
  have : 0 < ∑ i, kvb h h1 p b i ^ 2 := ha.trans_le hb.2
  simp_rw [hh, mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt this.le, inv_mul_cancel₀ this.ne']

open Classical in
/-- The matrix with the combination of rows along the scores scaled by `σ`. -/
def Tb (h h1 : S → ℝ → ℝ) (p a σ : ℝ) (q : Sb S E n × (Fin n → E)) : Sb S E n × (Fin n → E) := (q.1, if q.1 ∈ Gd h h1 p a then Th σ (dr q.1.1) (hh h h1 p q.1) q.2 else q.2)

open Classical in
/-- Logarithm of the density of the image of the reference law. -/
def Lb (h h1 h2 : S → ℝ → ℝ) (p c a σ : ℝ) (q : Sb S E n × (Fin n → E)) : ℝ :=
  la h h1 h2 p c q.1 + if q.1 ∈ Gd h h1 p a then lt E σ (gv (dr q.1.1) (hh h h1 p q.1) q.2) else 0

theorem Smo.gvb_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) : Measurable fun q : Sb S E n × (Fin n → E) => gv (dr q.1.1) (hh h h1 p q.1) q.2 := by
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => dr q.1.1 := dr_meas.comp (by fun_prop)
  have m2 : Measurable fun q : Sb S E n × (Fin n → E) => ∑ i, hh h h1 p q.1 i • q.2 i := Finset.measurable_fun_sum _ fun i _ => ((T.hh_meas hp i).comp measurable_fst).smul (by fun_prop)
  exact m2.sub ((m2.inner m1).smul m1)

theorem Smo.Tb_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (a σ : ℝ) : Measurable (Tb h h1 p a σ : Sb S E n × (Fin n → E) → _) := by
  classical
  refine measurable_fst.prodMk (Measurable.ite ((T.Gd_meas hp a).preimage measurable_fst) (measurable_pi_lambda _ fun i => ?_) measurable_snd)
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => (1 - σ) * hh h h1 p q.1 i := ((T.hh_meas hp i).comp measurable_fst).const_mul _
  exact (by fun_prop : Measurable fun q : Sb S E n × (Fin n → E) => q.2 i).sub (m1.smul (T.gvb_meas hp))

theorem Smo.Lb_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (h0 : 0 < p) (a' a σ : ℝ) : Measurable (Lb h h1 h2 p a' a σ : Sb S E n × (Fin n → E) → ℝ) := by
  classical
  refine ((T.la_meas hp h0 a').comp measurable_fst).add (Measurable.ite ((T.Gd_meas hp a).preimage measurable_fst) ?_ measurable_const)
  have m1 := T.gvb_meas (E := E) (n := n) hp
  exact measurable_const.sub ((m1.norm.pow_const 2).const_mul _)

/-- **Density of the image of the reference law.** -/
theorem Smo.Tb_law (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 < p) {a' a σ : ℝ} (ha' : 0 < a') (ha : 0 < a) (hσ : 0 < σ) :
    ((ar π h h1 h2 p E n a').prod (be E n)).map (Tb h h1 p a σ) = ((al π E n).prod (be E n)).withDensity fun q => ENNReal.ofReal (Real.exp (Lb h h1 h2 p a' a σ q)) := by
  classical
  have := ch.prob
  have mT := T.Tb_meas (E := E) (n := n) hp a σ
  have mL : Measurable fun q : Sb S E n × (Fin n → E) => ENNReal.ofReal (Real.exp (Lb h h1 h2 p a' a σ q)) := (Real.measurable_exp.comp (T.Lb_meas hp h0 a' a σ)).ennreal_ofReal
  have ml : Measurable fun b : Sb S E n => ENNReal.ofReal (Real.exp (la h h1 h2 p a' b)) := (Real.measurable_exp.comp (T.la_meas hp h0 a')).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => F (Tb h h1 p a σ q) := mF.comp mT
  have m2 : Measurable fun q : Sb S E n × (Fin n → E) => ENNReal.ofReal (Real.exp (Lb h h1 h2 p a' a σ q)) * F q := mL.mul mF
  rw [lintegral_map mF mT, lintegral_withDensity_eq_lintegral_mul _ mL mF, lintegral_prod _ m1.aemeasurable, T.ar_eq ch hp h0 ha', lintegral_withDensity_eq_lintegral_mul _ ml m1.lintegral_prod_right']
  refine (lintegral_congr fun b => ?_).trans (lintegral_prod _ m2.aemeasurable).symm
  have m3 : Measurable fun w => F (b, w) := mF.comp measurable_prodMk_left
  show _ * ∫⁻ w, F (Tb h h1 p a σ (b, w)) ∂(be E n) = _
  by_cases hb : b ∈ Gd h h1 p a
  · have hu := dr_norm hb.1
    have law := Th_law (E := E) hu (hh_one ha hb) hσ
    have m4 : Measurable (Th σ (dr b.1) (hh h h1 p b) : (Fin n → E) → Fin n → E) := by
      refine measurable_pi_lambda _ fun i => ?_
      unfold Th gv; fun_prop
    have m5 : Measurable fun w : Fin n → E => ENNReal.ofReal (Real.exp (lt E σ (gv (dr b.1) (hh h h1 p b) w))) := by unfold lt gv; fun_prop
    have e1 (w : Fin n → E) : Tb h h1 p a σ (b, w) = (b, Th σ (dr b.1) (hh h h1 p b) w) := by simp only [Tb, if_pos hb]
    simp_rw [e1]
    have e2 : ∫⁻ w, F (b, Th σ (dr b.1) (hh h h1 p b) w) ∂(be E n) = ∫⁻ w, ENNReal.ofReal (Real.exp (lt E σ (gv (dr b.1) (hh h h1 p b) w))) * F (b, w) ∂(be E n) := by
      rw [← lintegral_map (f := fun w => F (b, w)) m3 m4, law, lintegral_withDensity_eq_lintegral_mul _ m5 m3]; rfl
    have m6 : Measurable fun w : Fin n → E => ENNReal.ofReal (Real.exp (lt E σ (gv (dr b.1) (hh h h1 p b) w))) * F (b, w) := m5.mul m3
    rw [e2, ← lintegral_const_mul _ m6]
    refine lintegral_congr fun w => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp only [Lb, if_pos hb]
  · have e1 (w : Fin n → E) : Tb h h1 p a σ (b, w) = (b, w) := by simp only [Tb, if_neg hb]
    simp_rw [e1]
    rw [← lintegral_const_mul _ m3]
    refine lintegral_congr fun w => ?_
    simp only [Lb, if_neg hb, add_zero]
end Full
