import Full.T2
import Mathlib.Probability.Kernel.Composition.Prod
/-! Transport inequalities for product laws. The coupling is given by a kernel that depends measurably on a parameter. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Relative entropy of the density `f`. -/
def Ent {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂μ

/-- **Transport inequality with a parameter.** For every measurable family of probability densities with respect to `μ` there is a kernel that
couples each member with `μ`, at a cost of at most `C` times the relative entropy plus `δ`. -/
def TC {X : Type} [MeasurableSpace X] (μ : Measure X) (c : X → X → ℝ≥0∞) (C δ : ℝ≥0∞) : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (f : A → X → ℝ), Measurable (Function.uncurry f) → (∀ a x, 0 ≤ f a x) →
    (∀ a, ∫⁻ x, ENNReal.ofReal (f a x) ∂μ = 1) → ∃ K : Kernel (A × X) X, IsMarkovKernel K ∧
      (∀ a (G : X → ℝ≥0∞), Measurable G → ∫⁻ x, ENNReal.ofReal (f a x) * ∫⁻ y, G y ∂(K (a, x)) ∂μ = ∫⁻ y, G y ∂μ) ∧
      ∀ a, ∫⁻ x, ENNReal.ofReal (f a x) * ∫⁻ y, c x y ∂(K (a, x)) ∂μ ≤ C * Ent μ (f a) + δ

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem ent_scale [IsProbabilityMeasure μ] {g : X → ℝ} (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x) (g1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = 1)
    {z : ℝ} (hz : 0 ≤ z) : ENNReal.ofReal (klFun z) + ENNReal.ofReal z * Ent μ g ≤ ∫⁻ x, ENNReal.ofReal (klFun (z * g x)) ∂μ := by
  rcases hz.eq_or_lt with rfl | h0
  · simp
  have mk := measurable_klFun
  have ig : Integrable g μ := ⟨mg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall g0), g1]; exact ENNReal.one_lt_top⟩
  have g1' : ∫ x, g x ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall g0) mg.aestronglyMeasurable, g1, ENNReal.toReal_one]
  by_cases ht : ∫⁻ x, ENNReal.ofReal (klFun (z * g x)) ∂μ = ⊤
  · rw [ht]; exact le_top
  have n1 (x : X) : 0 ≤ klFun (z * g x) := klFun_nonneg (mul_nonneg hz (g0 x))
  have i1 : Integrable (fun x => klFun (z * g x)) μ := ⟨(mk.comp (mg.const_mul z)).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall n1)]; exact lt_of_le_of_ne le_top ht⟩
  have i3 : Integrable (fun x => klFun z * g x + (z - 1) * (g x - 1)) μ := (ig.const_mul _).fun_add ((int_sub ig (integrable_const 1)).const_mul _)
  have i2 : Integrable (fun x => klFun (g x)) μ := by
    refine ((i1.sub i3).const_mul z⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [kl_mul' hz (g0 x)]; field_simp; ring
  have e2 : Ent μ g = ENNReal.ofReal (∫ x, klFun (g x) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun x => klFun_nonneg (g0 x))).symm
  rw [e2, ← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall n1), ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_add (klFun_nonneg hz)
    (mul_nonneg hz (integral_nonneg fun x => klFun_nonneg (g0 x)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e3 : ∫ x, klFun (z * g x) ∂μ = ∫ x, (z * klFun (g x) + (klFun z * g x + (z - 1) * (g x - 1))) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [kl_mul' hz (g0 x)]; ring)
  rw [e3, integral_add (i2.const_mul z) i3, integral_const_mul, integral_add (ig.const_mul _) ((int_sub ig (integrable_const 1)).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub ig (integrable_const 1), g1']
  simp; ring

/-- The two factors of a density on a product. -/
theorem split [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Type} [MeasurableSpace A] {f : A → X × Y → ℝ}
    (mf : Measurable (Function.uncurry f)) (f0 : ∀ a p, 0 ≤ f a p) (f1 : ∀ a, ∫⁻ p, ENNReal.ofReal (f a p) ∂(μ.prod ν) = 1) :
    ∃ (g : A → X → ℝ) (k : A × X → Y → ℝ), Measurable (Function.uncurry g) ∧ (∀ a x, 0 ≤ g a x) ∧ (∀ a, ∫⁻ x, ENNReal.ofReal (g a x) ∂μ = 1) ∧
      Measurable (Function.uncurry k) ∧ (∀ a x, 0 ≤ k a x) ∧ (∀ a, ∫⁻ x, ENNReal.ofReal (k a x) ∂ν = 1) ∧
      ∀ a, ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f a (x, y) = g a x * k (a, x) y := by
  classical
  set L : A × X → ℝ≥0∞ := fun p => ∫⁻ y, ENNReal.ofReal (f p.1 (p.2, y)) ∂ν with hL
  have mf' : Measurable fun q : (A × X) × Y => f q.1.1 (q.1.2, q.2) :=
    mf.comp (by fun_prop : Measurable fun q : (A × X) × Y => (q.1.1, (q.1.2, q.2)))
  have mL : Measurable L := mf'.ennreal_ofReal.lintegral_prod_right'
  have mfa (a : A) : Measurable fun p : X × Y => ENNReal.ofReal (f a p) := (mf.comp measurable_prodMk_left).ennreal_ofReal
  have L1 (a : A) : ∫⁻ x, L (a, x) ∂μ = 1 := by
    rw [← f1 a, lintegral_prod _ (mfa a).aemeasurable]
  have Lf (a : A) : ∀ᵐ x ∂μ, L (a, x) < ⊤ := ae_lt_top (mL.comp measurable_prodMk_left) (by rw [L1]; exact ENNReal.one_ne_top)
  set G : Set (A × X) := {p | 0 < L p ∧ L p < ⊤} with hG
  have mG : MeasurableSet G := (measurableSet_lt measurable_const mL).inter (measurableSet_lt mL measurable_const)
  refine ⟨fun a x => (L (a, x)).toReal, fun p y => if p ∈ G then f p.1 (p.2, y) / (L p).toReal else 1, mL.ennreal_toReal, fun _ _ => ENNReal.toReal_nonneg,
    fun a => ?_, ?_, fun p y => ?_, fun p => ?_, fun a => ?_⟩
  · rw [← L1 a]; exact lintegral_congr_ae ((Lf a).mono fun x hx => ENNReal.ofReal_toReal hx.ne)
  · exact Measurable.ite (mG.preimage measurable_fst) (mf'.div (mL.ennreal_toReal.comp measurable_fst)) measurable_const
  · beta_reduce
    by_cases h : p ∈ G
    · rw [if_pos h]; exact div_nonneg (f0 _ _) ENNReal.toReal_nonneg
    · rw [if_neg h]; exact zero_le_one
  · by_cases h : p ∈ G
    · have h0 : 0 < (L p).toReal := ENNReal.toReal_pos h.1.ne' h.2.ne
      simp only [h, if_true]
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (f0 _ _)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_toReal h.2.ne]
      exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne
    · simp [h]
  · filter_upwards [Lf a] with x hx
    rcases eq_or_ne (L (a, x)) 0 with h0 | h0
    · have := (lintegral_eq_zero_iff ((mfa a).comp measurable_prodMk_left)).mp h0
      refine this.mono fun y hy => ?_
      have h1 : f a (x, y) ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
      have h2 : (L (a, x)).toReal = 0 := by rw [h0, ENNReal.toReal_zero]
      rw [h2, zero_mul]; exact le_antisymm h1 (f0 _ _)
    · refine Eventually.of_forall fun y => ?_
      have h : (a, x) ∈ G := ⟨pos_iff_ne_zero.mpr h0, hx⟩
      have h2 : 0 < (L (a, x)).toReal := ENNReal.toReal_pos h0 hx.ne
      simp only [h, if_true]
      rw [mul_div_cancel₀ _ h2.ne']

/-- **Products.** The second coordinate is coupled given the first one. -/
theorem TC.prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : X → X → ℝ≥0∞} {c' : Y → Y → ℝ≥0∞} {C δ δ' : ℝ≥0∞}
    (h : TC μ c C δ) (h' : TC ν c' C δ') (mc : Measurable (Function.uncurry c)) (mc' : Measurable (Function.uncurry c')) :
    TC (μ.prod ν) (fun p q => c p.1 q.1 + c' p.2 q.2) C (δ + δ') := by
  intro A _ f mf f0 f1
  obtain ⟨g, k, mg, g0, g1, mk, k0, k1, hfg⟩ := split mf f0 f1
  obtain ⟨K, hK, K1, K2⟩ := h A g mg g0 g1
  obtain ⟨K', hK', K1', K2'⟩ := h' (A × X) k mk k0 k1
  let Q : Kernel (A × (X × Y)) (X × Y) := (K.comap (fun p : A × (X × Y) => (p.1, p.2.1)) (by fun_prop)) ×ₖ
    (K'.comap (fun p : A × (X × Y) => ((p.1, p.2.1), p.2.2)) (by fun_prop))
  have Qe (a : A) (x : X) (y : Y) : Q (a, (x, y)) = (K (a, x)).prod (K' ((a, x), y)) := by
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  have me (a : A) : Measurable fun p : X × Y => ENNReal.ofReal (f a p) := (mf.comp measurable_prodMk_left).ennreal_ofReal
  have ma (a : A) : Measurable fun p : X × Y => (a, p) := measurable_prodMk_left
  -- integrals against the density in the two steps
  have two (a : A) (F : X × Y → ℝ≥0∞) (mF : Measurable F) : ∫⁻ p, ENNReal.ofReal (f a p) * F p ∂(μ.prod ν) =
      ∫⁻ x, ENNReal.ofReal (g a x) * ∫⁻ y, ENNReal.ofReal (k (a, x) y) * F (x, y) ∂ν ∂μ := by
    have mm : Measurable fun p : X × Y => ENNReal.ofReal (f a p) * F p := (me a).mul mF
    rw [lintegral_prod _ mm.aemeasurable]
    refine lintegral_congr_ae ((hfg a).mono fun x hx => ?_)
    simp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hx.mono fun y hy => ?_)
    simp only
    rw [hy, ENNReal.ofReal_mul (g0 a x), mul_assoc]
  refine ⟨Q, inferInstance, fun a G mG => ?_, fun a => ?_⟩
  · have mm : Measurable fun p : X × Y => ∫⁻ q, G q ∂(Q (a, p)) := (mG.lintegral_kernel (κ := Q)).comp (ma a)
    rw [two a _ mm]
    have e1 (x : X) : ∫⁻ y, ENNReal.ofReal (k (a, x) y) * ∫⁻ q, G q ∂(Q (a, (x, y))) ∂ν = ∫⁻ x', ∫⁻ y, G (x', y) ∂ν ∂(K (a, x)) := by
      have m2 : Measurable fun y' : Y => ∫⁻ x', G (x', y') ∂(K (a, x)) := mG.lintegral_prod_left'
      rw [← lintegral_lintegral_swap (by exact (mG.comp measurable_swap).aemeasurable), ← K1' (a, x) _ m2]
      refine lintegral_congr fun y => ?_
      rw [Qe, lintegral_prod_symm _ mG.aemeasurable]
    simp_rw [e1]
    rw [K1 a _ mG.lintegral_prod_right', lintegral_prod _ mG.aemeasurable]
  · have m1 : Measurable fun q : (A × (X × Y)) × (X × Y) => c q.1.2.1 q.2.1 := mc.comp (by fun_prop : Measurable fun q : (A × (X × Y)) × (X × Y) => (q.1.2.1, q.2.1))
    have m2 : Measurable fun q : (A × (X × Y)) × (X × Y) => c' q.1.2.2 q.2.2 := mc'.comp (by fun_prop : Measurable fun q : (A × (X × Y)) × (X × Y) => (q.1.2.2, q.2.2))
    have n1 (x : X) : Measurable (c x) := mc.comp measurable_prodMk_left
    have n2 (y : Y) : Measurable (c' y) := mc'.comp measurable_prodMk_left
    have e (p : X × Y) : ∫⁻ q, (c p.1 q.1 + c' p.2 q.2) ∂(Q (a, p)) = ∫⁻ x', c p.1 x' ∂(K (a, p.1)) + ∫⁻ y', c' p.2 y' ∂(K' ((a, p.1), p.2)) := by
      obtain ⟨x, y⟩ := p
      have m3 : Measurable fun q : X × Y => c x q.1 := (n1 x).comp measurable_fst
      have m4 : Measurable fun q : X × Y => c' y q.2 := (n2 y).comp measurable_snd
      rw [Qe]
      simp only
      rw [lintegral_add_left m3]
      congr 1
      · rw [lintegral_prod _ m3.aemeasurable]; simp
      · rw [lintegral_prod _ m4.aemeasurable]; simp
    simp_rw [e]
    have M1 : Measurable fun p : X × Y => ∫⁻ x', c p.1 x' ∂(K (a, p.1)) := by
      have : Measurable fun q : (A × X) × X => c q.1.2 q.2 := mc.comp (by fun_prop : Measurable fun q : (A × X) × X => (q.1.2, q.2))
      exact (this.lintegral_kernel_prod_right' (κ := K)).comp (by fun_prop : Measurable fun p : X × Y => (a, p.1))
    have M2 : Measurable fun p : X × Y => ∫⁻ y', c' p.2 y' ∂(K' ((a, p.1), p.2)) := by
      have : Measurable fun q : ((A × X) × Y) × Y => c' q.1.2 q.2 := mc'.comp (by fun_prop : Measurable fun q : ((A × X) × Y) × Y => (q.1.2, q.2))
      exact (this.lintegral_kernel_prod_right' (κ := K')).comp (by fun_prop : Measurable fun p : X × Y => ((a, p.1), p.2))
    simp_rw [mul_add]
    have mm : Measurable fun p : X × Y => ENNReal.ofReal (f a p) * ∫⁻ x', c p.1 x' ∂(K (a, p.1)) := (me a).mul M1
    rw [lintegral_add_left mm, two a _ M1, two a _ M2]
    have b1 : ∫⁻ x, ENNReal.ofReal (g a x) * ∫⁻ y, ENNReal.ofReal (k (a, x) y) * ∫⁻ x', c x x' ∂(K (a, x)) ∂ν ∂μ ≤ C * Ent μ (g a) + δ := by
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (K2 a)
      have mm : Measurable fun y => ENNReal.ofReal (k (a, x) y) := (mk.comp measurable_prodMk_left).ennreal_ofReal
      rw [lintegral_mul_const _ mm, k1, one_mul]
    have mE : Measurable fun x => Ent ν (k (a, x)) := by
      have : Measurable fun q : X × Y => ENNReal.ofReal (klFun (k (a, q.1) q.2)) :=
        (measurable_klFun.comp (mk.comp (by fun_prop : Measurable fun q : X × Y => ((a, q.1), q.2)))).ennreal_ofReal
      exact this.lintegral_prod_right'
    have mga : Measurable fun x => ENNReal.ofReal (g a x) := (mg.comp measurable_prodMk_left).ennreal_ofReal
    have b2 : ∫⁻ x, ENNReal.ofReal (g a x) * ∫⁻ y, ENNReal.ofReal (k (a, x) y) * ∫⁻ y', c' y y' ∂(K' ((a, x), y)) ∂ν ∂μ ≤
        C * ∫⁻ x, ENNReal.ofReal (g a x) * Ent ν (k (a, x)) ∂μ + δ' := by
      refine (lintegral_mono fun x => mul_le_mul_right (K2' (a, x)) _).trans (le_of_eq ?_)
      simp_rw [mul_add]
      have mm : Measurable fun x => ENNReal.ofReal (g a x) * Ent ν (k (a, x)) := mga.mul mE
      rw [lintegral_add_right _ (mga.mul_const _), lintegral_mul_const _ mga, g1, one_mul, ← lintegral_const_mul _ mm]
      congr 1
      exact lintegral_congr fun x => by ring
    have b3 : Ent μ (g a) + ∫⁻ x, ENNReal.ofReal (g a x) * Ent ν (k (a, x)) ∂μ ≤ Ent (μ.prod ν) (f a) := by
      have mkl : Measurable fun x => ENNReal.ofReal (klFun (g a x)) := (measurable_klFun.comp (mg.comp measurable_prodMk_left)).ennreal_ofReal
      have mm : Measurable fun p => ENNReal.ofReal (klFun (f a p)) := (measurable_klFun.comp (mf.comp (ma a))).ennreal_ofReal
      rw [Ent, ← lintegral_add_left mkl, Ent, lintegral_prod _ mm.aemeasurable]
      refine lintegral_mono_ae ((hfg a).mono fun x hx => ?_)
      refine (ent_scale (mk.comp measurable_prodMk_left) (k0 _) (k1 (a, x)) (g0 a x)).trans (le_of_eq ?_)
      exact lintegral_congr_ae (hx.mono fun y hy => by simp only [Function.comp, Function.uncurry]; rw [hy])
    refine (add_le_add b1 b2).trans ?_
    calc C * Ent μ (g a) + δ + (C * ∫⁻ x, ENNReal.ofReal (g a x) * Ent ν (k (a, x)) ∂μ + δ')
        = C * (Ent μ (g a) + ∫⁻ x, ENNReal.ofReal (g a x) * Ent ν (k (a, x)) ∂μ) + (δ + δ') := by ring
      _ ≤ _ := by gcongr

/-- Transport inequalities are preserved by measurable equivalences. -/
theorem TC.equiv {c : X → X → ℝ≥0∞} {c' : Y → Y → ℝ≥0∞} {C δ : ℝ≥0∞} (h : TC μ c C δ) (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (mc' : Measurable (Function.uncurry c')) (hc : ∀ x y, c' (e x) (e y) = c x y) : TC ν c' C δ := by
  intro A _ f mf f0 f1
  have pull (G : Y → ℝ≥0∞) : ∫⁻ x, G (e x) ∂μ = ∫⁻ y, G y ∂ν := he.lintegral_comp_emb e.measurableEmbedding G
  obtain ⟨K, hK, K1, K2⟩ := h A (fun a x => f a (e x)) (mf.comp (by fun_prop : Measurable fun p : A × X => (p.1, e p.2))) (fun a x => f0 a (e x))
    fun a => by rw [pull fun y => ENNReal.ofReal (f a y), f1]
  let Q : Kernel (A × Y) Y := (K.comap (fun p : A × Y => (p.1, e.symm p.2)) (by fun_prop)).map e
  have Qe (a : A) (y : Y) : Q (a, y) = (K (a, e.symm y)).map e := by rw [Kernel.map_apply _ e.measurable, Kernel.comap_apply]
  refine ⟨Q, Kernel.IsMarkovKernel.map _ e.measurable, fun a G mG => ?_, fun a => ?_⟩
  · have mm : Measurable fun x => G (e x) := mG.comp e.measurable
    rw [← pull, ← pull, ← K1 a _ mm]
    refine lintegral_congr fun x => ?_
    rw [Qe, lintegral_map mG e.measurable, e.symm_apply_apply]
  · rw [← pull]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) ((K2 a).trans (le_of_eq ?_))
    · have mm : Measurable fun y => c' (e x) y := mc'.comp measurable_prodMk_left
      rw [Qe, lintegral_map mm e.measurable, e.symm_apply_apply]
      simp_rw [hc]
    · rw [Ent, Ent, ← pull]

/-- **Powers.** -/
theorem TC.pi [IsProbabilityMeasure μ] {c : X → X → ℝ≥0∞} {C δ : ℝ≥0∞} (h : TC μ c C δ) (mc : Measurable (Function.uncurry c)) (n : ℕ) :
    TC (Measure.pi fun _ : Fin n => μ) (fun x y => ∑ i, c (x i) (y i)) C (n * δ) := by
  have msum (n : ℕ) : Measurable (Function.uncurry fun x y : Fin n → X => ∑ i, c (x i) (y i)) :=
    Finset.measurable_sum _ fun i _ => mc.comp (by fun_prop : Measurable fun p : (Fin n → X) × (Fin n → X) => (p.1 i, p.2 i))
  induction n with
  | zero =>
    intro A _ f mf _ f1
    refine ⟨Kernel.const _ (Measure.pi fun _ : Fin 0 => μ), inferInstance, fun a G mG => ?_, fun a => ?_⟩
    · simp only [Kernel.const_apply]
      have mm : Measurable fun x => ENNReal.ofReal (f a x) := (mf.comp measurable_prodMk_left).ennreal_ofReal
      rw [lintegral_mul_const _ mm, f1, one_mul]
    · simp
  | succ n ih =>
    have e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have := (h.prod ih mc (msum n)).equiv _ he (msum (n + 1)) fun x y => by
      rw [Fin.sum_univ_succ]; rfl
    refine (by push_cast; ring_nf : δ + (n:ℝ≥0∞) * δ = ((n + 1 : ℕ) : ℝ≥0∞) * δ) ▸ this

end Full
