import Full.Gi2
import Full.Nu2
/-! **Weighted averages of one marked row**, and stability of a comparison between a posterior average and a function of the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {F : S → ℝ → ℝ} {η q r : ℝ}

theorem gm_unc (mF : Measurable (Function.uncurry F)) (q : ℝ) : Measurable fun y : S × ℝ => gm (F y.1) q y.2 := by
  have : StronglyMeasurable fun z : (S × ℝ) × ℝ => F z.1.1 (z.1.2 + √(1 - q) * z.2) :=
    (mF.comp (by fun_prop : Measurable fun z : (S × ℝ) × ℝ => (z.1.1, z.1.2 + √(1 - q) * z.2))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem gm_abs {f : ℝ → ℝ} (mf : Measurable f) (hf : Integrable f g1) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ∫ b, |gm f q (√q * b)| ∂g1 ≤ ∫ x, |f x| ∂g1 := by
  have a := mix_mp h0 h1
  have k : Integrable (fun p : ℝ × ℝ => |f (√q * p.1 + √(1 - q) * p.2)|) (g1.prod g1) := a.integrable_comp_of_integrable hf.abs
  refine (integral_mono (gmq_int hf h0 h1).abs k.integral_prod_left fun b => abs_integral_le_integral_abs).trans (le_of_eq ?_)
  rw [← integral_prod _ k]; exact (mpint a mf.abs).2

variable [Fintype S] [MeasurableSingletonClass S] [IsProbabilityMeasure π]

/-- Integrals over a mark and a further variable. -/
theorem fin_prod {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {G : S × X → ℝ} (mG : Measurable G) (iG : ∀ m, Integrable (fun x => G (m, x)) μ) {c : ℝ} (hc : ∀ m, ∫ x, G (m, x) ∂μ ≤ c) :
    Integrable G (π.prod μ) ∧ ∫ y, G y ∂(π.prod μ) ≤ c := by
  have i : Integrable G (π.prod μ) := (integrable_prod_iff mG.aestronglyMeasurable).mpr ⟨Eventually.of_forall iG, Integrable.of_finite⟩
  refine ⟨i, ?_⟩
  rw [integral_prod _ i]
  exact (integral_mono i.integral_prod_left (integrable_const c) hc).trans (by simp)

/-- **Weighted averages of one marked row.** -/
theorem wgS (mF : Measurable (Function.uncurry F)) (iF : ∀ m, Integrable (F m) g1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (σ : Measure E), Sph σ → ∀ w : E → ℝ, Measurable w → (∀ v, |w v| ≤ 1) →
      Integrable (fun y : S × E => ∫ v, w v * F y.1 ⟪y.2, v⟫ ∂σ - (∫ v, w v ∂σ) * gm (F y.1) (‖mn σ‖ ^ 2) ⟪y.2, mn σ⟫) (π.prod (stdGaussian E)) ∧
      ∫ y : S × E, |∫ v, w v * F y.1 ⟪y.2, v⟫ ∂σ - (∫ v, w v ∂σ) * gm (F y.1) (‖mn σ‖ ^ 2) ⟪y.2, mn σ⟫| ∂(π.prod (stdGaussian E)) ≤ η + A * dv σ (‖mn σ‖ ^ 2) := by
  have mF1 (m : S) : Measurable (F m) := mF.comp measurable_prodMk_left
  choose A A0 hA using fun m => wgap1 (mF1 m) (iF m) hη
  refine ⟨∑ m, A m, Finset.sum_nonneg fun m _ => A0 m, fun E _ _ _ _ _ σ hσ w mw bw => ?_⟩
  have := hσ.prob
  have mU : Measurable fun y : S × E => ∫ v, w v * F y.1 ⟪y.2, v⟫ ∂σ - (∫ v, w v ∂σ) * gm (F y.1) (‖mn σ‖ ^ 2) ⟪y.2, mn σ⟫ := by
    have s1 : StronglyMeasurable fun p : (S × E) × E => w p.2 * F p.1.1 ⟪p.1.2, p.2⟫ :=
      ((mw.comp measurable_snd).mul (mF.comp (by fun_prop : Measurable fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫)))).stronglyMeasurable
    exact s1.integral_prod_right'.measurable.sub (measurable_const.mul ((gm_unc mF _).comp (by fun_prop : Measurable fun y : S × E => (y.1, ⟪y.2, mn σ⟫))))
  have d0 := dv_nonneg σ (‖mn σ‖ ^ 2)
  have a := fin_prod (π := π) mU.abs (fun m => (hA m E σ hσ w mw bw).1.abs) (c := η + (∑ m, A m) * dv σ (‖mn σ‖ ^ 2)) fun m => by
    refine (hA m E σ hσ w mw bw).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ d0))
    exact Finset.single_le_sum (f := A) (fun m _ => A0 m) (Finset.mem_univ m)
  exact ⟨(integrable_norm_iff mU.aestronglyMeasurable).mp a.1, a.2⟩

/-- Continuity in the variance. -/
theorem gqS (mF : Measurable (Function.uncurry F)) (iF : ∀ m, Integrable (F m) g1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧ ∀ q r : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
    ∫ y : S × ℝ, |gm (F y.1) q (√q * y.2) - gm (F y.1) r (√r * y.2)| ∂(π.prod g1) ≤ η + A * |q - r| := by
  have mF1 (m : S) : Measurable (F m) := mF.comp measurable_prodMk_left
  choose A A0 hA using fun m => gmq (mF1 m) (iF m) hη
  refine ⟨∑ m, A m, Finset.sum_nonneg fun m _ => A0 m, fun q r q0 q1 r0 r1 => ?_⟩
  have mg (q : ℝ) : Measurable fun y : S × ℝ => gm (F y.1) q (√q * y.2) := (gm_unc mF q).comp (by fun_prop : Measurable fun y : S × ℝ => (y.1, √q * y.2))
  refine (fin_prod (π := π) ((mg q).sub (mg r)).abs (fun m => (int_sub (gmq_int (iF m) q0 q1) (gmq_int (iF m) r0 r1)).abs) fun m => ?_).2
  refine (hA m q r q0 q1 r0 r1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  exact Finset.single_le_sum (f := A) (fun m _ => A0 m) (Finset.mem_univ m)

theorem gmS_int (mF : Measurable (Function.uncurry F)) (iF : ∀ m, Integrable (F m) g1) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Integrable (fun y : S × ℝ => gm (F y.1) q (√q * y.2)) (π.prod g1) ∧
    ∫ y : S × ℝ, |gm (F y.1) q (√q * y.2)| ∂(π.prod g1) ≤ ∑ m, ∫ x, |F m x| ∂g1 := by
  have mF1 (m : S) : Measurable (F m) := mF.comp measurable_prodMk_left
  have mg : Measurable fun y : S × ℝ => gm (F y.1) q (√q * y.2) := (gm_unc mF q).comp (by fun_prop : Measurable fun y : S × ℝ => (y.1, √q * y.2))
  have a := fin_prod (π := π) mg.abs (fun m => (gmq_int (iF m) h0 h1).abs) (c := ∑ m, ∫ x, |F m x| ∂g1) fun m =>
    (gm_abs (mF1 m) (iF m) h0 h1).trans (Finset.single_le_sum (f := fun m => ∫ x, |F m x| ∂g1) (fun m _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ m))
  exact ⟨(integrable_norm_iff mg.aestronglyMeasurable).mp a.1, a.2⟩

omit [Fintype S] [MeasurableSingletonClass S] in
/-- Law of the mark and of the product with a fixed vector. -/
theorem mk_mp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : E) {Φ : S × ℝ → ℝ} (mΦ : Measurable Φ) :
    (Integrable (fun y : S × E => Φ (y.1, ⟪y.2, m⟫)) (π.prod (stdGaussian E)) ↔ Integrable (fun y : S × ℝ => Φ (y.1, ‖m‖ * y.2)) (π.prod g1)) ∧
      ∫ y : S × E, Φ (y.1, ⟪y.2, m⟫) ∂(π.prod (stdGaussian E)) = ∫ y : S × ℝ, Φ (y.1, ‖m‖ * y.2) ∂(π.prod g1) := by
  have m0 : Measurable fun x : E => ⟪x, m⟫ := by fun_prop
  have m1 : Measurable fun b : ℝ => ‖m‖ * b := by fun_prop
  have c := Measure.map_prod_map π (stdGaussian E) (f := id) (g := fun x => ⟪x, m⟫) measurable_id m0
  have c' := Measure.map_prod_map π g1 (f := id) (g := fun b => ‖m‖ * b) measurable_id m1
  rw [in_law' m, c'] at c
  have k0 : Measurable (Prod.map (id : S → S) fun x : E => ⟪x, m⟫) := measurable_id.prodMap m0
  have k1 : Measurable (Prod.map (id : S → S) fun b : ℝ => ‖m‖ * b) := measurable_id.prodMap m1
  constructor
  · have a := integrable_map_measure (μ := π.prod (stdGaussian E)) mΦ.aestronglyMeasurable k0.aemeasurable
    have b := integrable_map_measure (μ := π.prod g1) mΦ.aestronglyMeasurable k1.aemeasurable
    rw [c] at b
    exact a.symm.trans b
  · have a := integral_map (μ := π.prod (stdGaussian E)) k0.aemeasurable mΦ.aestronglyMeasurable
    have b := integral_map (μ := π.prod g1) k1.aemeasurable mΦ.aestronglyMeasurable
    rw [c] at b
    exact a.symm.trans b

/-- Stability of the comparison of `a / c` with a function of `t / c`. -/
theorem nf_stab {H : ℝ → ℝ} {K A R a c t a' c' t' : ℝ} (bH : ∀ y, |H y| ≤ K) (mH : ∀ y y', |H y - H y'| ≤ η + A * |y - y'|) (hA : 0 ≤ A) (hη : 0 ≤ η) (hR : 0 < R) (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    |a - c * H (t / c)| ≤ |a' - c' * H (t' / c')| + (|a - a'| + (3 * K + A * R + η) * |c - c'| + A * |t - t'| + η * c' + 2 * K / R * |t'|) := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (bH 0)
  have P : |c * H (t / c) - c' * H (t' / c')| ≤ (3 * K + A * R + η) * |c - c'| + A * |t - t'| + η * c' + 2 * K / R * |t'| := by
    have n1 : 0 ≤ (A * R + η) * |c - c'| := by positivity
    have n2 : 0 ≤ A * |t - t'| := by positivity
    have n3 : 0 ≤ 2 * K / R * |t'| := by positivity
    have n4 : 0 ≤ η * c' := by positivity
    have n5 : 0 ≤ K * |c - c'| := by positivity
    have e : c * H (t / c) - c' * H (t' / c') = (c - c') * H (t' / c') + c * (H (t / c) - H (t' / c')) := by ring
    have a1 : |(c - c') * H (t' / c')| ≤ K * |c - c'| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (bH _) (abs_nonneg _)
    have hd : |H (t / c) - H (t' / c')| ≤ 2 * K := (abs_sub _ _).trans (by linarith [bH (t / c), bH (t' / c')])
    have a3 : c ≤ c' + |c - c'| := by linarith [le_abs_self (c - c')]
    suffices |c * (H (t / c) - H (t' / c'))| ≤ (2 * K + A * R + η) * |c - c'| + A * |t - t'| + η * c' + 2 * K / R * |t'| by
      rw [e]; refine (abs_add_le _ _).trans ?_; linarith
    rw [abs_mul, abs_of_nonneg hc]
    by_cases h1 : R * c' < |t'|
    · have b1 : c * |H (t / c) - H (t' / c')| ≤ (c' + |c - c'|) * (2 * K) := mul_le_mul a3 hd (abs_nonneg _) (by positivity)
      have b2 : 2 * K * c' ≤ 2 * K / R * |t'| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]; nlinarith
      nlinarith
    · rw [not_lt] at h1
      rcases hc'.eq_or_lt with h2 | h2
      · have b1 : c * |H (t / c) - H (t' / c')| ≤ (c' + |c - c'|) * (2 * K) := mul_le_mul a3 hd (abs_nonneg _) (by positivity)
        rw [← h2] at b1 ⊢
        rw [← h2] at n1 n5
        nlinarith
      · rcases hc.eq_or_lt with h3 | h3
        · rw [← h3, zero_mul]; positivity
        · have b1 := mul_le_mul_of_nonneg_left (mH (t / c) (t' / c')) hc
          have e2 : c * |t / c - t' / c'| = |(t - t') + t' / c' * (c' - c)| := by
            rw [← abs_of_pos h3, ← abs_mul, abs_of_pos h3]; congr 1; field_simp; ring
          have b3 : |t' / c' * (c' - c)| ≤ R * |c - c'| := by
            rw [abs_mul, abs_sub_comm c' c]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            rw [abs_div, abs_of_pos h2, div_le_iff₀ h2]; exact h1
          have b4 : A * (c * |t / c - t' / c'|) ≤ A * (|t - t'| + R * |c - c'|) := mul_le_mul_of_nonneg_left (by rw [e2]; exact (abs_add_le _ _).trans (add_le_add le_rfl b3)) hA
          have b5 : η * c ≤ η * (c' + |c - c'|) := mul_le_mul_of_nonneg_left a3 hη
          nlinarith
  have e : a - c * H (t / c) = (a' - c' * H (t' / c')) + ((a - a') - (c * H (t / c) - c' * H (t' / c'))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans ?_))
  linarith

/-- The same after integration. -/
theorem nf_int {X : Type} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ → ℝ} {K A R T : ℝ} {a c t a' c' t' : X → ℝ} (bH : ∀ x y, |H x y| ≤ K) (mH : ∀ x y y', |H x y - H x y'| ≤ η + A * |y - y'|)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hη : 0 ≤ η) (hR : 0 < R) (hc : ∀ x, 0 ≤ c x) (hc' : ∀ x, 0 ≤ c' x) (ia : Integrable (fun x => a x - a' x) μ) (ic : Integrable (fun x => c x - c' x) μ) (it : Integrable (fun x => t x - t' x) μ)
    (jc : Integrable c' μ) (jc1 : ∫ x, c' x ∂μ ≤ 1) (jt : Integrable t' μ) (jt1 : ∫ x, |t' x| ∂μ ≤ T) (jN : Integrable (fun x => |a' x - c' x * H x (t' x / c' x)|) μ) :
    ∫ x, |a x - c x * H x (t x / c x)| ∂μ ≤ ∫ x, |a' x - c' x * H x (t' x / c' x)| ∂μ +
      (∫ x, |a x - a' x| ∂μ + (3 * K + A * R + η) * ∫ x, |c x - c' x| ∂μ + A * ∫ x, |t x - t' x| ∂μ + η + 2 * K / R * T) := by
  have i1 := ia.abs
  have i2 := ic.abs.const_mul (3 * K + A * R + η)
  have i3 := it.abs.const_mul A
  have i4 := jc.const_mul η
  have i5 := jt.abs.const_mul (2 * K / R)
  have b := integral_mono_of_nonneg (μ := μ) (Eventually.of_forall fun x => abs_nonneg (a x - c x * H x (t x / c x))) (jN.fun_add ((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5))
    (Eventually.of_forall fun x => nf_stab (a' := a' x) (c' := c' x) (t' := t' x) (bH x) (mH x) hA hη hR (hc x) (hc' x))
  rw [integral_add jN (((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5)), integral_add (((i1.fun_add i2).fun_add i3).fun_add i4) i5, integral_add ((i1.fun_add i2).fun_add i3) i4,
    integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at b
  have c1 := mul_le_mul_of_nonneg_left jc1 hη
  have c2 := mul_le_mul_of_nonneg_left jt1 (by positivity : 0 ≤ 2 * K / R)
  linarith
end Full
