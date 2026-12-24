import Full.Trans
/-! The transport inequality for the Gaussian law on the line, for all densities and with a parameter. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The transition density of `√(1 - s) x + √s Z` with respect to the Gaussian law. -/
def mk (s y x : ℝ) : ℝ := (√s)⁻¹ * Real.exp (y ^ 2 / 2 - (√(1 - s) * x - y) ^ 2 / (2 * s))

variable {s : ℝ}

theorem mk_pos (hs : 0 < s) (y x : ℝ) : 0 < mk s y x := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs)) (Real.exp_pos _)

theorem mk_le (hs : 0 < s) (y x : ℝ) : mk s y x ≤ (√s)⁻¹ * Real.exp (y ^ 2 / 2) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have : 0 ≤ (√(1 - s) * x - y) ^ 2 / (2 * s) := by positivity
  linarith

theorem mk_cont : Continuous fun p : ℝ × ℝ => mk s p.1 p.2 := by unfold mk; fun_prop

theorem mk_symm (hs : 0 < s) (h1 : s ≤ 1) (y x : ℝ) : mk s y x = mk s x y := by
  unfold mk; congr 2
  have := Real.sq_sqrt (sub_nonneg.mpr h1)
  have h : ∀ y x : ℝ, y ^ 2 / 2 - (√(1 - s) * x - y) ^ 2 / (2 * s) = (√(1 - s) * x * y - (1 - s) * (x ^ 2 + y ^ 2) / 2) / s := by
    intro y x
    have e : (√(1 - s) * x - y) ^ 2 = (1 - s) * x ^ 2 - 2 * (√(1 - s) * x * y) + y ^ 2 := by linear_combination x ^ 2 * this
    rw [e]; field_simp; ring
  rw [h, h]; ring

theorem mk_ph (hs : 0 < s) (y x : ℝ) : ph y * mk s y x = gaussianPDFReal (√(1 - s) * x) s.toNNReal y := by
  rw [ph_eq, mk, gaussianPDFReal_def]
  have e : √(2 * Real.pi * s) = √(2 * Real.pi) * √s := Real.sqrt_mul (by positivity) _
  simp only [Real.coe_toNNReal _ hs.le]
  rw [e, mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  have : (√(1 - s) * x - y) ^ 2 = (y - √(1 - s) * x) ^ 2 := by ring
  rw [this]; ring

/-- One step of the transition. -/
theorem mk_law (hs : 0 < s) (x : ℝ) {G : ℝ → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G (√(1 - s) * x + √s * z) ∂g1 = ∫⁻ y, ENNReal.ofReal (mk s y x) * G y ∂g1 := by
  have h1 : g1.map (fun z => √(1 - s) * x + √s * z) = gaussianReal (√(1 - s) * x) s.toNNReal := by
    have e : (fun z => √(1 - s) * x + √s * z) = (fun z => √(1 - s) * x + z) ∘ fun z => √s * z := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), g1, gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hs.le, Real.coe_toNNReal _ hs.le]
  have mm : Measurable fun y => mk s y x := (mk_cont.comp (by fun_prop : Continuous fun y : ℝ => (y, x))).measurable
  have hv : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have m2 : Measurable fun y => ENNReal.ofReal (mk s y x) * G y := mm.ennreal_ofReal.mul mG
  rw [← lintegral_map mG (by fun_prop : Measurable fun z => √(1 - s) * x + √s * z), h1, gaussianReal_of_var_ne_zero _ hv, g1_mp, mp,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mG, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) m2]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (ph_pos y).le, mk_ph hs]; rfl

/-- The density after the transition. -/
def sf (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x, f x * mk s y x ∂g1

section
variable {f : ℝ → ℝ} (hs : 0 < s) (h1 : s ≤ 1) (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x) (f1 : ∫⁻ x, ENNReal.ofReal (f x) ∂g1 = 1)
include f0 f1 mf

theorem dens_int : Integrable f g1 ∧ ∫ x, f x ∂g1 = 1 := by
  refine ⟨⟨mf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall f0), f1]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall f0) mf.aestronglyMeasurable, f1, ENNReal.toReal_one]

include hs
theorem sf_int (y : ℝ) : Integrable (fun x => f x * mk s y x) g1 :=
  (dens_int mf f0 f1).1.mul_bdd (c := (√s)⁻¹ * Real.exp (y ^ 2 / 2)) (mk_cont.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (mk_pos hs y x).le]; exact mk_le hs y x)

theorem sf_pos (y : ℝ) : 0 < sf s f y := by
  refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (f0 x) (mk_pos hs y x).le) (sf_int hs mf f0 f1 y)).mpr ?_
  have e : Function.support (fun x => f x * mk s y x) = Function.support f := by
    ext x; simp [(mk_pos hs y x).ne']
  rw [e, ← integral_pos_iff_support_of_nonneg f0 (dens_int mf f0 f1).1, (dens_int mf f0 f1).2]; exact one_pos

theorem sf_cont : Continuous (sf s f) := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  refine continuousAt_of_dominated (bound := fun x => f x * ((√s)⁻¹ * Real.exp ((|y₀| + 1) ^ 2 / 2))) (Eventually.of_forall fun y => (sf_int hs mf f0 f1 y).aestronglyMeasurable)
    ?_ ((dens_int mf f0 f1).1.mul_const _) (Eventually.of_forall fun x =>
      (continuous_const.mul (mk_cont.comp (by fun_prop : Continuous fun y : ℝ => (y, x)))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (f0 x) (mk_pos hs y x).le)]
  refine mul_le_mul_of_nonneg_left ((mk_le hs y x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))) (f0 x)
  have : |y| ≤ |y₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub y y₀; linarith
  have := pow_le_pow_left₀ (abs_nonneg y) this 2
  rw [sq_abs] at this; linarith

/-- The law after the transition. -/
theorem sf_law {G : ℝ → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ x, ENNReal.ofReal (f x) * ∫⁻ z, G (√(1 - s) * x + √s * z) ∂g1 ∂g1 = ∫⁻ y, ENNReal.ofReal (sf s f y) * G y ∂g1 := by
  have mm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (mk s p.2 p.1) := (mk_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, p.1))).measurable.ennreal_ofReal
  have mF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p.1) * (ENNReal.ofReal (mk s p.2 p.1) * G p.2) :=
    (mf.comp measurable_fst).ennreal_ofReal.mul (mm.mul (mG.comp measurable_snd))
  simp_rw [mk_law hs _ mG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap mF.aemeasurable]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable fun x => ENNReal.ofReal (f x * mk s y x) :=
    (mf.mul (mk_cont.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).measurable).ennreal_ofReal
  rw [sf, ofReal_integral_eq_lintegral_ofReal (sf_int hs mf f0 f1 y) (Eventually.of_forall fun x => mul_nonneg (f0 x) (mk_pos hs y x).le),
    ← lintegral_mul_const _ m1]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (f0 x), mul_assoc]

theorem sf_one : ∫ y, sf s f y ∂g1 = 1 := by
  have := sf_law hs mf f0 f1 (G := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at this
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => (sf_pos hs mf f0 f1 y).le) (sf_cont hs mf f0 f1).aestronglyMeasurable,
    ← this, f1, ENNReal.toReal_one]

include h1
/-- The transition does not increase relative entropy. -/
theorem sf_ent (hk : Integrable (fun x => klFun (f x)) g1) : Integrable (fun y => klFun (sf s f y)) g1 ∧
    ∫ y, klFun (sf s f y) ∂g1 ≤ ∫ x, klFun (f x) ∂g1 := by
  have mkl := measurable_klFun
  have k1 (y : ℝ) : ∫⁻ x, ENNReal.ofReal (mk s y x) ∂g1 = 1 := by
    have := mk_law hs y (G := fun _ => 1) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at this
    rw [this]; exact lintegral_congr fun x => by rw [mk_symm hs h1]
  have mky (y : ℝ) : Measurable fun x => mk s y x := (mk_cont.comp (by fun_prop : Continuous fun x : ℝ => (y, x))).measurable
  have k2 (y : ℝ) := dens_int (mky y) (fun x => (mk_pos hs y x).le) (k1 y)
  have F0 := sf_pos hs mf f0 f1
  have key (y : ℝ) : ENNReal.ofReal (klFun (sf s f y)) ≤ ∫⁻ x, ENNReal.ofReal (klFun (f x)) * ENNReal.ofReal (mk s y x) ∂g1 := by
    have ik : Integrable (fun x => klFun (f x) * mk s y x) g1 :=
      hk.mul_bdd (c := (√s)⁻¹ * Real.exp (y ^ 2 / 2)) (mky y).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (mk_pos hs y x).le]; exact mk_le hs y x)
    have n1 (x : ℝ) : 0 ≤ klFun (f x) * mk s y x := mul_nonneg (klFun_nonneg (f0 x)) (mk_pos hs y x).le
    have e1 : ∫⁻ x, ENNReal.ofReal (klFun (f x)) * ENNReal.ofReal (mk s y x) ∂g1 = ENNReal.ofReal (∫ x, klFun (f x) * mk s y x ∂g1) := by
      rw [ofReal_integral_eq_lintegral_ofReal ik (Eventually.of_forall n1)]
      exact lintegral_congr fun x => (ENNReal.ofReal_mul (klFun_nonneg (f0 x))).symm
    rw [e1]
    refine ENNReal.ofReal_le_ofReal ?_
    set A := sf s f y with hA
    have ia : Integrable (fun x => Real.log A * (f x * mk s y x) + (1 - A) * mk s y x) g1 :=
      ((sf_int hs mf f0 f1 y).const_mul _).fun_add ((k2 y).1.const_mul _)
    have h2 := integral_mono ia ik fun x => by
      have := mul_le_mul_of_nonneg_right (kl_ge (f0 x) (Real.log A)) (mk_pos hs y x).le
      rw [Real.exp_log (F0 y)] at this
      simp only; linarith
    rw [integral_add ((sf_int hs mf f0 f1 y).const_mul _) ((k2 y).1.const_mul _), integral_const_mul, integral_const_mul, (k2 y).2] at h2
    refine le_trans (le_of_eq ?_) h2
    change klFun A = Real.log A * A + (1 - A) * 1
    simp only [klFun]; ring
  have tot : ∫⁻ y, ENNReal.ofReal (klFun (sf s f y)) ∂g1 ≤ ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂g1 := by
    refine (lintegral_mono key).trans (le_of_eq ?_)
    have mF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (klFun (f p.2)) * ENNReal.ofReal (mk s p.1 p.2) :=
      (mkl.comp (mf.comp measurable_snd)).ennreal_ofReal.mul mk_cont.measurable.ennreal_ofReal
    rw [lintegral_lintegral_swap mF.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have : ∫⁻ y, ENNReal.ofReal (mk s y x) ∂g1 = 1 := by rw [← k1 x]; exact lintegral_congr fun y => by rw [mk_symm hs h1]
    rw [this, mul_one]
  have fin : ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂g1 < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => klFun_nonneg (f0 x))).mp hk.2
  have mk2 : Measurable fun y => klFun (sf s f y) := mkl.comp (sf_cont hs mf f0 f1).measurable
  have i1 : Integrable (fun y => klFun (sf s f y)) g1 := ⟨mk2.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => klFun_nonneg (F0 y).le)]; exact tot.trans_lt fin⟩
  refine ⟨i1, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => klFun_nonneg (F0 y).le) mk2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => klFun_nonneg (f0 x)) (mkl.comp mf).aestronglyMeasurable]
  exact ENNReal.toReal_mono fin.ne tot

end

/-- Squared distance on the line. -/
def sqd (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((x - y) ^ 2)

theorem sqd_meas : Measurable (Function.uncurry sqd) :=
  (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).ennreal_ofReal

/-- **Transport inequality for the Gaussian law on the line.** -/
theorem tc_g1 {δ : ℝ} (hδ : 0 < δ) : TC g1 sqd 3 (ENNReal.ofReal δ) := by
  intro A _ f mf f0 f1
  have ec0 : 0 ≤ ec := by unfold ec; positivity
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 80 ∧ 10 * s * (ec + 1) ≤ δ := by
    refine ⟨min (1 / 80) (δ / (10 * (ec + 1))), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have := min_le_right (1 / 80) (δ / (10 * (ec + 1)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h1 : s ≤ 1 := by linarith
  have mfa (a : A) : Measurable (f a) := mf.comp measurable_prodMk_left
  set F : A → ℝ → ℝ := fun a => sf s (f a) with hF
  have F0 (a : A) := sf_pos hs (mfa a) (f0 a) (f1 a)
  have Fc (a : A) := sf_cont hs (mfa a) (f0 a) (f1 a)
  have hq (a : A) : Pd (fun x => ph x * F a x) := ⟨ph_cont.mul (Fc a), fun x => mul_pos (ph_pos x) (F0 a x), by
    rw [← g1_vol]; exact sf_one hs (mfa a) (f0 a) (f1 a)⟩
  have mF : Measurable (Function.uncurry F) := by
    have : StronglyMeasurable fun p : (A × ℝ) × ℝ => f p.1.1 p.2 * mk s p.1.2 p.2 :=
      ((mf.comp (by fun_prop : Measurable fun p : (A × ℝ) × ℝ => (p.1.1, p.2))).mul
        (mk_cont.measurable.comp (by fun_prop : Measurable fun p : (A × ℝ) × ℝ => (p.1.2, p.2)))).stronglyMeasurable
    exact (this.integral_prod_right' (ν := g1)).measurable
  set Θ : A → ℝ → ℝ := fun a => tm (fun x => ph x * F a x) ph with hΘ
  have mΘ : Measurable (Function.uncurry Θ) := by
    have h2 : Measurable fun p : A × ℝ => cd (fun x => ph x * F p.1 x) p.2 := by
      have h3 : StronglyMeasurable fun q : (A × ℝ) × ℝ => {q : (A × ℝ) × ℝ | q.2 ≤ q.1.2}.indicator (fun q => ph q.2 * F q.1.1 q.2) q :=
        (((ph_cont.measurable.comp measurable_snd).mul (mF.comp (by fun_prop : Measurable fun q : (A × ℝ) × ℝ => (q.1.1, q.2)))).indicator
          (measurableSet_le measurable_snd (by fun_prop))).stronglyMeasurable
      have h4 := (h3.integral_prod_right' (ν := volume)).measurable
      have e : (fun p : A × ℝ => cd (fun x => ph x * F p.1 x) p.2) =
          fun p => ∫ t, {q : (A × ℝ) × ℝ | q.2 ≤ q.1.2}.indicator (fun q => ph q.2 * F q.1.1 q.2) (p, t) := by
        funext p
        rw [cd, ← integral_indicator measurableSet_Iic]
        rfl
      rw [e]; exact h4
    exact ph_pd.iv_meas.comp h2
  have mΘa (a : A) : Measurable (Θ a) := mΘ.comp measurable_prodMk_left
  let S : (A × ℝ) × ℝ → ℝ := fun p => Θ p.1.1 (√(1 - s) * p.1.2 + √s * p.2)
  have mS : Measurable S := mΘ.comp (by fun_prop : Measurable fun p : (A × ℝ) × ℝ => (p.1.1, √(1 - s) * p.1.2 + √s * p.2))
  let K : Kernel (A × ℝ) ℝ := (Kernel.id ×ₖ Kernel.const (A × ℝ) g1).map S
  have Ke (a : A) (x : ℝ) (G : ℝ → ℝ≥0∞) (mG : Measurable G) : ∫⁻ y, G y ∂(K (a, x)) = ∫⁻ z, G (Θ a (√(1 - s) * x + √s * z)) ∂g1 := by
    have m1 : Measurable fun p => G (S p) := mG.comp mS
    rw [Kernel.map_apply _ mS, lintegral_map mG mS, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, lintegral_prod _ m1.aemeasurable,
      lintegral_dirac' _ m1.lintegral_prod_right']
  have push (a : A) (G : ℝ → ℝ≥0∞) (mG : Measurable G) : ∫⁻ y, ENNReal.ofReal (F a y) * G y ∂g1 = ∫⁻ y, G y ∂(mp fun x => ph x * F a x) := by
    have m1 : Measurable fun x => ENNReal.ofReal (F a x) := (Fc a).measurable.ennreal_ofReal
    have m2 : Measurable fun x => ENNReal.ofReal (F a x) * G x := m1.mul mG
    rw [mp, lintegral_withDensity_eq_lintegral_mul _ (hq a).cont.measurable.ennreal_ofReal mG, g1_mp, mp,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) m2]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (ph_pos x).le, mul_assoc]
  refine ⟨K, Kernel.IsMarkovKernel.map _ mS, fun a G mG => ?_, fun a => ?_⟩
  · have m1 : Measurable fun y => G (Θ a y) := mG.comp (mΘa a)
    simp_rw [Ke a _ G mG]
    rw [sf_law hs (mfa a) (f0 a) (f1 a) m1, push a _ m1, ← lintegral_map mG (mΘa a), (hq a).tm_law ph_pd, ← g1_mp]
  · by_cases ht : Ent g1 (f a) = ⊤
    · rw [ht, ENNReal.mul_top (by norm_num), top_add]; exact le_top
    have mkl : Measurable fun x => klFun (f a x) := measurable_klFun.comp (mfa a)
    have ik : Integrable (fun x => klFun (f a x)) g1 := ⟨mkl.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => klFun_nonneg (f0 a x))]; exact lt_of_le_of_ne le_top ht⟩
    have eE : Ent g1 (f a) = ENNReal.ofReal (∫ x, klFun (f a x) ∂g1) :=
      (ofReal_integral_eq_lintegral_ofReal ik (Eventually.of_forall fun x => klFun_nonneg (f0 a x))).symm
    set e := ∫ x, klFun (f a x) ∂g1 with he
    have e0 : 0 ≤ e := integral_nonneg fun x => klFun_nonneg (f0 a x)
    obtain ⟨j1, j2⟩ := sf_ent hs h1 (mfa a) (f0 a) (f1 a) ik
    obtain ⟨-, t1, t2⟩ := t2 (Fc a) (F0 a) (sf_one hs (mfa a) (f0 a) (f1 a)) j1
    have mc (x : ℝ) : Measurable (sqd x) := sqd_meas.comp measurable_prodMk_left
    have mq : Measurable fun y => ENNReal.ofReal ((y - Θ a y) ^ 2) := ((measurable_id.sub (mΘa a)).pow_const 2).ennreal_ofReal
    -- the cost of the increasing map
    have c1 : ∫⁻ y, ENNReal.ofReal (F a y) * ENNReal.ofReal ((y - Θ a y) ^ 2) ∂g1 ≤ ENNReal.ofReal (2 * e) := by
      have mT := (ph_pd.tm_cont (hq a)).measurable
      rw [push a _ mq, ← ph_pd.tm_law (hq a), lintegral_map mq mT, ← g1_mp]
      have : ∀ x, Θ a (tm ph (fun x => ph x * F a x) x) = x := ph_pd.tm_inv (hq a)
      simp_rw [this]
      rw [← ofReal_integral_eq_lintegral_ofReal t1 (Eventually.of_forall fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (t2.trans (by linarith))
    obtain ⟨i2, b2⟩ := ent_sq (mfa a) (f0 a) ik
    obtain ⟨if1, ef1⟩ := dens_int (mfa a) (f0 a) (f1 a)
    have r0 := Real.sqrt_nonneg (1 - s)
    have r1 := Real.sq_sqrt (sub_nonneg.mpr h1)
    have r2 : √(1 - s) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have r3 : (1 - √(1 - s)) ^ 2 ≤ s := by nlinarith
    have x2 : ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂g1 = 1 := by
      have i := norm_sq_int (E := ℝ)
      have j := norm_sq_mean (E := ℝ)
      rw [std_real] at i j
      simp only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one] at i j
      rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => sq_nonneg _), j, ENNReal.ofReal_one]
    have c2 (x : ℝ) : ∫⁻ y, sqd x y ∂(K (a, x)) ≤ ∫⁻ z, ENNReal.ofReal (5 / 4 * ((√(1 - s) * x + √s * z) - Θ a (√(1 - s) * x + √s * z)) ^ 2) ∂g1 +
        ENNReal.ofReal (10 * s * (x ^ 2 + 1)) := by
      rw [Ke a x _ (mc x)]
      have e3 : ENNReal.ofReal (10 * s * (x ^ 2 + 1)) = ∫⁻ z, ENNReal.ofReal (10 * s * x ^ 2 + 10 * s * z ^ 2) ∂g1 := by
        have e5 (z : ℝ) : ENNReal.ofReal (10 * s * x ^ 2 + 10 * s * z ^ 2) = ENNReal.ofReal (10 * s) * ENNReal.ofReal (x ^ 2) + ENNReal.ofReal (10 * s) * ENNReal.ofReal (z ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 10 * s) (by positivity), ENNReal.ofReal_mul (p := 10 * s) (by positivity)]
        simp_rw [e5]
        rw [lintegral_add_left measurable_const, lintegral_const_mul' (ENNReal.ofReal (10 * s)) (fun z => ENNReal.ofReal (z ^ 2)) ENNReal.ofReal_ne_top, x2,
          lintegral_const, measure_univ,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * s), ENNReal.ofReal_add (sq_nonneg x) zero_le_one, ENNReal.ofReal_one]
        ring
      have m3 : Measurable fun z : ℝ => ENNReal.ofReal (10 * s * x ^ 2 + 10 * s * z ^ 2) := by fun_prop
      rw [e3, ← lintegral_add_right _ m3]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      generalize Θ a (√(1 - s) * x + √s * z) = w
      have hs' := Real.sq_sqrt hs.le
      set v := √(1 - s) * x + √s * z with hv
      have h3 : (x - v) ^ 2 ≤ 2 * s * x ^ 2 + 2 * s * z ^ 2 := by
        have : (x - v) ^ 2 ≤ 2 * ((1 - √(1 - s)) ^ 2 * x ^ 2) + 2 * (√s ^ 2 * z ^ 2) := by
          rw [hv]; nlinarith [sq_nonneg ((1 - √(1 - s)) * x + √s * z)]
        rw [hs'] at this
        nlinarith [mul_le_mul_of_nonneg_right r3 (sq_nonneg x)]
      nlinarith [sq_nonneg ((v - w) - 4 * (x - v))]
    have mm : Measurable fun x => ENNReal.ofReal (f a x) := (mfa a).ennreal_ofReal
    have m4 : Measurable fun x => ENNReal.ofReal (f a x) * ENNReal.ofReal (10 * s * (x ^ 2 + 1)) := mm.mul (by fun_prop)
    refine (lintegral_mono fun x => (mul_le_mul_right (c2 x) _).trans (mul_add _ _ _).le).trans ?_
    rw [lintegral_add_right _ m4]
    have m5 : Measurable fun y => ENNReal.ofReal (5 / 4 * (y - Θ a y) ^ 2) := (((measurable_id.sub (mΘa a)).pow_const 2).const_mul _).ennreal_ofReal
    have p1 : ∫⁻ x, ENNReal.ofReal (f a x) * ∫⁻ z, ENNReal.ofReal (5 / 4 * ((√(1 - s) * x + √s * z) - Θ a (√(1 - s) * x + √s * z)) ^ 2) ∂g1 ∂g1 ≤
        ENNReal.ofReal (5 / 4 * (2 * e)) := by
      rw [sf_law hs (mfa a) (f0 a) (f1 a) m5, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5 / 4)]
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5 / 4), mul_left_comm _ (ENNReal.ofReal (5 / 4))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right c1 _
    have p2 : ∫⁻ x, ENNReal.ofReal (f a x) * ENNReal.ofReal (10 * s * (x ^ 2 + 1)) ∂g1 ≤ ENNReal.ofReal (10 * s * (4 * e + ec + 1)) := by
      have i3 : Integrable (fun x => f a x * (10 * s * (x ^ 2 + 1))) g1 :=
        ((i2.fun_add if1).const_mul (10 * s)).congr (Eventually.of_forall fun x => by simp only; ring)
      simp_rw [← ENNReal.ofReal_mul (f0 a _)]
      rw [← ofReal_integral_eq_lintegral_ofReal i3 (Eventually.of_forall fun x => mul_nonneg (f0 a x) (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have e4 : ∫ x, f a x * (10 * s * (x ^ 2 + 1)) ∂g1 = 10 * s * (∫ x, f a x * x ^ 2 ∂g1 + 1) := by
        rw [show (1:ℝ) = ∫ x, f a x ∂g1 from ef1.symm, ← integral_add i2 if1, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ef1]; ring)
      rw [e4]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (add_le_add p1 p2).trans ?_
    have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [eE, e3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right hs1 e0]

end Full
