import Full.Side
import Mathlib.InformationTheory.KullbackLeibler.KLFun
/-! Relative entropy of the side observation and the squared length of the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem kl_le_sq {z : ℝ} (hz : 0 ≤ z) : klFun z ≤ (z - 1) ^ 2 := by
  rw [klFun]
  rcases hz.eq_or_lt with rfl | h
  · simp
  · nlinarith [Real.log_le_sub_one_of_pos h]

theorem kl_mul {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) :
    klFun (z * r) = z * klFun r + r * (z * Real.log z) + (1 - z) := by
  rcases hz.eq_or_lt with rfl | h
  · simp [klFun]
  rcases hr.eq_or_lt with rfl | h'
  · simp [klFun]
  simp only [klFun, Real.log_mul h.ne' h'.ne']; ring

/-- Fenchel inequality for the entropy function. -/
theorem kl_ge {z : ℝ} (hz : 0 ≤ z) (a : ℝ) : z * a + 1 - Real.exp a ≤ klFun z := by
  rw [klFun]
  rcases hz.eq_or_lt with rfl | h
  · simp [(Real.exp_pos a).le]
  · have h1 := Real.add_one_le_exp (a - Real.log z)
    have h2 : Real.exp a = z * Real.exp (a - Real.log z) := by
      rw [Real.exp_sub, Real.exp_log h]; field_simp
    rw [h2]
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Relative entropy of the observation from pure noise. -/
def As (ρ : Measure E) (t : ℝ) : ℝ := ∫ g, klFun (Zs ρ t (√t • g)) ∂(stdGaussian E)
/-- Mean squared length of the posterior mean. -/
def qs (ρ : Measure E) (t : ℝ) : ℝ := ∫ g, Zs ρ t (√t • g) * ‖mn (tl ρ t (√t • g))‖ ^ 2 ∂(stdGaussian E)

theorem Ball.Zs_tame (hρ : Ball ρ) (t : ℝ) (w : E) : |Zs ρ t w| ≤ Real.exp (|t| / 2) * Real.exp (1 * ‖w‖) := by
  rw [abs_of_pos (hρ.Zs_pos t w), ← Real.exp_add, one_mul, add_comm]; exact hρ.Zs_le t w

theorem Zs_meas_right (ρ : Measure E) [SFinite ρ] (t : ℝ) : Measurable (Zs ρ t) :=
  (Zs_meas ρ).comp (measurable_const.prodMk measurable_id)

theorem Ball.kl_tame (hρ : Ball ρ) (t : ℝ) (w : E) :
    |klFun (Zs ρ t w)| ≤ (Real.exp |t| + 1) * Real.exp (2 * ‖w‖) := by
  have h0 := (hρ.Zs_pos t w).le
  rw [abs_of_nonneg (klFun_nonneg h0)]
  have h1 := kl_le_sq h0
  have h2 := hρ.Zs_le t w
  have h3 : Zs ρ t w ^ 2 ≤ Real.exp |t| * Real.exp (2 * ‖w‖) := by
    refine (pow_le_pow_left₀ h0 h2 2).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 : 1 ≤ Real.exp (2 * ‖w‖) := Real.one_le_exp (by positivity)
  nlinarith

theorem scale_tame {t C c x : ℝ} {g : E} (h : x ≤ C * Real.exp (c * ‖√t • g‖)) :
    x ≤ C * Real.exp ((c * √t) * ‖g‖) := by
  rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc] at h

/-- Integrability of a tame function of the observation. -/
theorem obs_int {f : E → ℝ} (hf : Measurable f) {C c : ℝ} (hC : ∀ w, |f w| ≤ C * Real.exp (c * ‖w‖)) (t : ℝ) :
    Integrable (fun g => f (√t • g)) (stdGaussian E) := by
  exact tame_int (hf.comp (measurable_id.const_smul _)).aestronglyMeasurable (fun g => scale_tame (hC _))

theorem Ball.Zs_int (hρ : Ball ρ) (t : ℝ) : Integrable (fun g => Zs ρ t (√t • g)) (stdGaussian E) := by
  have := hρ.prob
  exact obs_int (Zs_meas_right ρ t) (hρ.Zs_tame t) t

theorem Ball.kl_int (hρ : Ball ρ) (t : ℝ) : Integrable (fun g => klFun (Zs ρ t (√t • g))) (stdGaussian E) := by
  have := hρ.prob
  exact obs_int (measurable_klFun.comp (Zs_meas_right ρ t)) (hρ.kl_tame t) t

theorem Ball.As_nonneg (hρ : Ball ρ) (t : ℝ) : 0 ≤ As ρ t :=
  integral_nonneg fun _ => klFun_nonneg (hρ.Zs_pos _ _).le

/-- Averages over the posterior law are measurable functions of the observation. -/
theorem Ball.post_meas (hρ : Ball ρ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E → F}
    (hf : StronglyMeasurable (Function.uncurry f)) (t : ℝ) : StronglyMeasurable fun w => ∫ v, f v w ∂(Full.tl ρ t w) := by
  have := hρ.prob
  have e (w : E) : ∫ v, f v w ∂(Full.tl ρ t w) = (Zs ρ t w)⁻¹ • ∫ v, Real.exp (en t w v) • f v w ∂ρ := by
    rw [← hρ.Zs_mul, smul_smul, inv_mul_cancel₀ (hρ.Zs_pos t w).ne', one_smul]
  simp_rw [e]
  refine (Zs_meas_right ρ t).inv.stronglyMeasurable.smul ?_
  have h1 : StronglyMeasurable fun p : E × E => Real.exp (en t p.1 p.2) := (by fun_prop : Measurable _).stronglyMeasurable
  exact (h1.smul (hf.comp_measurable measurable_swap)).integral_prod_right'

theorem Ball.mn_meas (hρ : Ball ρ) (t : ℝ) : Measurable fun w => mn (Full.tl ρ t w) :=
  (hρ.post_meas (f := fun v _ => v) measurable_fst.stronglyMeasurable t).measurable

theorem Ball.mn_sq_le (hρ : Ball ρ) : ‖mn ρ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mn_norm hρ)

theorem Ball.q_tame (hρ : Ball ρ) (t : ℝ) (w : E) :
    |Zs ρ t w * ‖mn (Full.tl ρ t w)‖ ^ 2| ≤ Real.exp (|t| / 2) * Real.exp (1 * ‖w‖) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖mn (Full.tl ρ t w)‖)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hρ.tl t w).mn_sq_le).trans (hρ.Zs_tame t w)

theorem Ball.q_meas (hρ : Ball ρ) (t : ℝ) : Measurable fun w => Zs ρ t w * ‖mn (Full.tl ρ t w)‖ ^ 2 := by
  have := hρ.prob
  exact (Zs_meas_right ρ t).mul ((hρ.mn_meas t).norm.pow_const 2)

theorem Ball.q_int (hρ : Ball ρ) (t : ℝ) :
    Integrable (fun g => Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g))‖ ^ 2) (stdGaussian E) :=
  obs_int (hρ.q_meas t) (hρ.q_tame t) t

theorem Ball.qs_nonneg (hρ : Ball ρ) (t : ℝ) : 0 ≤ qs ρ t :=
  integral_nonneg fun _ => mul_nonneg (hρ.Zs_pos _ _).le (sq_nonneg _)

theorem Ball.qs_le (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) : qs ρ t ≤ 1 := by
  rw [← hρ.Zs_one ht]
  exact integral_mono (hρ.q_int t) (hρ.Zs_int t) fun g => mul_le_of_le_one_right (hρ.Zs_pos _ _).le (hρ.tl t _).mn_sq_le

/-- The entropy after a further observation, for a positive weight. -/
theorem Ball.kl_step (hρ : Ball ρ) {s : ℝ} (hs : 0 ≤ s) {z : ℝ} (hz : 0 ≤ z) :
    ∫ g, klFun (z * Zs ρ s (√s • g)) ∂(stdGaussian E) = klFun z + z * As ρ s := by
  have e (g : E) : klFun (z * Zs ρ s (√s • g)) =
      z * klFun (Zs ρ s (√s • g)) + Zs ρ s (√s • g) * (z * Real.log z) + (1 - z) := kl_mul hz (hρ.Zs_pos _ _).le
  simp_rw [e]
  have i1 : Integrable (fun g => z * klFun (Zs ρ s (√s • g)) + Zs ρ s (√s • g) * (z * Real.log z)) (stdGaussian E) :=
    ((hρ.kl_int s).const_mul z).add ((hρ.Zs_int s).mul_const _)
  rw [integral_add i1 (integrable_const _),
    integral_add ((hρ.kl_int s).const_mul z) ((hρ.Zs_int s).mul_const _), integral_const_mul, integral_mul_const,
    hρ.Zs_one hs, integral_const, probReal_univ, As, klFun]
  simp; ring

theorem split_sq {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : √t ^ 2 + √s ^ 2 = √(t + s) ^ 2 := by
  rw [Real.sq_sqrt ht, Real.sq_sqrt hs, Real.sq_sqrt (add_nonneg ht hs)]

theorem Ball.As_wt_int (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun g => Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s) (stdGaussian E) := by
  have := hρ.prob
  have h2 (g : E) : ∫ g', klFun (Zs ρ (t + s) (√t • g + √s • g')) ∂(stdGaussian E) =
      klFun (Zs ρ t (√t • g)) + Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s := by
    simp_rw [hρ.Zs_add]
    exact (hρ.tl t _).kl_step hs (hρ.Zs_pos _ _).le
  have i1 := hρ.kl_int t
  have i2 : Integrable (fun g => klFun (Zs ρ t (√t • g)) + Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s) (stdGaussian E) := by
    simp_rw [← h2]
    have hm : Measurable fun w : E => klFun (Zs ρ (t + s) w) := measurable_klFun.comp (Zs_meas_right ρ _)
    have h3 : Integrable (fun w : E => klFun (Zs ρ (t + s) w)) ((stdGaussian E).map fun x => √(t + s) • x) :=
      (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).2 (hρ.kl_int (t + s))
    rw [← std_sum (split_sq ht hs)] at h3
    exact ((integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).1 h3).integral_prod_left
  exact (i2.sub i1).congr (Eventually.of_forall fun g => by simp)

/-- Chain rule for the relative entropy. -/
theorem Ball.As_add (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    As ρ (t + s) = As ρ t + ∫ g, Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s ∂(stdGaussian E) := by
  have := hρ.prob
  have h1 := sum_integral (split_sq ht hs) (f := fun w : E => klFun (Zs ρ (t + s) w))
    (measurable_klFun.comp (Zs_meas_right ρ _)) (hρ.kl_int (t + s))
  have h2 (g : E) : ∫ g', klFun (Zs ρ (t + s) (√t • g + √s • g')) ∂(stdGaussian E) =
      klFun (Zs ρ t (√t • g)) + Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s := by
    simp_rw [hρ.Zs_add]
    exact (hρ.tl t _).kl_step hs (hρ.Zs_pos _ _).le
  simp_rw [h2] at h1
  rw [As, h1, integral_add (hρ.kl_int t) (hρ.As_wt_int ht hs), As]

theorem Ball.qs_add (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    qs ρ (t + s) = ∫ g, Zs ρ t (√t • g) * qs (Full.tl ρ t (√t • g)) s ∂(stdGaussian E) := by
  have h1 := sum_integral (split_sq ht hs) (hρ.q_meas (t + s)) (hρ.q_int (t + s))
  rw [qs, h1]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [qs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
  simp only
  rw [hρ.Zs_add, hρ.tl_add]; ring

theorem Ball.qs_wt_int (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun g => Zs ρ t (√t • g) * qs (Full.tl ρ t (√t • g)) s) (stdGaussian E) := by
  have h2 (g : E) : ∫ g', (Zs ρ (t + s) (√t • g + √s • g') * ‖mn (Full.tl ρ (t + s) (√t • g + √s • g'))‖ ^ 2) ∂(stdGaussian E) =
      Zs ρ t (√t • g) * qs (Full.tl ρ t (√t • g)) s := by
    rw [qs, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
    simp only
    rw [hρ.Zs_add, hρ.tl_add]; ring
  simp_rw [← h2]
  have h3 := (integrable_map_measure (hρ.q_meas (t + s)).aestronglyMeasurable (by fun_prop)).2 (hρ.q_int (t + s))
  rw [← std_sum (split_sq ht hs)] at h3
  exact ((integrable_map_measure (hρ.q_meas (t + s)).aestronglyMeasurable (by fun_prop)).1 h3).integral_prod_left

end Full
