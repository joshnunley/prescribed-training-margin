import Full.Info
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! The relative entropy grows at half the squared length of the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- The posterior mean averages to the mean. -/
theorem Ball.mn_avg (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ∫ g, Zs ρ t (√t • g) * ⟪x, mn (Full.tl ρ t (√t • g))⟫ ∂(stdGaussian E) = ⟪x, mn ρ⟫ := by
  have := hρ.prob
  have h := hρ.post_id ht (F := fun v _ => ⟪x, v⟫) (C := ‖x‖) (c := 0) (by unfold Function.uncurry; fun_prop)
    (fun v w hv => by
      simp only [zero_mul, Real.exp_zero, mul_one]
      exact (abs_real_inner_le_norm x v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [mn_inner hρ] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [mn_inner (hρ.tl t _)]

theorem Ball.mn_wt_int (hρ : Ball ρ) (t : ℝ) (x : E) :
    Integrable (fun g => Zs ρ t (√t • g) * ⟪x, mn (Full.tl ρ t (√t • g))⟫) (stdGaussian E) := by
  have := hρ.prob
  refine obs_int (f := fun w => Zs ρ t w * ⟪x, mn (Full.tl ρ t w)⟫) (C := ‖x‖ * Real.exp (|t| / 2)) (c := 1) ?_ (fun w => ?_) t
  · have := hρ.mn_meas t
    exact (Zs_meas_right ρ t).mul (by fun_prop)
  · rw [abs_mul, mul_comm, mul_assoc]
    refine mul_le_mul ?_ (hρ.Zs_tame t w) (abs_nonneg _) (norm_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mn_norm (hρ.tl t w)))

/-- Spread of the posterior mean around the mean. -/
theorem Ball.mn_var (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ g, Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g)) - mn ρ‖ ^ 2 ∂(stdGaussian E) = qs ρ t - ‖mn ρ‖ ^ 2 := by
  have e (g : E) : Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g)) - mn ρ‖ ^ 2 =
      Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g))‖ ^ 2 - 2 * (Zs ρ t (√t • g) * ⟪mn ρ, mn (Full.tl ρ t (√t • g))⟫) +
        Zs ρ t (√t • g) * ‖mn ρ‖ ^ 2 := by
    rw [@norm_sub_sq_real, real_inner_comm]; ring
  simp_rw [e]
  have i1 : Integrable (fun g => Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g))‖ ^ 2 -
      2 * (Zs ρ t (√t • g) * ⟪mn ρ, mn (Full.tl ρ t (√t • g))⟫)) (stdGaussian E) :=
    Integrable.sub (hρ.q_int t) ((hρ.mn_wt_int t _).const_mul 2)
  rw [integral_add i1 ((hρ.Zs_int t).mul_const _), integral_sub (hρ.q_int t) ((hρ.mn_wt_int t _).const_mul 2),
    integral_const_mul, hρ.mn_avg ht, integral_mul_const, hρ.Zs_one ht, real_inner_self_eq_norm_sq, qs]
  ring

theorem Ball.mn_le_qs (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) : ‖mn ρ‖ ^ 2 ≤ qs ρ t := by
  have h := hρ.mn_var ht
  have h2 : 0 ≤ ∫ g, Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g)) - mn ρ‖ ^ 2 ∂(stdGaussian E) :=
    integral_nonneg fun _ => mul_nonneg (hρ.Zs_pos _ _).le (sq_nonneg _)
  linarith

theorem Ball.qs_mono (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : qs ρ t ≤ qs ρ (t + s) := by
  rw [hρ.qs_add ht hs]
  exact integral_mono (hρ.q_int t) (hρ.qs_wt_int ht hs) fun g =>
    mul_le_mul_of_nonneg_left ((hρ.tl t _).mn_le_qs hs) (hρ.Zs_pos _ _).le

/-- A linear test bounds the entropy from below. -/
theorem Ball.As_ge (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) : t * ‖mn ρ‖ ^ 2 / 2 ≤ As ρ t := by
  have := hρ.prob
  set m := mn ρ with hm
  let a : E → ℝ := fun w => ⟪w, m⟫ - t * ‖m‖ ^ 2 / 2
  have ea (g : E) : Real.exp (a (√t • g)) = Real.exp (⟪g, √t • m⟫ - ‖√t • m‖ ^ 2 / 2) := by
    simp only [a]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht, real_inner_smul_left, real_inner_smul_right]
  have i2 : Integrable (fun g : E => Real.exp (a (√t • g))) (stdGaussian E) := by
    simp_rw [ea, Real.exp_sub]; exact (std_exp_int _).div_const _
  have e2 : ∫ g : E, Real.exp (a (√t • g)) ∂(stdGaussian E) = 1 := by
    simp_rw [ea, Real.exp_sub]
    rw [integral_div, std_exp_real, div_self (Real.exp_pos _).ne']
  have am : Measurable a := by simp only [a]; fun_prop
  have ab (w : E) : |a w| ≤ (1 + |t|) * Real.exp (1 * ‖w‖) := by
    refine (en_abs (mn_norm hρ)).trans ?_
    have h1 := Real.add_one_le_exp ‖w‖
    have h2 : 1 ≤ Real.exp ‖w‖ := Real.one_le_exp (norm_nonneg _)
    rw [one_mul]
    nlinarith [abs_nonneg t]
  have e1 := hρ.plant ht am ab
  have e3 (v : E) : ∫ g, a (√t • g + t • v) ∂(stdGaussian E) = t * ⟪m, v⟫ - t * ‖m‖ ^ 2 / 2 := by
    simp only [a, inner_add_left, real_inner_smul_left]
    have j : Integrable (fun g : E => √t * ⟪g, m⟫ + t * ⟪v, m⟫) (stdGaussian E) :=
      ((inner_int m).const_mul _).fun_add (integrable_const _)
    rw [integral_sub j (integrable_const _), integral_add ((inner_int m).const_mul _) (integrable_const _),
      integral_const_mul, inner_mean, real_inner_comm]
    simp
  simp_rw [e3] at e1
  have k : Integrable (fun v => ⟪m, v⟫) ρ := hρ.id_int.const_inner m
  rw [integral_sub (k.const_mul _) (integrable_const _), integral_const_mul, mn_inner hρ, real_inner_self_eq_norm_sq] at e1
  simp only [integral_const, probReal_univ, one_smul] at e1
  have i1 : Integrable (fun g => Zs ρ t (√t • g) * a (√t • g)) (stdGaussian E) := by
    refine obs_int (f := fun w => Zs ρ t w * a w) ((Zs_meas_right ρ t).mul am)
      (C := Real.exp (|t| / 2) * (1 + |t|)) (c := 2) (fun w => ?_) t
    rw [abs_mul]
    refine (mul_le_mul (hρ.Zs_tame t w) (ab w) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show 2 * ‖w‖ = 1 * ‖w‖ + 1 * ‖w‖ by ring, Real.exp_add]; ring
  have key : ∫ g, (Zs ρ t (√t • g) * a (√t • g) + 1 - Real.exp (a (√t • g))) ∂(stdGaussian E) ≤ As ρ t := by
    refine integral_mono (Integrable.sub (i1.fun_add (integrable_const _)) i2) (hρ.kl_int t) fun g => ?_
    exact kl_ge (hρ.Zs_pos _ _).le _
  rw [integral_sub (i1.fun_add (integrable_const _)) i2, integral_add i1 (integrable_const _), e1, e2] at key
  simp only [integral_const, probReal_univ, one_smul] at key
  linarith

/-- Upper bound of the entropy function at second order, with a one-sided cubic error. -/
theorem kl_le_cube {z b : ℝ} (hz : 0 < z) (hb : 1 - b ≤ z) (h0 : 0 ≤ b) : klFun z ≤ (z - 1) ^ 2 / 2 + b ^ 3 / 2 := by
  rcases le_total z 1 with h | h
  · have h2 : (1 - z) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h3 := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - z) (by rw [abs_lt]; constructor <;> linarith)
    have h4 := sum_le_hasSum (Finset.range 2) (fun n _ => by have : 0 ≤ 1 - z := by linarith
                                                             positivity) h3
    norm_num [Finset.sum_range_succ] at h4
    have h5 : z * Real.log z ≤ z * (-(1 - z) - (1 - z) ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hz.le
    rw [klFun]
    nlinarith
  · have h1 : Real.log z ≤ Real.sinh (Real.log z) := Real.self_le_sinh_iff.2 (Real.log_nonneg h)
    rw [Real.sinh_log hz] at h1
    have h2 : z * Real.log z ≤ z * ((z - z⁻¹) / 2) := mul_le_mul_of_nonneg_left h1 hz.le
    have h3 : z * ((z - z⁻¹) / 2) = (z ^ 2 - 1) / 2 := by field_simp
    have h4 : 0 ≤ b ^ 3 := pow_nonneg h0 3
    rw [klFun]
    nlinarith

theorem exp_quad {x : ℝ} (h : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2; linarith

/-- Second moment of the likelihood ratio. -/
theorem Ball.Zs_sq (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ g, Zs ρ t (√t • g) ^ 2 ∂(stdGaussian E) = ∫ v, ∫ v', Real.exp (t * ⟪v, v'⟫) ∂ρ ∂ρ := by
  have := hρ.prob
  have h := hρ.plant ht (Zs_meas_right ρ t) (hρ.Zs_tame t)
  simp_rw [sq, h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  have e (g : E) : Zs ρ t (√t • g + t • v) = ∫ v', Real.exp (t * ⟪v, v'⟫) * Real.exp (en t (√t • g) v') ∂ρ := by
    refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
    simp only
    rw [← Real.exp_add, en, en, inner_add_left, real_inner_smul_left v v']; congr 1; ring
  simp_rw [e]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun v' => ?_)
    simp only
    rw [integral_const_mul]
    have e2 (g : E) : Real.exp (en t (√t • g) v') = Real.exp ⟪g, √t • v'⟫ / Real.exp (‖√t • v'‖ ^ 2 / 2) := by
      rw [← Real.exp_sub, en, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht, real_inner_smul_left,
        real_inner_smul_right]
    simp_rw [e2]
    rw [integral_div, std_exp_real, div_self (Real.exp_pos _).ne', mul_one]
  · have hm : Measurable (Function.uncurry fun (g v' : E) => Real.exp (t * ⟪v, v'⟫) * Real.exp (en t (√t • g) v')) := by
      unfold Function.uncurry; fun_prop
    refine (((exp_norm_int (E := E) √t).const_mul (Real.exp (t * ‖v‖) * Real.exp (|t| / 2))).comp_fst ρ).mono'
      hm.aestronglyMeasurable ?_
    have hb : ∀ᵐ p ∂((stdGaussian E).prod ρ), ‖p.2‖ ≤ 1 := Measure.quasiMeasurePreserving_snd.ae hρ.bd
    filter_upwards [hb] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add (|t| / 2)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
    · refine mul_le_mul_of_nonneg_left ?_ ht
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
    · refine ((le_abs_self _).trans ((en_abs hp).trans (le_of_eq ?_)))
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), add_comm]

theorem inner_le_one {v v' : E} (h : ‖v‖ ≤ 1) (h' : ‖v'‖ ≤ 1) : |⟪v, v'⟫| ≤ 1 :=
  (abs_real_inner_le_norm v v').trans (mul_le_one₀ h (norm_nonneg _) h')

/-- Two independent draws have mean inner product `‖mn ρ‖ ^ 2`. -/
theorem Ball.mn_two (hρ : Ball ρ) : ∫ v, ∫ v', ⟪v, v'⟫ ∂ρ ∂ρ = ‖mn ρ‖ ^ 2 := by
  simp_rw [mn_inner hρ, real_inner_comm (mn ρ)]
  rw [mn_inner hρ, real_inner_self_eq_norm_sq]

theorem Ball.Zs_sq_le (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ∫ g, Zs ρ t (√t • g) ^ 2 ∂(stdGaussian E) ≤ 1 + t * ‖mn ρ‖ ^ 2 + t ^ 2 := by
  have := hρ.prob
  rw [hρ.Zs_sq ht, ← hρ.mn_two]
  have i0 (v : E) : Integrable (fun v' => ⟪v, v'⟫) ρ := hρ.id_int.const_inner v
  have b0 {v v' : E} (h : ‖v‖ ≤ 1) (h' : ‖v'‖ ≤ 1) : |t * ⟪v, v'⟫| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht]; exact mul_le_one₀ h1 (abs_nonneg _) (inner_le_one h h')
  have ie {v : E} (h : ‖v‖ ≤ 1) : Integrable (fun v' => Real.exp (t * ⟪v, v'⟫)) ρ :=
    Integrable.of_bound (by fun_prop) (Real.exp 1) (hρ.bd.mono fun v' h' => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (b0 h h')))
  have p1 {v : E} (h : ‖v‖ ≤ 1) : ∫ v', Real.exp (t * ⟪v, v'⟫) ∂ρ ≤ (1 + t ^ 2) + t * ∫ v', ⟪v, v'⟫ ∂ρ := by
    have i2 : Integrable (fun v' => (1 + t ^ 2) + t * ⟪v, v'⟫) ρ := (integrable_const _).fun_add ((i0 v).const_mul t)
    refine (integral_mono_ae (ie h) i2 (hρ.bd.mono fun v' h' => ?_)).trans (le_of_eq ?_)
    · have h2 := exp_quad (b0 h h')
      have h3 : (t * ⟪v, v'⟫) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow]; refine mul_le_of_le_one_right (sq_nonneg t) ?_
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (inner_le_one h h')
      simp only; linarith
    · rw [integral_add (integrable_const _) ((i0 v).const_mul t), integral_const_mul]; simp
  have m1 : AEStronglyMeasurable (fun v => ∫ v', Real.exp (t * ⟪v, v'⟫) ∂ρ) ρ := by
    have : StronglyMeasurable fun p : E × E => Real.exp (t * ⟪p.1, p.2⟫) := (by fun_prop : Measurable _).stronglyMeasurable
    exact this.integral_prod_right'.aestronglyMeasurable
  have i3 : Integrable (fun v => ∫ v', Real.exp (t * ⟪v, v'⟫) ∂ρ) ρ := by
    refine Integrable.of_bound m1 (Real.exp 1) (hρ.bd.mono fun v h => ?_)
    refine (norm_integral_le_of_norm_le (integrable_const (Real.exp 1)) (hρ.bd.mono fun v' h' => ?_)).trans (by simp)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (b0 h h'))
  have i4 : Integrable (fun v => ∫ v', ⟪v, v'⟫ ∂ρ) ρ := by
    simp_rw [mn_inner hρ]; exact hρ.id_int.inner_const _
  refine (integral_mono_ae i3 ((integrable_const (1 + t ^ 2)).fun_add (i4.const_mul t)) (hρ.bd.mono fun v h => p1 h)).trans
    (le_of_eq ?_)
  rw [integral_add (integrable_const _) (i4.const_mul t), integral_const_mul]; simp; ring

/-- The remainder in the second order expansion of the entropy, uniform in the hidden law. -/
theorem Ball.As_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : Measure E}, Ball ρ → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    As ρ t ≤ t * ‖mn ρ‖ ^ 2 / 2 + C * (t * √t) := by
  have hp : Integrable (fun g : E => (‖g‖ + 1) ^ 3) (stdGaussian E) := by
    refine tame_int (C := 6 * Real.exp 1) (c := 1) (by fun_prop) fun g => ?_
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    have := Real.pow_div_factorial_le_exp (‖g‖ + 1) (by positivity) 3
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this
    rw [show 1 + 1 * ‖g‖ = ‖g‖ + 1 by ring]; linarith
  set K := ∫ g : E, (‖g‖ + 1) ^ 3 ∂(stdGaussian E) with hK
  have K0 : 0 ≤ K := integral_nonneg fun _ => by positivity
  refine ⟨(K + 1) / 2, by positivity, fun {ρ} hρ t ht h1 => ?_⟩
  have := hρ.prob
  have st : √t ≤ 1 := Real.sqrt_le_one.mpr h1
  have s0 := Real.sqrt_nonneg t
  have ss : √t * √t = t := Real.mul_self_sqrt ht
  have low (g : E) : 1 - √t * (‖g‖ + 1) ≤ Zs ρ t (√t • g) := by
    have b1 : ∀ᵐ v ∂ρ, 1 - √t * (‖g‖ + 1) ≤ Real.exp (en t (√t • g) v) := hρ.bd.mono fun v hv => by
      have c1 := (abs_le.mp (en_abs (t := t) (w := √t • g) hv)).1
      rw [norm_smul, Real.norm_of_nonneg s0, abs_of_nonneg ht] at c1
      have c2 := Real.add_one_le_exp (en t (√t • g) v)
      nlinarith
    have := integral_mono_ae (integrable_const _) (hρ.exp_int t (√t • g)) b1
    rwa [integral_const, probReal_univ, one_smul] at this
  have i2 : Integrable (fun g => Zs ρ t (√t • g) ^ 2) (stdGaussian E) := by
    refine obs_int (f := fun w => Zs ρ t w ^ 2) ((Zs_meas_right ρ t).pow_const 2) (C := Real.exp (|t| / 2) ^ 2) (c := 2)
      (fun w => ?_) t
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hρ.Zs_tame t w) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul (1 * ‖w‖)]; congr 2; push_cast; ring
  have key (g : E) : klFun (Zs ρ t (√t • g)) ≤
      Zs ρ t (√t • g) ^ 2 / 2 - Zs ρ t (√t • g) + 1 / 2 + (t * √t) / 2 * (‖g‖ + 1) ^ 3 := by
    refine (kl_le_cube (hρ.Zs_pos _ _) (low g) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, pow_succ √t 2, sq √t, ss]; ring
  have j1 : Integrable (fun g => Zs ρ t (√t • g) ^ 2 / 2 - Zs ρ t (√t • g)) (stdGaussian E) :=
    Integrable.sub (i2.div_const 2) (hρ.Zs_int t)
  have j2 : Integrable (fun g => Zs ρ t (√t • g) ^ 2 / 2 - Zs ρ t (√t • g) + 1 / 2) (stdGaussian E) :=
    j1.fun_add (integrable_const _)
  refine (integral_mono (hρ.kl_int t) (j2.fun_add (hp.const_mul _)) key).trans ?_
  rw [integral_add j2 (hp.const_mul _), integral_add j1 (integrable_const _), integral_sub (i2.div_const 2) (hρ.Zs_int t),
    integral_div, hρ.Zs_one ht, integral_const_mul, ← hK]
  have h2 := hρ.Zs_sq_le ht h1
  have h3 : t ^ 2 ≤ t * √t := by nlinarith [mul_nonneg ht s0]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- The relative entropy is at most the strength times half the final overlap. -/
theorem Ball.As_le (hρ : Ball ρ) {t : ℝ} (ht : 0 ≤ t) : As ρ t ≤ t * qs ρ t / 2 := by
  obtain ⟨C, hC, h⟩ := Ball.As_small (E := E)
  have step {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : As ρ (k * x) ≤ k * (x * qs ρ (k * x) / 2 + C * (x * √x)) := by
    induction k with
    | zero =>
      have := h hρ (t := 0) le_rfl zero_le_one
      simpa using this
    | succ k ih =>
      have k0 : 0 ≤ (k:ℝ) * x := by positivity
      rw [show ((k + 1 : ℕ) : ℝ) * x = k * x + x by push_cast; ring, hρ.As_add k0 hx]
      have h2 : ∫ g, Zs ρ (k * x) (√(k * x) • g) * As (Full.tl ρ (k * x) (√(k * x) • g)) x ∂(stdGaussian E) ≤
          x * qs ρ (k * x) / 2 + C * (x * √x) := by
        have i1 := (hρ.q_int (k * x)).const_mul (x / 2)
        have i2 := (hρ.Zs_int (k * x)).mul_const (C * (x * √x))
        refine (integral_mono (hρ.As_wt_int k0 hx) (i1.fun_add i2) fun g => ?_).trans (le_of_eq ?_)
        · have := mul_le_mul_of_nonneg_left (h (hρ.tl (k * x) (√(k * x) • g)) hx h1) (hρ.Zs_pos (k * x) (√(k * x) • g)).le
          simp only; linarith
        · rw [integral_add i1 i2, integral_const_mul, integral_mul_const, hρ.Zs_one k0, qs]; ring
      have h3 := hρ.qs_mono k0 hx
      have k1 : (0:ℝ) ≤ k := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 hx, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hx) k1]
  have lim : Tendsto (fun k : ℕ => t * qs ρ t / 2 + C * (t * √(t / (k + 1 : ℕ)))) atTop (𝓝 (t * qs ρ t / 2 + C * (t * √0))) := by
    refine tendsto_const_nhds.add ((((Real.continuous_sqrt.tendsto 0).comp ?_).const_mul t).const_mul C)
    exact (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
  have hk0 : (0:ℝ) < (k + 1 : ℕ) := by positivity
  have hk1 : t ≤ (k + 1 : ℕ) := (Nat.le_ceil t).trans (by exact_mod_cast hk.trans (Nat.le_succ k))
  have := step (x := t / (k + 1 : ℕ)) (by positivity) ((div_le_one hk0).mpr hk1) (k + 1)
  rw [mul_div_cancel₀ _ hk0.ne'] at this
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **Growth of the relative entropy.** -/
theorem Ball.slope_ge (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : As ρ t + s * qs ρ t / 2 ≤ As ρ (t + s) := by
  rw [hρ.As_add ht hs]
  have h : ∫ g, s / 2 * (Zs ρ t (√t • g) * ‖mn (Full.tl ρ t (√t • g))‖ ^ 2) ∂(stdGaussian E) ≤
      ∫ g, Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s ∂(stdGaussian E) :=
    integral_mono ((hρ.q_int t).const_mul _) (hρ.As_wt_int ht hs) fun g => by
      have := mul_le_mul_of_nonneg_left ((hρ.tl t (√t • g)).As_ge hs) (hρ.Zs_pos t (√t • g)).le
      simp only; linarith
  rw [integral_const_mul] at h
  rw [show s * qs ρ t / 2 = s / 2 * qs ρ t by ring]; exact add_le_add le_rfl h

theorem Ball.slope_le (hρ : Ball ρ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : As ρ (t + s) ≤ As ρ t + s * qs ρ (t + s) / 2 := by
  rw [hρ.As_add ht hs]
  have h : ∫ g, Zs ρ t (√t • g) * As (Full.tl ρ t (√t • g)) s ∂(stdGaussian E) ≤
      ∫ g, s / 2 * (Zs ρ t (√t • g) * qs (Full.tl ρ t (√t • g)) s) ∂(stdGaussian E) :=
    integral_mono (hρ.As_wt_int ht hs) ((hρ.qs_wt_int ht hs).const_mul _) fun g => by
      have := mul_le_mul_of_nonneg_left ((hρ.tl t (√t • g)).As_le hs) (hρ.Zs_pos t (√t • g)).le
      simp only; linarith
  rw [integral_const_mul, ← hρ.qs_add ht hs] at h
  rw [show s * qs ρ (t + s) / 2 = s / 2 * qs ρ (t + s) by ring]; exact add_le_add le_rfl h

end Full
