import Full.Approx
import Full.Convex
import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-! Gaussian smoothing of bounded densities on the line. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem g1_exp (a : ℝ) : ∫ x, Real.exp (a * x) ∂g1 = Real.exp (a ^ 2 / 2) := by
  have := std_exp_real (E := ℝ) a
  rw [std_real] at this
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem g1_exp_int (a : ℝ) : Integrable (fun x => Real.exp (a * x)) g1 := by
  have := std_exp_int (E := ℝ) a
  rw [std_real] at this
  simpa using this

theorem g1_shift {g : ℝ → ℝ} (hg : Measurable g) (a : ℝ) : ∫ x, g (x + a) ∂g1 = ∫ x, Real.exp (a * x - a ^ 2 / 2) * g x ∂g1 := by
  have := shift_integral (E := ℝ) a (f := g) hg.stronglyMeasurable
  rw [std_real] at this
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem tv_shift {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (a : ℝ) : |∫ x, g (x + a) ∂g1 - ∫ x, g x ∂g1| ≤ 2 * C * |a| := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rcases le_or_gt |a| 1 with h | h
  · have ig : Integrable g g1 := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
    have ie : Integrable (fun x => Real.exp (a * x - a ^ 2 / 2)) g1 := by
      simp_rw [Real.exp_sub]; exact (g1_exp_int a).div_const _
    have ip : Integrable (fun x => Real.exp (a * x - a ^ 2 / 2) * g x) g1 := by
      refine (ie.mul_const C).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
    have ie2 : Integrable (fun x => Real.exp (a * x - a ^ 2 / 2) ^ 2) g1 := by
      have e (x : ℝ) : Real.exp (a * x - a ^ 2 / 2) ^ 2 = Real.exp (2 * a * x) / Real.exp (a ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
      simp_rw [e]; exact (g1_exp_int _).div_const _
    have v1 : ∫ x, Real.exp (a * x - a ^ 2 / 2) ∂g1 = 1 := by
      simp_rw [Real.exp_sub]; rw [integral_div, g1_exp, div_self (Real.exp_pos _).ne']
    have v2 : ∫ x, Real.exp (a * x - a ^ 2 / 2) ^ 2 ∂g1 = Real.exp (a ^ 2) := by
      have e (x : ℝ) : Real.exp (a * x - a ^ 2 / 2) ^ 2 = Real.exp (2 * a * x) / Real.exp (a ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring
      simp_rw [e]; rw [integral_div, g1_exp, ← Real.exp_sub]; congr 1; ring
    set F : ℝ → ℝ := fun x => Real.exp (a * x - a ^ 2 / 2) - 1 with hF
    have iF : Integrable F g1 := int_sub ie (integrable_const 1)
    have iF2 : Integrable (fun x => F x ^ 2) g1 := by
      have : (fun x => F x ^ 2) = fun x => Real.exp (a * x - a ^ 2 / 2) ^ 2 - 2 * Real.exp (a * x - a ^ 2 / 2) + 1 := by funext x; simp only [hF]; ring
      rw [this]; exact (int_sub ie2 (ie.const_mul 2)).fun_add (integrable_const 1)
    have vF : ∫ x, F x ^ 2 ∂g1 = Real.exp (a ^ 2) - 1 := by
      have : (fun x => F x ^ 2) = fun x => Real.exp (a * x - a ^ 2 / 2) ^ 2 - 2 * Real.exp (a * x - a ^ 2 / 2) + 1 := by funext x; simp only [hF]; ring
      rw [this, integral_add (int_sub ie2 (ie.const_mul 2)) (integrable_const 1), integral_sub ie2 (ie.const_mul 2), integral_const_mul, v1, v2]
      simp; ring
    have hs : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
    have h2 : Real.exp (a ^ 2) - 1 ≤ 2 * a ^ 2 := by
      have := Real.abs_exp_sub_one_le (x := a ^ 2) (by rwa [abs_of_nonneg (sq_nonneg _)])
      rw [abs_of_nonneg (sq_nonneg a)] at this
      exact (le_abs_self _).trans this
    have h3 : (∫ x, |F x| ∂g1) ^ 2 ≤ ∫ x, F x ^ 2 ∂g1 := by
      have := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici (Eventually.of_forall fun x => abs_nonneg (F x)) iF.abs
        (by simpa [Function.comp_def, sq_abs] using iF2)
      simpa [sq_abs] using this
    have h4 : ∫ x, |F x| ∂g1 ≤ 2 * |a| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, sq_abs]; linarith [sq_nonneg a]
    rw [g1_shift hg, ← integral_sub ip ig]
    refine abs_integral_le_integral_abs.trans ?_
    have h5 : ∫ x, |Real.exp (a * x - a ^ 2 / 2) * g x - g x| ∂g1 ≤ ∫ x, C * |F x| ∂g1 := by
      refine integral_mono (int_sub ip ig).abs (iF.abs.const_mul C) fun x => ?_
      have : Real.exp (a * x - a ^ 2 / 2) * g x - g x = g x * F x := by simp only [hF]; ring
      simp only
      rw [this, abs_mul]; exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
    rw [integral_const_mul] at h5
    have := mul_le_mul_of_nonneg_left h4 C0
    linarith
  · have h1 := avg_bd (ν := g1) (F := fun x => g (x + a)) fun x => hC _
    have h2 := avg_bd (ν := g1) (F := g) hC
    have h3 := mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ 2 * C)
    exact (abs_sub _ _).trans (by linarith)

/-- A Gaussian variable from two independent ones. -/
theorem g1_mix {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (g1.prod g1).map (fun p : ℝ × ℝ => √s * p.1 + √(1 - s) * p.2) = g1 := by
  have := std_sum (E := ℝ) (a := √s) (b := √(1 - s)) (c := 1) (by rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]; ring)
  rw [std_real] at this
  simpa using this

/-- Convergence of the smoothed function in mean. -/
theorem smooth_lim {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {s : ℕ → ℝ} (s0 : ∀ n, 0 ≤ s n) (s1 : ∀ n, s n ≤ 1)
    (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => ∫ p : ℝ × ℝ, |g (√(s n) * p.1 + √(1 - s n) * p.2) - g p.1| ∂(g1.prod g1)) atTop (𝓝 0) := by
  have ig : Integrable g g1 := Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, h1, h2⟩ := ig.exists_boundedContinuous_integral_sub_le (by positivity : 0 < ε / 4)
  have bφ (x y : ℝ) : |φ x - φ y| ≤ 2 * ‖φ‖ := by
    have h1 := φ.norm_coe_le_norm x
    have h2 := φ.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  have t : Tendsto (fun n => ∫ p : ℝ × ℝ, |φ (√(s n) * p.1 + √(1 - s n) * p.2) - φ p.1| ∂(g1.prod g1)) atTop (𝓝 (∫ _p : ℝ × ℝ, (0:ℝ) ∂(g1.prod g1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖φ‖) (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_abs]
      exact bφ _ _
    · refine Eventually.of_forall fun p => ?_
      have c : Continuous fun s : ℝ => |φ (√s * p.1 + √(1 - s) * p.2) - φ p.1| := by fun_prop
      have := (c.tendsto 1).comp hs
      simpa [Function.comp_def] using this
  rw [integral_zero] at t
  obtain ⟨N, hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  refine ⟨N, fun n hn => ?_⟩
  have i0 : Integrable (fun x => |g x - φ x|) g1 := (int_sub ig h2).abs
  have mix := g1_mix (s0 n) (s1 n)
  have mm : Measurable fun p : ℝ × ℝ => √(s n) * p.1 + √(1 - s n) * p.2 := by fun_prop
  have i1 : Integrable (fun p : ℝ × ℝ => |g (√(s n) * p.1 + √(1 - s n) * p.2) - φ (√(s n) * p.1 + √(1 - s n) * p.2)|) (g1.prod g1) := by
    have := i0; rw [← mix] at this; exact this.comp_measurable mm
  have e1 : ∫ p : ℝ × ℝ, |g (√(s n) * p.1 + √(1 - s n) * p.2) - φ (√(s n) * p.1 + √(1 - s n) * p.2)| ∂(g1.prod g1) = ∫ x, |g x - φ x| ∂g1 := by
    conv_rhs => rw [← mix]
    rw [integral_map mm.aemeasurable (by rw [mix]; exact i0.aestronglyMeasurable)]
  have i2 : Integrable (fun p : ℝ × ℝ => |g p.1 - φ p.1|) (g1.prod g1) := i0.comp_fst g1
  have e2 : ∫ p : ℝ × ℝ, |g p.1 - φ p.1| ∂(g1.prod g1) = ∫ x, |g x - φ x| ∂g1 := by
    rw [integral_fun_fst (fun x => |g x - φ x|)]; simp
  have i3 : Integrable (fun p : ℝ × ℝ => |φ (√(s n) * p.1 + √(1 - s n) * p.2) - φ p.1|) (g1.prod g1) :=
    Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (2 * ‖φ‖) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_abs]
      exact bφ _ _)
  have key : ∫ p : ℝ × ℝ, |g (√(s n) * p.1 + √(1 - s n) * p.2) - g p.1| ∂(g1.prod g1) ≤
      ∫ p : ℝ × ℝ, (|g (√(s n) * p.1 + √(1 - s n) * p.2) - φ (√(s n) * p.1 + √(1 - s n) * p.2)| + |φ (√(s n) * p.1 + √(1 - s n) * p.2) - φ p.1|) +
        |g p.1 - φ p.1| ∂(g1.prod g1) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ((i1.fun_add i3).fun_add i2) (Eventually.of_forall fun p => ?_)
    simp only
    rw [abs_sub_comm (g p.1) (φ p.1)]
    exact (abs_sub_le _ (φ p.1) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  rw [integral_add (i1.fun_add i3) i2, integral_add i1 i3, e1, e2] at key
  have h3 := hN n hn
  simp only [Real.norm_eq_abs] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}

/-- The smoothed channel. -/
def sm (h : S → ℝ → ℝ) (s : ℝ) : S → ℝ → ℝ := fun m x => ∫ z, h m (√s * x + √(1 - s) * z) ∂g1

theorem sm_meas (hm : Measurable (Function.uncurry h)) (s : ℝ) : Measurable (Function.uncurry (sm h s)) := by
  have : StronglyMeasurable fun q : (S × ℝ) × ℝ => h q.1.1 (√s * q.1.2 + √(1 - s) * q.2) :=
    (hm.comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, √s * q.1.2 + √(1 - s) * q.2))).stronglyMeasurable
  exact this.integral_prod_right'.measurable

theorem sm_lip (hm : Measurable (Function.uncurry h)) {C s : ℝ} (hC : ∀ m x, |h m x| ≤ C) (h1 : s < 1) (m : S) (x y : ℝ) :
    |sm h s m x - sm h s m y| ≤ 2 * C * (√s / √(1 - s)) * |x - y| := by
  have b0 : 0 < √(1 - s) := Real.sqrt_pos.mpr (by linarith)
  have hg : Measurable fun z => h m (√s * y + √(1 - s) * z) := hm.comp (by fun_prop : Measurable fun z : ℝ => (m, √s * y + √(1 - s) * z))
  have := tv_shift hg (fun z => hC _ _) (√s / √(1 - s) * (x - y))
  have e (z : ℝ) : √s * y + √(1 - s) * (z + √s / √(1 - s) * (x - y)) = √s * x + √(1 - s) * z := by field_simp; ring
  simp_rw [e] at this
  refine this.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √s / √(1 - s))]; ring

/-- Second approximation: bounded densities by Lipschitz ones. -/
theorem approx_lip {c C : ℝ} (ch : Chan π h) (c0 : 0 < c) (lo : ∀ m x, c ≤ h m x) (hi : ∀ m x, h m x ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ h' Λ, Tam h' c C Λ ∧ Chan π h' ∧ Near π h h' ε := by
  have := ch.prob
  have hm := ch.meas
  have ab (m : S) (x : ℝ) : |h m x| ≤ C := by rw [abs_of_nonneg (c0.le.trans (lo m x))]; exact hi m x
  have im (m : S) {u : ℝ → ℝ} (hu : Measurable u) : Integrable (fun z => h m (u z)) g1 :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable fun z => (m, u z))).aestronglyMeasurable C (Eventually.of_forall fun z => ab _ _)
  have s_lo (s : ℝ) (m : S) (x : ℝ) : c ≤ sm h s m x := avg_lo (im m (by fun_prop)) fun z => lo _ _
  have s_ab (s : ℝ) (m : S) (x : ℝ) : |sm h s m x| ≤ C := avg_bd fun z => ab _ _
  have s_hi (s : ℝ) (m : S) (x : ℝ) : sm h s m x ≤ C := (le_abs_self _).trans (s_ab s m x)
  have hd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : S) : ∫ x, sm h s m x ∂g1 = ∫ x, h m x ∂g1 := by
    have := g1_sum (a := √s) (b := √(1 - s)) (c := 1) (by rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]; ring) (f := h m)
      (hm.comp measurable_prodMk_left) (ab m)
    simp only [one_mul] at this
    exact this.symm
  have s_ch {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Chan π (sm h s) := by
    refine chan_bd ch.prob (sm_meas hm s) (fun m x => c0.le.trans (s_lo s m x)) (s_hi s) ?_
    have i1 : Integrable (fun p : S × ℝ => sm h s p.1 p.2) (π.prod g1) :=
      Integrable.of_bound (sm_meas hm s).aestronglyMeasurable C (Eventually.of_forall fun p => s_ab _ _ _)
    rw [integral_prod _ i1, ← ch.one, show gaussianReal 0 1 = g1 from rfl, integral_prod _ ch.int]
    simp only [hd h0 h1]
  -- the sequence of smoothing parameters
  set s : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 1 + 1) with hs
  have s0 (n : ℕ) : 0 ≤ s n := by
    have : 1 / ((n:ℝ) + 1 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hs]; linarith
  have s1 (n : ℕ) : s n < 1 := by
    have : 0 < 1 / ((n:ℝ) + 1 + 1) := by positivity
    simp only [hs]; linarith
  have st : Tendsto s atTop (𝓝 1) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := h1.const_sub 1
    simp only [sub_zero] at h2
    refine h2.congr fun n => ?_
    simp only [hs]; push_cast; rfl
  set D : ℕ → S → ℝ := fun n m => ∫ p : ℝ × ℝ, |h m (√(s n) * p.1 + √(1 - s n) * p.2) - h m p.1| ∂(g1.prod g1) with hD
  have mj (n : ℕ) : Measurable fun q : S × (ℝ × ℝ) => |h q.1 (√(s n) * q.2.1 + √(1 - s n) * q.2.2) - h q.1 q.2.1| :=
    ((hm.comp (by fun_prop : Measurable fun q : S × (ℝ × ℝ) => (q.1, √(s n) * q.2.1 + √(1 - s n) * q.2.2))).sub
      (hm.comp (by fun_prop : Measurable fun q : S × (ℝ × ℝ) => (q.1, q.2.1)))).abs
  have bj (n : ℕ) (m : S) (p : ℝ × ℝ) : |(|h m (√(s n) * p.1 + √(1 - s n) * p.2) - h m p.1|)| ≤ C + C := by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (ab _ _) (ab _ _))
  have Dm (n : ℕ) : Measurable (D n) := (mj n).stronglyMeasurable.integral_prod_right'.measurable
  have t : Tendsto (fun n => ∫ m, D n m ∂π) atTop (𝓝 (∫ _m, (0:ℝ) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C) (fun n => (Dm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun m => avg_bd (bj n m)) (Eventually.of_forall fun m => ?_)
    exact smooth_lim (hm.comp measurable_prodMk_left) (ab m) s0 (fun n => (s1 n).le) st
  rw [integral_zero] at t
  set M := max 1 C with hM
  have M1 : 1 ≤ M := le_max_left _ _
  obtain ⟨K, hK, hmod⟩ := kt_mod M1 (half_pos hε)
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * (K + 1))))).exists
  have ch' := s_ch (s0 n) (s1 n).le
  refine ⟨sm h (s n), 2 * C * (√(s n) / √(1 - s n)), ⟨c0, s_lo _, fun m => ⟨s_ab _ m, sm_lip hm ab (s1 n) m⟩⟩, ch', ?_⟩
  have near := ch.near ch' M1 hK hmod
  have z1 : ∫ p : S × ℝ, Tt M (h p.1 p.2) ∂(π.prod g1) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun p => tt_low ((hi _ _).trans (le_max_right 1 C)))
  have z2 : ∫ p : S × ℝ, Tt M (sm h (s n) p.1 p.2) ∂(π.prod g1) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun p => tt_low ((s_hi _ _ _).trans (le_max_right 1 C)))
  have z3 : ∫ p : S × ℝ, |h p.1 p.2 - sm h (s n) p.1 p.2| ∂(π.prod g1) ≤ ∫ m, D n m ∂π := by
    have i1 := (int_sub ch.int ch'.int).abs
    rw [integral_prod _ i1]
    refine integral_mono i1.integral_prod_left (Integrable.of_bound (Dm n).aestronglyMeasurable (C + C) (Eventually.of_forall fun m => avg_bd (bj n m))) fun m => ?_
    have i2 : Integrable (fun p : ℝ × ℝ => |h m (√(s n) * p.1 + √(1 - s n) * p.2) - h m p.1|) (g1.prod g1) :=
      Integrable.of_bound ((mj n).comp measurable_prodMk_left).aestronglyMeasurable (C + C) (Eventually.of_forall fun p => bj n m p)
    simp only [hD]
    rw [integral_prod _ i2]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) i2.integral_prod_left (Eventually.of_forall fun x => ?_)
    simp only
    have e : h m x - sm h (s n) m x = ∫ z, h m x - h m (√(s n) * x + √(1 - s n) * z) ∂g1 := by
      rw [integral_sub (integrable_const _) (im m (by fun_prop))]; simp [sm]
    rw [e]
    refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => abs_sub_comm _ _)))
  rw [z1, z2, add_zero, add_zero] at near
  have z4 : K * ∫ p : S × ℝ, |h p.1 p.2 - sm h (s n) p.1 p.2| ∂(π.prod g1) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (z3.trans hn.le) hK).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  intro Y V _ _ τ σ _ _ W hW hW'
  exact (near Y V τ σ W hW hW').trans (by linarith)

/-- **Approximation** of a channel with finite entropy. -/
theorem approx (ch : Chan π h) {ε : ℝ} (hε : 0 < ε) : ∃ h' c C Λ, Tam h' c C Λ ∧ Chan π h' ∧ Near π h h' ε := by
  obtain ⟨h1, c, C, c0, lo, hi, ch1, n1⟩ := approx_bd ch (half_pos hε)
  obtain ⟨h2, Λ, T, ch2, n2⟩ := approx_lip ch1 c0 lo hi (half_pos hε)
  refine ⟨h2, c, C, Λ, T, ch2, ?_⟩
  have := n1.trans n2
  rwa [add_halves] at this

end Full
