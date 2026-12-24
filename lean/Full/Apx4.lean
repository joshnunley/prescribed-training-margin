import Full.Apx3
/-! Gaussian smoothing and moving averages: approximation of bounded densities by smooth ones. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {ε c C Λ : ℝ}

/-- Smoothed channel. -/
theorem sm_chan (ch : Chan π h) (c0 : 0 ≤ c) (lo : ∀ m x, c ≤ h m x) (hi : ∀ m x, h m x ≤ C) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Chan π (sm h s) ∧ (∀ m x, c ≤ sm h s m x) ∧ (∀ m x, sm h s m x ≤ C) := by
  have := ch.prob
  have hm := ch.meas
  have ab (m : S) (x : ℝ) : |h m x| ≤ C := by rw [abs_of_nonneg (c0.trans (lo m x))]; exact hi m x
  have im (m : S) {u : ℝ → ℝ} (hu : Measurable u) : Integrable (fun z => h m (u z)) g1 :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable fun z => (m, u z))).aestronglyMeasurable C (Eventually.of_forall fun z => ab _ _)
  have s_lo (m : S) (x : ℝ) : c ≤ sm h s m x := avg_lo (im m (by fun_prop)) fun z => lo _ _
  have s_ab (m : S) (x : ℝ) : |sm h s m x| ≤ C := avg_bd fun z => ab _ _
  have s_hi (m : S) (x : ℝ) : sm h s m x ≤ C := (le_abs_self _).trans (s_ab m x)
  have hd (m : S) : ∫ x, sm h s m x ∂g1 = ∫ x, h m x ∂g1 := by
    have := g1_sum (a := √s) (b := √(1 - s)) (c := 1) (by rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]; ring) (f := h m) (hm.comp measurable_prodMk_left) (ab m)
    simp only [one_mul] at this
    exact this.symm
  refine ⟨chan_bd ch.prob (sm_meas hm s) (fun m x => c0.trans (s_lo m x)) s_hi ?_, s_lo, s_hi⟩
  have i1 : Integrable (fun p : S × ℝ => sm h s p.1 p.2) (π.prod g1) := Integrable.of_bound (sm_meas hm s).aestronglyMeasurable C (Eventually.of_forall fun p => s_ab _ _)
  rw [integral_prod _ i1, ← ch.one, show gaussianReal 0 1 = g1 from rfl, integral_prod _ ch.int]
  simp only [hd]

/-- **Smoothing converges in mean.** -/
theorem sm_seq (ch : Chan π h) (ab : ∀ m x, |h m x| ≤ C) {s : ℕ → ℝ} (s0 : ∀ n, 0 ≤ s n) (s1 : ∀ n, s n ≤ 1) (st : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => ∫ p : S × ℝ, |h p.1 p.2 - sm h (s n) p.1 p.2| ∂(π.prod g1)) atTop (𝓝 0) := by
  have := ch.prob
  have hm := ch.meas
  have im (m : S) {u : ℝ → ℝ} (hu : Measurable u) : Integrable (fun z => h m (u z)) g1 :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable fun z => (m, u z))).aestronglyMeasurable C (Eventually.of_forall fun z => ab _ _)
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
    exact smooth_lim (hm.comp measurable_prodMk_left) (ab m) s0 s1 st
  rw [integral_zero] at t
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) t
  have i0 : Integrable (fun p : S × ℝ => sm h (s n) p.1 p.2) (π.prod g1) := Integrable.of_bound (sm_meas hm (s n)).aestronglyMeasurable C (Eventually.of_forall fun p => avg_bd fun z => ab _ _)
  have i1 := (int_sub ch.int i0).abs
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

theorem sm_l1 (ch : Chan π h) (ab : ∀ m x, |h m x| ≤ C) (hε : 0 < ε) : ∀ᶠ s in 𝓝[<] (1:ℝ), ∫ p : S × ℝ, |h p.1 p.2 - sm h s p.1 p.2| ∂(π.prod g1) ≤ ε := by
  have t : Tendsto (fun s : ℝ => ∫ p : S × ℝ, |h p.1 p.2 - sm h s p.1 p.2| ∂(π.prod g1)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have a1 : Tendsto u atTop (𝓝 1) := hu.mono_right nhdsWithin_le_nhds
    have a2 : ∀ᶠ n in atTop, u n ∈ Icc (0:ℝ) 1 := by
      filter_upwards [hu.eventually (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))] with n hn; exact ⟨hn.1.le, hn.2.le⟩
    -- modify the sequence outside the interval
    set v : ℕ → ℝ := fun n => max 0 (min (u n) 1) with hv
    have v1 : Tendsto v atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (0:ℝ))).max (a1.min (tendsto_const_nhds (x := (1:ℝ))))
      simpa using this
    refine (sm_seq ch ab (s := v) (fun n => le_max_left _ _) (fun n => max_le zero_le_one (min_le_right _ _)) v1).congr' ?_
    filter_upwards [a2] with n hn
    simp only [hv, min_eq_left hn.2, max_eq_right hn.1, Function.comp_apply]
  exact t.eventually (eventually_le_nhds hε)

/-- Moving average. -/
def mv (e : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0:ℝ)..1, f (x + e * s)
/-- Difference quotient. -/
def dq (e : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (f (x + e) - f x) / e

section
variable {f : ℝ → ℝ} {e : ℝ}
theorem BL.cont (hf : BL f C Λ) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Λ) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hf.nn']; exact hf.lip x y

theorem mv_eq (he : 0 < e) (x : ℝ) : mv e f x = e⁻¹ * ((∫ y in (0:ℝ)..(x + e), f y) - ∫ y in (0:ℝ)..x, f y) ∨ ¬ Continuous f := by
  by_cases hf : Continuous f
  · left
    have := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) f he.ne' x
    rw [mv, this, mul_zero, add_zero, mul_one, smul_eq_mul, intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  · exact Or.inr hf

theorem mv_deriv (hf : Continuous f) (he : 0 < e) (x : ℝ) : HasDerivAt (mv e f) (dq e f x) x := by
  have a (y : ℝ) : HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f y) y := (hf.integral_hasStrictDerivAt 0 y).hasDerivAt
  have b := (((a (x + e)).comp_add_const x e).sub (a x)).const_mul e⁻¹
  have e1 : mv e f = fun y => e⁻¹ * ((∫ t in (0:ℝ)..(y + e), f t) - ∫ t in (0:ℝ)..y, f t) := funext fun y => (mv_eq he y).resolve_right (not_not.mpr hf)
  rw [e1]
  convert! b using 1
  rw [dq, div_eq_inv_mul]

theorem mv_near (hf : BL f C Λ) (he : 0 < e) (x : ℝ) : |mv e f x - f x| ≤ Λ * e := by
  have i : IntervalIntegrable (fun s => f (x + e * s)) volume 0 1 := (hf.cont.comp (by fun_prop)).intervalIntegrable _ _
  have e1 : mv e f x - f x = ∫ s in (0:ℝ)..1, (f (x + e * s) - f x) := by
    rw [intervalIntegral.integral_sub i (continuous_const.intervalIntegrable _ _)]; simp [mv]
  rw [e1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun s => f (x + e * s) - f x) (C := Λ * e) fun s hs => by
    rw [uIoc_of_le zero_le_one] at hs
    refine (hf.lip _ _).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg he.le hs.1.le)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he.le hs.2) hf.nn'
  simpa using this

theorem mv_bl (hf : BL f C Λ) (e : ℝ) : BL (mv e f) C Λ := by
  have i (x : ℝ) : IntervalIntegrable (fun s => f (x + e * s)) volume 0 1 := (hf.cont.comp (by fun_prop)).intervalIntegrable _ _
  constructor
  · intro x
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun s => f (x + e * s)) (C := C) fun s _ => hf.bd _
    simpa [mv] using this
  · intro x y
    have e1 : mv e f x - mv e f y = ∫ s in (0:ℝ)..1, (f (x + e * s) - f (y + e * s)) := by rw [intervalIntegral.integral_sub (i x) (i y)]; rfl
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun s => f (x + e * s) - f (y + e * s)) (C := Λ * |x - y|) fun s _ => by
      refine (hf.lip _ _).trans (le_of_eq ?_); rw [add_sub_add_right_eq_sub]
    simpa using this

theorem dq_bl (hf : BL f C Λ) (he : 0 < e) : BL (dq e f) Λ (2 * Λ / e) := by
  constructor
  · intro x
    rw [dq, abs_div, abs_of_pos he, div_le_iff₀ he]
    refine (hf.lip _ _).trans (le_of_eq ?_); rw [add_sub_cancel_left, abs_of_pos he]
  · intro x y
    have e1 : dq e f x - dq e f y = ((f (x + e) - f (y + e)) - (f x - f y)) / e := by unfold dq; ring
    rw [e1, abs_div, abs_of_pos he, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) he.le
    have a1 := hf.lip (x + e) (y + e)
    rw [add_sub_add_right_eq_sub] at a1
    linarith [hf.lip x y]

theorem dq_deriv {f1 : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f1 x) x) (x : ℝ) : HasDerivAt (dq e f) (dq e f1 x) x :=
  (((hd (x + e)).comp_add_const x e).sub (hd x)).div_const e
end

theorem mv_meas (hm : Measurable (Function.uncurry h)) (e : ℝ) : Measurable (Function.uncurry fun m => mv e (h m)) := by
  have : StronglyMeasurable fun q : (S × ℝ) × ℝ => h q.1.1 (q.1.2 + e * q.2) := (hm.comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, q.1.2 + e * q.2))).stronglyMeasurable
  have h1 := (this.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
  have e1 : (Function.uncurry fun m => mv e (h m)) = fun q : S × ℝ => ∫ s in Ioc (0:ℝ) 1, h q.1 (q.2 + e * s) := by
    funext q; exact intervalIntegral.integral_of_le zero_le_one
  rw [e1]; exact h1
theorem dq_meas (hm : Measurable (Function.uncurry h)) (e : ℝ) : Measurable (Function.uncurry fun m => dq e (h m)) :=
  ((hm.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, q.2 + e))).sub hm).div_const e
end Full
