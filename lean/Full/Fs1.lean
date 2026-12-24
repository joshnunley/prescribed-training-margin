import Full.Rb3
/-! **From slack to a classifier**: deterministic part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {κ κ' t c : ℝ} {d n : ℕ}

theorem pos_step (a s c : ℝ) : max 0 (a - s * c) ^ 2 ≤ max 0 a ^ 2 - 2 * s * (c * max 0 a) + s ^ 2 * c ^ 2 := by
  have e : max 0 a ^ 2 - 2 * s * (c * max 0 a) + s ^ 2 * c ^ 2 = (max 0 a - s * c) ^ 2 := by ring
  rw [e]
  refine sq_le_sq.mpr ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_trans (by linarith [le_max_right 0 a]) (le_abs_self _))

/-- **Slack gives a feasible point of the ball.** -/
theorem feas {X : Fin n → Ed d} {e : Ed d} (he : ‖e‖ = 1) (H : ∀ y ∈ Sv n, 0 < slk X e κ t y) :
    ∃ x : Ed d, ‖x‖ ≤ 1 ∧ ⟪x, e⟫ = 0 ∧ ∀ i, κ * √(1 + t ^ 2) - t * ⟪X i, e⟫ ≤ ⟪X i, x⟫ := by
  set b : Fin n → ℝ := fun i => κ * √(1 + t ^ 2) - t * ⟪X i, e⟫ with hb
  let C : Set (Ed d) := {x | ‖x‖ ≤ 1 ∧ ⟪x, e⟫ = 0}
  have cC : IsCompact C := by
    refine (isCompact_closedBall (0 : Ed d) 1).of_isClosed_subset (IsClosed.inter (isClosed_le continuous_norm continuous_const) (isClosed_eq (by fun_prop) continuous_const)) fun x hx => ?_
    simpa using hx.1
  let φ : Ed d → ℝ := fun x => ∑ i, max 0 (b i - ⟪X i, x⟫) ^ 2
  obtain ⟨x, hx, hm⟩ := cC.exists_isMinOn ⟨0, by simp [C]⟩ (show Continuous φ by fun_prop).continuousOn
  refine ⟨x, hx.1, hx.2, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨j, hj⟩ := hc
  set r : Fin n → ℝ := fun i => max 0 (b i - ⟪X i, x⟫) with hr
  have r0 (i : Fin n) : 0 ≤ r i := le_max_left _ _
  have rr (i : Fin n) : r i * (b i - ⟪X i, x⟫) = r i ^ 2 := by
    simp only [hr]
    rcases le_total 0 (b i - ⟪X i, x⟫) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have S0 : 0 < ∑ i, r i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, pow_pos (lt_max_of_lt_right (sub_pos.mpr hj)) 2⟩
  set a : Ed d := ∑ i, r i • X i with ha
  -- first order condition
  have first (x' : Ed d) (hx' : x' ∈ C) : ⟪a, x' - x⟫ ≤ 0 := by
    have ea : ⟪a, x' - x⟫ = ∑ i, ⟪X i, x' - x⟫ * r i := by
      rw [ha, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
    set T := ∑ i, ⟪X i, x' - x⟫ ^ 2
    have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have st (s : ℝ) (s0 : 0 < s) (s1 : s ≤ 1) : 2 * ⟪a, x' - x⟫ ≤ s * T := by
      have mem : x + s • (x' - x) ∈ C := by
        refine ⟨?_, ?_⟩
        · have : x + s • (x' - x) = (1 - s) • x + s • x' := by module
          rw [this]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg s0.le, Real.norm_of_nonneg (sub_nonneg.mpr s1)]
          nlinarith [hx.1, hx'.1, sub_nonneg.mpr s1]
        · rw [inner_add_left, real_inner_smul_left, inner_sub_left, hx.2, hx'.2]; ring
      have a1 : φ x ≤ φ (x + s • (x' - x)) := hm mem
      have a2 : φ (x + s • (x' - x)) ≤ φ x - 2 * s * ∑ i, ⟪X i, x' - x⟫ * r i + s ^ 2 * T := by
        simp only [φ, T, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := pos_step (b i - ⟪X i, x⟫) s ⟪X i, x' - x⟫
        rw [inner_add_right, real_inner_smul_right, ← sub_sub]
        exact this
      rw [← ea] at a2
      have a3 : s * (2 * ⟪a, x' - x⟫) ≤ s * (s * T) := by nlinarith
      exact le_of_mul_le_mul_left a3 s0
    have lim : Tendsto (fun s : ℝ => s * T) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s * T) (𝓝 0) (𝓝 (0 * T)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto lim (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun s hs => st s hs.1 hs.2)
    linarith
  -- the residual as a test vector
  set R := √(∑ i, r i ^ 2) with hR
  have R0 : 0 < R := Real.sqrt_pos.mpr S0
  have R2 : R ^ 2 = ∑ i, r i ^ 2 := Real.sq_sqrt S0.le
  have p1 : ‖pef e a‖ ≤ ⟪a, x⟫ := by
    by_cases h0 : ‖pef e a‖ = 0
    · rw [h0]
      have := first 0 ⟨by simp, by simp⟩
      rw [zero_sub, inner_neg_right] at this; linarith
    · have o : ⟪‖pef e a‖⁻¹ • pef e a, e⟫ = 0 := by rw [real_inner_smul_left, pef_e he, mul_zero]
      have := first (‖pef e a‖⁻¹ • pef e a) ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0], o⟩
      rw [inner_sub_right, ← pef_ip o a, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ h0] at this
      linarith
  have p2 : ⟪a, x⟫ = ∑ i, r i * b i - R ^ 2 := by
    rw [R2, ha, sum_inner, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, ← rr i]; ring
  have hy : (WithLp.toLp 2 fun i => R⁻¹ * r i : EuclideanSpace ℝ (Fin n)) ∈ Sv n := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr R0.le) (r0 i), ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp only [mul_pow]
    rw [← Finset.mul_sum, ← R2, ← mul_pow, inv_mul_cancel₀ R0.ne']
  have := H _ hy
  unfold slk at this
  simp only [mul_smul, mul_assoc] at this
  rw [← Finset.smul_sum, ← Finset.mul_sum, ← ha] at this
  have e1 : pef e (R⁻¹ • a) = R⁻¹ • pef e a := by unfold pef; rw [real_inner_smul_left, smul_sub, smul_smul]
  rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr R0.le), ← mul_sub] at this
  have : 0 < ‖pef e a‖ - ∑ i, r i * b i := (mul_pos_iff_of_pos_left (inv_pos.mpr R0)).mp this
  nlinarith [sq_nonneg R]

/-- Open convex set of vectors in the open unit ball with margin above `κ` and inner product with `e` above `c`. -/
def Kv (κ c : ℝ) (X : Fin n → Ed d) (e : Ed d) : Set (Ed d) := {w | ‖w‖ < 1 ∧ (∀ i, κ < ⟪X i, w⟫) ∧ c < ⟪w, e⟫}

/-- **Slack gives a classifier with a larger margin and alignment close to `l(t)`.** -/
theorem kv_ne {X : Fin n → Ed d} {e : Ed d} (he : ‖e‖ = 1) (hκ : κ < κ') (hc : c < ell t) (H : ∀ y ∈ Sv n, 0 < slk X e κ' t y) :
    (Kv κ c X e).Nonempty := by
  obtain ⟨x, x1, x2, x3⟩ := feas he H
  have s0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have s2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  set w : Ed d := (√(1 + t ^ 2))⁻¹ • (t • e + x) with hw
  have wn : ‖w‖ ≤ 1 := by
    rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0, mul_one]
    refine le_of_sq_le_sq ?_ s0.le
    rw [s2, norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm, x2]
    nlinarith [norm_nonneg x]
  have wm (i : Fin n) : κ' ≤ ⟪X i, w⟫ := by
    rw [hw, real_inner_smul_right, inner_add_right, real_inner_smul_right, le_inv_mul_iff₀ s0]; linarith [x3 i]
  have we : ⟪w, e⟫ = ell t := by
    rw [hw, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, x2, ell]; ring
  obtain ⟨s, s1, s2', s3⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ κ < s * κ' ∧ c < s * ell t := by
    have T : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    have a1 : ∀ᶠ s : ℝ in 𝓝[<] 1, κ < s * κ' := (T.mul_const κ').eventually (lt_mem_nhds (by linarith))
    have a2 : ∀ᶠ s : ℝ in 𝓝[<] 1, c < s * ell t := (T.mul_const (ell t)).eventually (lt_mem_nhds (by linarith))
    obtain ⟨s, h1, h2, h3, h4⟩ := (a1.and (a2.and ((T.eventually (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin))).exists
    exact ⟨s, h3, h4, h1, h2⟩
  refine ⟨s • w, ?_, fun i => ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg s1.le]; nlinarith [norm_nonneg w]
  · rw [real_inner_smul_right]; exact s3.1.trans_le (mul_le_mul_of_nonneg_left (wm i) s1.le)
  · rw [real_inner_smul_left, we]; exact s3.2

theorem kv_open (κ c : ℝ) (X : Fin n → Ed d) (e : Ed d) : IsOpen (Kv κ c X e) := by
  refine (isOpen_lt continuous_norm continuous_const).inter (IsOpen.inter ?_ (isOpen_lt (f := fun _ => c) (g := fun w : Ed d => ⟪w, e⟫) continuous_const (by fun_prop)))
  have : {w : Ed d | ∀ i, κ < ⟪X i, w⟫} = ⋂ i, {w | κ < ⟪X i, w⟫} := by ext; simp
  change IsOpen {w : Ed d | ∀ i, κ < ⟪X i, w⟫}
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (f := fun _ => κ) (g := fun w : Ed d => ⟪X i, w⟫) continuous_const (by fun_prop)

/-- Center of mass of the set `Kv`, up to a positive factor. -/
def kbar (κ c : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d := ∫ w in Kv κ c X e, w 

/-- **The rule**: direction of the center of mass of `Kv`. It meets the margin strictly and is well aligned with `e` as soon as `Kv` is not empty. -/
theorem kbar_ok {X : Fin n → Ed d} {e : Ed d} (h0 : 0 ≤ κ) (c0 : 0 ≤ c) (H : (Kv κ c X e).Nonempty) :
    ‖dr (kbar κ c X e)‖ = 1 ∧ (∀ i, κ < ⟪X i, dr (kbar κ c X e)⟫) ∧ c < ⟪dr (kbar κ c X e), e⟫ := by
  set μ : Measure (Ed d) := volume
  set K := Kv κ c X e
  have mK : MeasurableSet K := (kv_open κ c X e).measurableSet
  have fK : μ K < ⊤ := lt_of_le_of_lt (measure_mono fun w hw => mem_ball_zero_iff.mpr hw.1) (measure_ball_lt_top (x := (0 : Ed d)) (r := 1))
  have oK : 0 < μ K := (kv_open κ c X e).measure_pos μ H
  have pK : 0 < μ.real K := ENNReal.toReal_pos oK.ne' fK.ne
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have iw : IntegrableOn (fun w : Ed d => w) K μ := by
    refine Integrable.mono' (g := fun _ => (1:ℝ)) (integrable_const _) measurable_id.aestronglyMeasurable ((ae_restrict_iff' mK).mpr (Eventually.of_forall fun w hw => ?_))
    exact (show ‖w‖ < 1 from hw.1).le
  have low (a : Ed d) (m : ℝ) (hm : ∀ w ∈ K, m < ⟪a, w⟫) : m * μ.real K < ⟪a, kbar κ c X e⟫ := by
    have e1 : ⟪a, kbar κ c X e⟫ = ∫ w in K, ⟪a, w⟫ ∂μ := (integral_inner iw a).symm
    have i1 : IntegrableOn (fun w : Ed d => ⟪a, w⟫) K μ := iw.const_inner a
    have e2 : ⟪a, kbar κ c X e⟫ - m * μ.real K = ∫ w in K, (⟪a, w⟫ - m) ∂μ := by
      rw [integral_sub i1 (integrable_const _), e1, setIntegral_const, smul_eq_mul]; ring
    have : 0 < ∫ w in K, (⟪a, w⟫ - m) ∂μ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' mK).mpr (Eventually.of_forall fun w hw => (sub_pos.mpr (hm w hw)).le)) (i1.sub (integrable_const _))).mpr ?_
      have : K ⊆ Function.support (fun w : Ed d => ⟪a, w⟫ - m) ∩ K := fun w hw => ⟨(sub_pos.mpr (hm w hw)).ne', hw⟩
      exact lt_of_lt_of_le oK (measure_mono this)
    linarith
  have up : ‖kbar κ c X e‖ ≤ μ.real K := by
    have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := K) (f := fun w : Ed d => w) (C := 1) fK (fun w hw => (show ‖w‖ < 1 from hw.1).le)
    rwa [one_mul] at this
  have l1 := low e c fun w hw => by rw [real_inner_comm]; exact hw.2.2
  have k0 : 0 < ⟪e, kbar κ c X e⟫ := lt_of_le_of_lt (by positivity) l1
  have kn : kbar κ c X e ≠ 0 := fun h => by rw [h, inner_zero_right] at k0; exact lt_irrefl _ k0
  have kp := norm_pos_iff.mpr kn
  refine ⟨dr_norm kn, fun i => ?_, ?_⟩
  · have := low (X i) κ fun w hw => hw.2.1 i
    rw [dr, real_inner_smul_right, lt_inv_mul_iff₀ kp]
    nlinarith
  · rw [dr, real_inner_smul_left, real_inner_comm, lt_inv_mul_iff₀ kp]
    nlinarith

/-- The slack moves little when rows and axis move little. -/
theorem slk_near {X X' : Fin n → Ed d} {e e' : Ed d} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) {C ε : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hC : ‖∑ i, y i • X' i‖ ≤ C) (h1 : ‖∑ i, y i • X i - ∑ i, y i • X' i‖ ≤ ε) :
    slk X' e' κ t y - ((1 + |t|) * ε + (2 + |t|) * (C * ‖e - e'‖)) ≤ slk X e κ t y := by
  set a := ∑ i, y i • X i with ha
  set a' := ∑ i, y i • X' i with ha'
  have se (X : Fin n → Ed d) (e : Ed d) : slk X e κ t y = ‖pef e (∑ i, y i • X i)‖ - κ * √(1 + t ^ 2) * ∑ i, y i + t * ⟪∑ i, y i • X i, e⟫ := by
    unfold slk
    rw [sum_inner, Finset.mul_sum, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  have C0 : 0 ≤ C := (norm_nonneg _).trans hC
  have q1 : |⟪a, e⟫ - ⟪a', e'⟫| ≤ ε + C * ‖e - e'‖ := by
    have : ⟪a, e⟫ - ⟪a', e'⟫ = ⟪a - a', e⟫ + ⟪a', e - e'⟫ := by rw [inner_sub_left, inner_sub_right]; ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact h1)) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))))
  have q2 : ‖pef e' a'‖ - ‖pef e a‖ ≤ ε + 2 * (C * ‖e - e'‖) := by
    have e1 : pef e' a' - pef e a = pef e (a' - a) + (⟪a', e - e'⟫ • e + ⟪a', e'⟫ • (e - e')) := by
      unfold pef; rw [inner_sub_left, inner_sub_right]; module
    refine (norm_sub_norm_le _ _).trans ?_
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ((pef_le he _).trans (by rw [norm_sub_rev]; exact h1)) ((norm_add_le _ _).trans ?_))
    rw [norm_smul, norm_smul, he, mul_one, two_mul]
    refine add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (abs_real_inner_le_norm _ _).trans (by rw [he', mul_one]; exact hC)
  have q3 : t * ⟪a', e'⟫ - t * ⟪a, e⟫ ≤ |t| * (ε + C * ‖e - e'‖) := by
    have : t * ⟪a', e'⟫ - t * ⟪a, e⟫ = -(t * (⟪a, e⟫ - ⟪a', e'⟫)) := by ring
    rw [this]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left q1 (abs_nonneg t)
  rw [se, se, ← ha, ← ha']
  linarith
end Full
