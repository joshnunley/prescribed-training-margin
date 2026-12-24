import Full.Tst
/-! **Trigonometric tests** which single out the largest overlap. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {φ : ℝ → ℝ} {p l : ℝ} {A : Set S}

/-- Cosine or sine. -/
structure Tf (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  bd : ∀ x, |φ x| ≤ 1
  mean : ∀ a b : ℝ, ∫ z, φ (a + b * z) ∂g1 = φ a * Real.exp (-b ^ 2 / 2)

theorem g1_trig (b : ℝ) : ∫ z, Real.cos (b * z) ∂g1 = Real.exp (-b ^ 2 / 2) ∧ ∫ z, Real.sin (b * z) ∂g1 = 0 := by
  have H := cf_g1 b
  have i : Integrable (fun x : ℝ => Complex.exp (((b * x : ℝ) : ℂ) * Complex.I)) g1 := by
    refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ => Complex.exp (((b * x : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have r : Complex.exp (-(b ^ 2 : ℝ) / 2) = ((Real.exp (-b ^ 2 / 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [r] at H
  constructor
  · have a := congrArg Complex.re H
    rw [Complex.ofReal_re] at a
    rw [← a]
    refine Eq.trans ?_ (integral_re i)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (Complex.exp_ofReal_mul_I_re _).symm
  · have a := congrArg Complex.im H
    rw [Complex.ofReal_im] at a
    rw [← a]
    refine Eq.trans ?_ (integral_im i)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (Complex.exp_ofReal_mul_I_im _).symm

theorem cs_int (b : ℝ) : Integrable (fun z : ℝ => Real.cos (b * z)) g1 ∧ Integrable (fun z : ℝ => Real.sin (b * z)) g1 :=
  ⟨Integrable.of_bound (by fun_prop : Continuous fun z : ℝ => Real.cos (b * z)).aestronglyMeasurable 1 (Eventually.of_forall fun z => Real.abs_cos_le_one _),
    Integrable.of_bound (by fun_prop : Continuous fun z : ℝ => Real.sin (b * z)).aestronglyMeasurable 1 (Eventually.of_forall fun z => Real.abs_sin_le_one _)⟩

theorem Tf.cos : Tf Real.cos := by
  refine ⟨Real.continuous_cos, Real.abs_cos_le_one, fun a b => ?_⟩
  simp_rw [Real.cos_add]
  rw [integral_sub ((cs_int b).1.const_mul _) ((cs_int b).2.const_mul _), integral_const_mul, integral_const_mul, (g1_trig b).1, (g1_trig b).2, mul_zero, sub_zero]

theorem Tf.sin : Tf Real.sin := by
  refine ⟨Real.continuous_sin, Real.abs_sin_le_one, fun a b => ?_⟩
  simp_rw [Real.sin_add]
  rw [integral_add ((cs_int b).1.const_mul _) ((cs_int b).2.const_mul _), integral_const_mul, integral_const_mul, (g1_trig b).1, (g1_trig b).2, mul_zero, add_zero]

/-- Transform of the channel over a set of marks. -/
def kt (π : Measure S) (h : S → ℝ → ℝ) (φ : ℝ → ℝ) (A : Set S) (t : ℝ) : ℝ := ∫ p : S × ℝ, A.indicator 1 p.1 * h p.1 p.2 * φ (t * p.2) ∂(π.prod g1)
/-- The same with the Gaussian factor removed. -/
def ltr (π : Measure S) (h : S → ℝ → ℝ) (φ : ℝ → ℝ) (A : Set S) (t : ℝ) : ℝ := Real.exp (t ^ 2 / 2) * kt π h φ A t

theorem ind_le (x : S) : |A.indicator (1 : S → ℝ) x| ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem ind_meas (mA : MeasurableSet A) : Measurable fun q : S × ℝ => A.indicator (1 : S → ℝ) q.1 := (measurable_one.indicator mA).comp measurable_fst

theorem kt_meas (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) (t : ℝ) : Measurable fun p : S × ℝ => A.indicator 1 p.1 * h p.1 p.2 * φ (t * p.2) :=
  ((ind_meas mA).mul ch.meas).mul (T.cont.measurable.comp (by fun_prop))

theorem kt_le (ch : Chan π h) (T : Tf φ) (t : ℝ) (p : S × ℝ) : ‖A.indicator 1 p.1 * h p.1 p.2 * φ (t * p.2)‖ ≤ h p.1 p.2 := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (ch.nn _ _)]
  calc _ ≤ 1 * h p.1 p.2 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (ind_le _) (ch.nn _ _)) (T.bd _) (norm_nonneg _) (by have := ch.nn p.1 p.2; positivity)
    _ = _ := by ring

theorem kt_cont (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) : Continuous (kt π h φ A) := by
  have c := T.cont
  exact continuous_of_dominated (fun t => (kt_meas ch T mA t).aestronglyMeasurable) (fun t => Eventually.of_forall fun p => kt_le ch T t p) ch.int (Eventually.of_forall fun p => by fun_prop)

theorem ltr_cont (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) : Continuous (ltr π h φ A) := by
  have := kt_cont ch T mA
  unfold ltr; fun_prop

theorem ltr_par (hφ : (∀ x, φ (-x) = φ x) ∨ (∀ x, φ (-x) = -φ x)) (t : ℝ) :
    |ltr π h φ A (-t) - ltr π h φ A 0| = |ltr π h φ A t - ltr π h φ A 0| := by
  have e (s : ℝ) (p : S × ℝ) : φ (-t * p.2) = φ (-(t * p.2)) := by rw [neg_mul]
  rcases hφ with H | H
  · have : kt π h φ A (-t) = kt π h φ A t := integral_congr_ae (Eventually.of_forall fun p => by simp only; rw [neg_mul, H])
    unfold ltr; rw [this, neg_sq]
  · have a : kt π h φ A (-t) = -kt π h φ A t := by
      unfold kt; rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; rw [neg_mul, H, mul_neg])
    have z : φ 0 = 0 := by have := H 0; rw [neg_zero] at this; linarith
    have b : kt π h φ A 0 = 0 := by unfold kt; simp [z]
    unfold ltr; rw [a, b, neg_sq, mul_zero, sub_zero, sub_zero, mul_neg, abs_neg]

/-- The test function belonging to a frequency. -/
def tf (φ : ℝ → ℝ) (A : Set S) (w : ℝ) : S → ℝ → ℝ := fun m u => A.indicator 1 m * φ (w * u)

theorem tf_meas (T : Tf φ) (mA : MeasurableSet A) (w : ℝ) : Measurable (Function.uncurry (tf φ A w)) :=
  (ind_meas mA).mul (T.cont.measurable.comp (by fun_prop : Measurable fun q : S × ℝ => w * q.2))

theorem tf_le (T : Tf φ) (w : ℝ) (m : S) (u : ℝ) : |tf φ A w m u| ≤ 1 := by
  unfold tf; rw [abs_mul]; exact mul_le_one₀ (ind_le _) (abs_nonneg _) (T.bd _)

theorem cc_tf (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) (w : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) : cc π h (tf φ A w) r = Real.exp (-w ^ 2 / 2) * ltr π h φ A (w * r) := by
  have := ch.prob
  have mt : Measurable fun p : S × (ℝ × ℝ) => h p.1 p.2.1 * tf φ A w p.1 (r * p.2.1 + √(1 - r ^ 2) * p.2.2) :=
    (ch.meas.comp (by fun_prop : Measurable fun q : S × (ℝ × ℝ) => (q.1, q.2.1))).mul ((tf_meas T mA w).comp (by fun_prop : Measurable fun p : S × (ℝ × ℝ) => (p.1, r * p.2.1 + √(1 - r ^ 2) * p.2.2)))
  have mp := (measurePreserving_prodAssoc π g1 g1).symm MeasurableEquiv.prodAssoc
  have mp' : MeasurePreserving (fun q : (S × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) ((π.prod g1).prod g1) (π.prod (g1.prod g1)) := measurePreserving_prodAssoc π g1 g1
  have i0 : Integrable (fun q : (S × ℝ) × ℝ => h q.1.1 q.1.2 * tf φ A w q.1.1 (r * q.1.2 + √(1 - r ^ 2) * q.2)) ((π.prod g1).prod g1) := by
    refine (ch.int.comp_fst g1).mono' (mt.comp mp'.measurable).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (ch.nn _ _)]
    exact mul_le_of_le_one_right (ch.nn _ _) (tf_le T w _ _)
  have e1 : cc π h (tf φ A w) r = ∫ q : (S × ℝ) × ℝ, h q.1.1 q.1.2 * tf φ A w q.1.1 (r * q.1.2 + √(1 - r ^ 2) * q.2) ∂((π.prod g1).prod g1) := by
    unfold cc; rw [← mp'.map_eq, integral_map mp'.measurable.aemeasurable mt.aestronglyMeasurable]
  rw [e1, integral_prod _ i0, ltr, kt, ← mul_assoc, ← Real.exp_add, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [tf]
  have e2 (z : ℝ) : h q.1 q.2 * (A.indicator 1 q.1 * φ (w * (r * q.2 + √(1 - r ^ 2) * z))) = h q.1 q.2 * A.indicator 1 q.1 * φ (w * r * q.2 + w * √(1 - r ^ 2) * z) := by
    rw [mul_assoc]; congr 3; ring
  simp_rw [e2]
  rw [integral_const_mul, T.mean, mul_pow w, Real.sq_sqrt (by linarith)]
  have e3 : -w ^ 2 / 2 + (w * r) ^ 2 / 2 = -(w ^ 2 * (1 - r ^ 2)) / 2 := by ring
  rw [e3, neg_mul_eq_neg_mul]; ring

/-- First point of `[0, T]` where the distance from the value at zero is largest. -/
theorem fpick {L : ℝ → ℝ} (hL : Continuous L) {T : ℝ} (hT : 0 < T) (hne : L T ≠ L 0) : ∃ t0, 0 < t0 ∧ L t0 ≠ L 0 ∧ ∀ t, 0 ≤ t → t < t0 → |L t - L 0| < |L t0 - L 0| := by
  have cg : Continuous fun t => |L t - L 0| := by fun_prop
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_rfl, hT.le⟩ : (Icc 0 T).Nonempty) cg.continuousOn
  have hK : IsCompact (Icc 0 T ∩ {t | |L m - L 0| ≤ |L t - L 0|}) := isCompact_Icc.inter_right (isClosed_le continuous_const cg)
  obtain ⟨t0, ht0, hmin⟩ := hK.exists_isLeast ⟨m, hm, le_refl |L m - L 0|⟩
  have hp : 0 < |L m - L 0| := (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (hmax ⟨hT.le, le_rfl⟩)
  have h1 : |L m - L 0| ≤ |L t0 - L 0| := ht0.2
  have n0 : L t0 ≠ L 0 := fun e => by rw [e, sub_self, abs_zero] at h1; linarith
  refine ⟨t0, ht0.1.1.lt_of_ne fun e => n0 (by rw [← e]), n0, fun t h0 ht => ?_⟩
  by_contra hc
  exact absurd (hmin ⟨⟨h0, ht.le.trans ht0.1.2⟩, h1.trans (not_lt.mp hc)⟩) (not_le.mpr ht)

/-- A continuous function is small up to a multiple of a function which vanishes only where it vanishes. -/
theorem cmpt_bd {K : Set ℝ} (hK : IsCompact K) {G U : ℝ → ℝ} (cG : ContinuousOn G K) (cU : ContinuousOn U K) (hU : ∀ x ∈ K, 0 ≤ U x) (h : ∀ x ∈ K, U x = 0 → G x ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ 0, ∀ x ∈ K, G x ≤ ε + A * U x := by
  obtain ⟨Z, hZ, hZ'⟩ : ∃ Z : Set ℝ, IsCompact Z ∧ Z = K ∩ G ⁻¹' Ici ε := ⟨_, (cG.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici |> fun c => hK.of_isClosed_subset c inter_subset_left), rfl⟩
  rcases Z.eq_empty_or_nonempty with e | ne
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    by_contra hc
    have : x ∈ Z := by rw [hZ']; exact ⟨hx, by simp only [zero_mul, add_zero, not_le] at hc; exact hc.le⟩
    rw [e] at this; exact this
  · have s : Z ⊆ K := by rw [hZ']; exact inter_subset_left
    obtain ⟨a, ha, ha'⟩ := hZ.exists_isMinOn ne (cU.mono s)
    obtain ⟨b, hb, hb'⟩ := hZ.exists_isMaxOn ne (cG.mono s)
    have u0 : 0 < U a := (hU a (s ha)).lt_of_ne fun e => by
      have h1 := h a (s ha) e.symm
      have h2 : ε ≤ G a := by rw [hZ'] at ha; exact ha.2
      linarith
    refine ⟨|G b| / U a, by positivity, fun x hx => ?_⟩
    by_cases hz : x ∈ Z
    · have h1 : G x ≤ G b := hb' hz
      have h2 : U a ≤ U x := ha' hz
      have h3 : |G b| ≤ |G b| / U a * U x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ u0]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith [le_abs_self (G b)]
    · have h1 : G x < ε := by
        by_contra hc
        exact hz (by rw [hZ']; exact ⟨hx, not_lt.mp hc⟩)
      have := mul_nonneg (div_nonneg (abs_nonneg (G b)) u0.le) (hU x hx)
      linarith

/-- **Selection of the extreme overlap** by one test function. -/
theorem sel_ov {f G : ℝ → ℝ} (cf : ContinuousOn f (Icc (-1) 1)) (cG : ContinuousOn G (Icc (-1) 1)) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hf : ∀ r ∈ Icc (-p) p, f r ≤ f p) (hG : ∀ r ∈ Icc (-p) p, f r = f p → G r ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ r ∈ Icc (-1:ℝ) 1, G r ≤ ε + A * (f p - f r) + B * max (|r| - p) 0 := by
  set c : ℝ → ℝ := fun r => max (-p) (min r p) with hc
  have cc : Continuous c := by fun_prop
  have mc (r : ℝ) : c r ∈ Icc (-p) p := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have mc' (r : ℝ) : c r ∈ Icc (-1:ℝ) 1 := ⟨by linarith [(mc r).1], by linarith [(mc r).2]⟩
  have cfc : Continuous fun r => f (c r) := continuousOn_univ.mp (cf.comp cc.continuousOn fun r _ => mc' r)
  have cW : Continuous fun r : ℝ => max (|r| - p) 0 := by fun_prop
  have ec {r : ℝ} (h : max (|r| - p) 0 = 0) : c r = r ∧ r ∈ Icc (-p) p := by
    have h1 : |r| ≤ p := by have := le_max_left (|r| - p) 0; linarith
    have h2 := abs_le.mp h1
    exact ⟨by simp only [hc]; rw [min_eq_left h2.2, max_eq_right h2.1], h2⟩
  obtain ⟨A, A0, hA⟩ := cmpt_bd isCompact_Icc cG (U := fun r => (f p - f (c r)) + max (|r| - p) 0) ((continuous_const.sub cfc).add cW).continuousOn
    (fun r _ => add_nonneg (sub_nonneg.mpr (hf _ (mc r))) (le_max_right _ _)) (fun r _ hU => by
      have h1 := sub_nonneg.mpr (hf _ (mc r))
      have h2 : 0 ≤ max (|r| - p) 0 := le_max_right _ _
      obtain ⟨e1, e2⟩ := ec (r := r) (by linarith)
      refine hG r e2 ?_
      rw [e1] at hU h1; linarith) (half_pos hε)
  obtain ⟨B, B0, hB⟩ := cmpt_bd isCompact_Icc (G := fun r => |f r - f (c r)|) (U := fun r => max (|r| - p) 0) (cf.sub cfc.continuousOn).abs cW.continuousOn
    (fun r _ => le_max_right _ _) (fun r _ hU => by rw [(ec hU).1, sub_self, abs_zero]) (show 0 < ε / (2 * (A + 1)) by positivity)
  refine ⟨A, A0, A * B + A, by positivity, fun r hr => ?_⟩
  have h1 := hA r hr
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB r hr)) A0
  have h3 : A * (ε / (2 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith
end Full
