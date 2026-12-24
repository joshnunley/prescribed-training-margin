import Full.Gi5
/-! **The scalar conditional mean** `b ↦ E[G | M = m, B = b]` is continuous and strictly increasing, and `b ↦ E[χ(m, G) | M = m, B = b]` is continuous: as functions of `b` the conditional laws form
an exponential family. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {F g : ℝ → ℝ} {p a b c : ℝ}

/-- Natural parameter. -/
def np (p b : ℝ) : ℝ := √p / √(1 - p) * b

theorem np_shift (h1 : p < 1) (z : ℝ) : √p * b + √(1 - p) * z = √(1 - p) * (z + np p b) := by
  have s1 : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold np; field_simp; ring

theorem np_mono (h0 : 0 < p) (h1 : p < 1) : StrictMono (np p) := fun x y h => by
  have s0 := Real.sqrt_pos.mpr h0
  have s1 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  unfold np; exact mul_lt_mul_of_pos_left h (by positivity)

theorem np_cont : Continuous (np p) := by unfold np; fun_prop

/-- The average with a shift, as an average with an exponential weight. -/
theorem ef_eq (mF : Measurable F) (h1 : p < 1) (b : ℝ) : ∫ z, F (√p * b + √(1 - p) * z) ∂g1 = Real.exp (-(np p b ^ 2 / 2)) * ∫ z, Real.exp (np p b * z) * F (√(1 - p) * z) ∂g1 := by
  have m : Measurable fun z => F (√(1 - p) * z) := mF.comp (by fun_prop)
  have e := g1_shift m (np p b)
  simp only [np_shift h1]
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem ef_good (mF : Measurable F) (iF : Integrable F g1) (h0 : 0 < p) (h1 : p < 1) : ∀ᵐ b ∂g1, Integrable (fun z => Real.exp (np p b * z) * F (√(1 - p) * z)) g1 := by
  have a := ((mix_mp h0.le h1.le).integrable_comp_of_integrable iF).prod_right_ae
  refine a.mono fun b hb => ?_
  have m : Measurable fun z => F (√(1 - p) * z) := mF.comp (by fun_prop)
  have hb' : Integrable (fun z => F (√(1 - p) * (z + np p b))) g1 := hb.congr (Eventually.of_forall fun z => by simp only [Function.comp_apply]; rw [np_shift h1])
  have c := (shift_int m (np p b) hb').const_mul (Real.exp (np p b ^ 2 / 2))
  refine c.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem exp_btw {a1 a2 : ℝ} (h1 : a1 ≤ a) (h2 : a ≤ a2) (z : ℝ) : Real.exp (a * z) ≤ Real.exp (a1 * z) + Real.exp (a2 * z) := by
  rcases le_total 0 z with h | h
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 h)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h1 h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- Exponential weights are integrable. -/
theorem ef_int (mF : Measurable F) (iF : Integrable F g1) (h0 : 0 < p) (h1 : p < 1) (a : ℝ) : Integrable (fun z => Real.exp (a * z) * F (√(1 - p) * z)) g1 := by
  have s0 := Real.sqrt_pos.mpr h0
  have s1 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  have G := ef_good mF iF h0 h1
  set b := √(1 - p) / √p * a with hb
  have eb : np p b = a := by rw [hb, np]; field_simp
  obtain ⟨b1, l1, i1⟩ := ((frequently_ae_iff.mpr (g1_Iio b).ne').and_eventually G).exists
  obtain ⟨b2, l2, i2⟩ := ((frequently_ae_iff.mpr (g1_Ioi b).ne').and_eventually G).exists
  have a1 := (np_mono h0 h1 l1).le
  have a2 := (np_mono h0 h1 l2).le
  rw [eb] at a1 a2
  have m : Measurable fun z => F (√(1 - p) * z) := mF.comp (by fun_prop)
  refine Integrable.mono' (i1.norm.add i2.norm) (by fun_prop) (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (exp_btw a1 a2 z) (abs_nonneg _)

theorem ef_cont (mF : Measurable F) (iF : Integrable F g1) (h0 : 0 < p) (h1 : p < 1) : Continuous fun a => ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 := by
  have m : Measurable fun z => F (√(1 - p) * z) := mF.comp (by fun_prop)
  refine continuous_iff_continuousAt.mpr fun a0 => ?_
  have i1 := ef_int mF iF h0 h1 (a0 - 1)
  have i2 := ef_int mF iF h0 h1 (a0 + 1)
  refine continuousAt_of_dominated (Eventually.of_forall fun a => by fun_prop) ?_ (i1.norm.add i2.norm) (Eventually.of_forall fun z => by fun_prop)
  filter_upwards [Icc_mem_nhds (show a0 - 1 < a0 by linarith) (show a0 < a0 + 1 by linarith)] with a ha
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (exp_btw ha.1 ha.2 z) (abs_nonneg _)

theorem ef_shift_cont (mF : Measurable F) (iF : Integrable F g1) (h0 : 0 < p) (h1 : p < 1) : Continuous fun b => ∫ z, F (√p * b + √(1 - p) * z) ∂g1 := by
  simp only [ef_eq mF h1]
  have := (ef_cont mF iF h0 h1).comp (np_cont (p := p))
  have k : Continuous (np p) := np_cont
  exact (by fun_prop : Continuous fun b => Real.exp (-(np p b ^ 2 / 2))).mul this

/-- Positive weights have a positive average. -/
theorem ef_pos (mF : Measurable F) (n0 : ∀ x, 0 ≤ F x) (iF : Integrable F g1) (pF : 0 < ∫ x, F x ∂g1) (h0 : 0 < p) (h1 : p < 1) (a : ℝ) :
    0 < ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 ∧ 0 < g1 (Function.support fun z => F (√(1 - p) * z)) := by
  have m : Measurable fun z => F (√(1 - p) * z) := mF.comp (by fun_prop)
  have S : 0 < g1 (Function.support fun z => F (√(1 - p) * z)) := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have z0 : ∀ᵐ z ∂g1, F (√(1 - p) * z) = 0 := by
      rw [ae_iff]; exact hz
    have e : ∫ x, F x ∂g1 = 0 := by
      have k : Integrable (fun q : ℝ × ℝ => F (√p * q.1 + √(1 - p) * q.2)) (g1.prod g1) := (mix_mp h0.le h1.le).integrable_comp_of_integrable iF
      rw [← (mpint (mix_mp h0.le h1.le) mF).2, integral_prod _ k]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
      simp only [Pi.zero_apply]
      rw [ef_eq mF h1 b, integral_eq_zero_of_ae (z0.mono fun z hz => by simp only [hz, mul_zero, Pi.zero_apply]), mul_zero]
    exact pF.ne' e
  refine ⟨(integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (n0 _)) (ef_int mF iF h0 h1 a)).mpr (S.trans_le (measure_mono fun z hz => ?_)), S⟩
  exact mul_ne_zero (Real.exp_pos _).ne' hz

/-- **The mean of an exponential family is strictly increasing.** -/
theorem ef_mono (mF : Measurable F) (n0 : ∀ x, 0 ≤ F x) (iF : Integrable F g1) (jF : Integrable (fun x => x * F x) g1) (pF : 0 < ∫ x, F x ∂g1) (h0 : 0 < p) (h1 : p < 1) :
    StrictMono fun a => (∫ z, Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1) / ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 := by
  intro a a' haa
  have s1 : 0 < √(1 - p) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨D, S⟩ := ef_pos mF n0 iF pF h0 h1 a
  obtain ⟨D', -⟩ := ef_pos mF n0 iF pF h0 h1 a'
  have i (a : ℝ) := ef_int mF iF h0 h1 a
  have j (a : ℝ) := ef_int (F := fun x => x * F x) (by fun_prop) jF h0 h1 a
  simp only
  set c := (∫ z, Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1) / ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 with hc
  rw [lt_div_iff₀ D']
  have e0 : ∫ z, Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1 - c * ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 = 0 := by rw [hc, div_mul_cancel₀ _ D.ne', sub_self]
  set k := Real.exp ((a' - a) * (c / √(1 - p))) with hk
  have key : 0 < ∫ z, (√(1 - p) * z - c) * (Real.exp (a' * z) - k * Real.exp (a * z)) * F (√(1 - p) * z) ∂g1 := by
    have ii : Integrable (fun z => (√(1 - p) * z - c) * (Real.exp (a' * z) - k * Real.exp (a * z)) * F (√(1 - p) * z)) g1 := by
      have := ((j a').sub ((i a').const_mul c)).sub (((j a).sub ((i a).const_mul c)).const_mul k)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]; ring
    have fac (z : ℝ) : Real.exp (a' * z) - k * Real.exp (a * z) = Real.exp (a * z) * (Real.exp ((a' - a) * z) - k) := by
      have : Real.exp (a * z) * Real.exp ((a' - a) * z) = Real.exp (a' * z) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_sub, this, mul_comm k]
    have sg (z : ℝ) (hz : z ≠ c / √(1 - p)) : 0 < (√(1 - p) * z - c) * (Real.exp (a' * z) - k * Real.exp (a * z)) := by
      rw [fac]
      have t : 0 < a' - a := by linarith
      rcases lt_or_gt_of_ne hz with h | h
      · have u1 : √(1 - p) * z - c < 0 := by rw [lt_div_iff₀ s1] at h; linarith
        have u2 : Real.exp ((a' - a) * z) - k < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h t))
        exact mul_pos_of_neg_of_neg u1 (mul_neg_of_pos_of_neg (Real.exp_pos _) u2)
      · have u1 : 0 < √(1 - p) * z - c := by rw [div_lt_iff₀ s1] at h; linarith
        have u2 : 0 < Real.exp ((a' - a) * z) - k := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h t))
        exact mul_pos u1 (mul_pos (Real.exp_pos _) u2)
    refine (integral_pos_iff_support_of_nonneg (fun z => ?_) ii).mpr ?_
    · by_cases hz : z = c / √(1 - p)
      · have : √(1 - p) * z - c = 0 := by rw [hz]; field_simp; ring
        simp [this]
      · exact mul_nonneg (sg z hz).le (n0 _)
    · have : NullSingletonClass g1 := nullSingletonClass_gaussianReal one_ne_zero
      have z1 : g1 {c / √(1 - p)} = 0 := measure_singleton _
      have : g1 (Function.support fun z => F (√(1 - p) * z)) ≤ g1 (Function.support (fun z => (√(1 - p) * z - c) * (Real.exp (a' * z) - k * Real.exp (a * z)) * F (√(1 - p) * z)) ∪ {c / √(1 - p)}) := by
        refine measure_mono fun z hz => ?_
        by_cases hz' : z = c / √(1 - p)
        · exact Or.inr hz'
        · exact Or.inl (mul_ne_zero (sg z hz').ne' hz)
      have := this.trans (measure_union_le _ _)
      rw [z1, add_zero] at this
      exact S.trans_le this
  have e1 : ∫ z, (√(1 - p) * z - c) * (Real.exp (a' * z) - k * Real.exp (a * z)) * F (√(1 - p) * z) ∂g1 =
      (∫ z, Real.exp (a' * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1 - c * ∫ z, Real.exp (a' * z) * F (√(1 - p) * z) ∂g1) -
        k * (∫ z, Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1 - c * ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1) := by
    have u (a : ℝ) : ∫ z, (Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) - c * (Real.exp (a * z) * F (√(1 - p) * z))) ∂g1 = ∫ z, Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) ∂g1 - c * ∫ z, Real.exp (a * z) * F (√(1 - p) * z) ∂g1 := by
      rw [integral_sub (j a) ((i a).const_mul c), integral_const_mul]
    have w (a : ℝ) : Integrable (fun z => Real.exp (a * z) * (√(1 - p) * z * F (√(1 - p) * z)) - c * (Real.exp (a * z) * F (√(1 - p) * z))) g1 := (j a).sub ((i a).const_mul c)
    rw [← u a', ← u a, ← integral_const_mul, ← integral_sub (w a') ((w a).const_mul k)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e1, e0, mul_zero, sub_zero] at key
  linarith
end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ : S → ℝ → ℝ} {p K : ℝ} [Fintype S] [MeasurableSingletonClass S]

/-- `E[χ(M, G) | M = m, B = b]`. -/
def Kc (h χ : S → ℝ → ℝ) (p : ℝ) (m : S) (b : ℝ) : ℝ := sm (hx h χ) p m b / sm h p m b

theorem sm_pos (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) (m : S) (b : ℝ) : 0 < sm h p m b := by
  have e := ef_eq (F := h m) (M.meas m) h1 b
  unfold sm; rw [e]
  exact mul_pos (Real.exp_pos _) (ef_pos (M.meas m) (M.nn m) (M.h_int m) (by rw [M.one m]; exact one_pos) h0 h1 _).1

/-- **`E[G | M = m, B = b]` is strictly increasing in `b`.** -/
theorem Rc_smono (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) (m : S) : StrictMono (Rc h p m) := by
  have a := (ef_mono (M.meas m) (M.nn m) (M.h_int m) (M.m1_int m) (by rw [M.one m]; exact one_pos) h0 h1).comp (np_mono h0 h1)
  have e : Rc h p m = (fun a => (∫ z, Real.exp (a * z) * (√(1 - p) * z * h m (√(1 - p) * z)) ∂g1) / ∫ z, Real.exp (a * z) * h m (√(1 - p) * z) ∂g1) ∘ np p := by
    funext b
    have mh := M.meas m
    have e1 := ef_eq (F := h m) mh h1 b
    have e2 := ef_eq (F := fun x => x * h m x) (by fun_prop) h1 b
    simp only [Function.comp_apply]
    rw [Rc]
    unfold sm m1f
    rw [e1, e2, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [e]; exact a

theorem Rc_cont (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) (m : S) : Continuous (Rc h p m) := by
  have mh := M.meas m
  have a := ef_shift_cont (F := fun x => x * h m x) (by fun_prop) (M.m1_int m) h0 h1
  have b := ef_shift_cont mh (M.h_int m) h0 h1
  exact a.div b fun b => (sm_pos M h0 h1 m b).ne'

theorem Kc_cont (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 < p) (h1 : p < 1) (m : S) : Continuous (Kc h χ p m) := by
  obtain ⟨mF, iF⟩ := hx_int M mχ bχ
  have a := ef_shift_cont (F := hx h χ m) (mF.comp measurable_prodMk_left) (iF m) h0 h1
  have b := ef_shift_cont (M.meas m) (M.h_int m) h0 h1
  exact a.div b fun b => (sm_pos M h0 h1 m b).ne'

theorem Kc_bd (M : Margin π h) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 < p) (h1 : p < 1) (m : S) (b : ℝ) : |Kc h χ p m b| ≤ K := by
  have s := sm_pos M h0 h1 m b
  rw [Kc, abs_div, abs_of_pos s, div_le_iff₀ s]
  have i : Integrable (fun z => h m (√p * b + √(1 - p) * z)) g1 := by
    by_contra hc
    have := integral_undef hc
    rw [show ∫ z, h m (√p * b + √(1 - p) * z) ∂g1 = sm h p m b from rfl] at this
    exact s.ne' this
  have e : K * sm h p m b = ∫ z, K * h m (√p * b + √(1 - p) * z) ∂g1 := (integral_const_mul _ _).symm
  rw [e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i.const_mul K) (Eventually.of_forall fun z => ?_)
  rw [hx, norm_mul, Real.norm_of_nonneg (M.nn _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (bχ _ _) (M.nn _ _)
end Full
