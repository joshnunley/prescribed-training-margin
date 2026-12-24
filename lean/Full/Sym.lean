import Full.Cap
/-! **Channels with a sign symmetry**, and tests which detect a channel. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {φ : ℝ → ℝ} {p l t : ℝ} {A : Set S}

/-- The scalar has a symmetric law given the mark. -/
def Sy (π : Measure S) (h : S → ℝ → ℝ) : Prop := (markLaw π h).map (fun q => (q.1, -q.2)) = markLaw π h

/-- Law of the scalar on a set of marks. -/
def nA (π : Measure S) (h : S → ℝ → ℝ) (A : Set S) : Measure ℝ := ((markLaw π h).restrict (A ×ˢ univ)).map Prod.snd

theorem nA_fin (ch : Chan π h) (A : Set S) : IsFiniteMeasure (nA π h A) := by
  have := mark_prob ch
  unfold nA; infer_instance

theorem nA_apply {A : Set S} {B : Set ℝ} (mB : MeasurableSet B) : nA π h A B = markLaw π h (A ×ˢ B) := by
  rw [nA, Measure.map_apply measurable_snd mB, Measure.restrict_apply (measurable_snd mB)]
  congr 1; ext q; simp [and_comm]

theorem nA_int (ch : Chan π h) (mA : MeasurableSet A) {F : ℝ → ℝ} (mF : Measurable F) : ∫ x, F x ∂(nA π h A) = ∫ p : S × ℝ, A.indicator 1 p.1 * h p.1 p.2 * F p.2 ∂(π.prod g1) := by
  have mP : MeasurableSet (A ×ˢ (univ : Set ℝ)) := mA.prod MeasurableSet.univ
  rw [nA, integral_map measurable_snd.aemeasurable mF.aestronglyMeasurable, ← integral_indicator mP, mark_int ch]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hq : q.1 ∈ A
  · simp [Set.indicator, hq]
  · simp [Set.indicator, hq]

theorem kt_eq (ch : Chan π h) (T : Tf φ) (mA : MeasurableSet A) (t : ℝ) : kt π h φ A t = ∫ x, φ (t * x) ∂(nA π h A) :=
  (nA_int ch mA (T.cont.measurable.comp (by fun_prop : Measurable fun x : ℝ => t * x))).symm

theorem nA_char (ch : Chan π h) (mA : MeasurableSet A) (t : ℝ) : charFun (nA π h A) t = (kt π h Real.cos A t : ℂ) + (kt π h Real.sin A t : ℂ) * Complex.I := by
  have := nA_fin ch A
  have i : Integrable (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) (nA π h A) := by
    refine Integrable.of_bound (by fun_prop : Continuous fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have e : charFun (nA π h A) t = ∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂(nA π h A) := by
    rw [charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : ⟪x, t⟫ = t * x := by simp
    simp only [this]
  rw [e, kt_eq ch Tf.cos mA, kt_eq ch Tf.sin mA]
  refine Complex.ext ?_ ?_
  · have a := integral_re i
    refine a.symm.trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact integral_congr_ae (Eventually.of_forall fun x => Complex.exp_ofReal_mul_I_re _)
  · have a := integral_im i
    refine a.symm.trans ?_
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    exact integral_congr_ae (Eventually.of_forall fun x => Complex.exp_ofReal_mul_I_im _)

theorem kt_sin_neg (A : Set S) (t : ℝ) : kt π h Real.sin A (-t) = -kt π h Real.sin A t := by
  unfold kt; rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only; rw [neg_mul, Real.sin_neg, mul_neg])

theorem kt_cos_neg (A : Set S) (t : ℝ) : kt π h Real.cos A (-t) = kt π h Real.cos A t :=
  integral_congr_ae (Eventually.of_forall fun p => by simp only; rw [neg_mul, Real.cos_neg])

theorem kt_sin_zero (A : Set S) : kt π h Real.sin A 0 = 0 := by unfold kt; simp

/-- Without a sign symmetry some sine test is not constant. -/
theorem sin_test (ch : Chan π h) (hS : ¬ Sy π h) : ∃ A, MeasurableSet A ∧ ∃ T > 0, ltr π h Real.sin A T ≠ ltr π h Real.sin A 0 := by
  by_contra hc
  push Not at hc
  refine hS ?_
  have := mark_prob ch
  have k0 (A : Set S) (mA : MeasurableSet A) (t : ℝ) : kt π h Real.sin A t = 0 := by
    have pos (t : ℝ) (ht : 0 < t) : kt π h Real.sin A t = 0 := by
      have := hc A mA t ht
      unfold ltr at this
      rw [kt_sin_zero, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := pos (-t) (by linarith); rw [kt_sin_neg] at this; linarith
    · exact kt_sin_zero A
    · exact pos t ht
  have mN : Measurable fun q : S × ℝ => (q.1, -q.2) := by fun_prop
  have pN : IsProbabilityMeasure ((markLaw π h).map fun q => (q.1, -q.2)) := Measure.isProbabilityMeasure_map mN.aemeasurable
  refine Measure.ext_prod fun {A B} mA mB => ?_
  have sy : (nA π h A).map (fun x => -x) = nA π h A := by
    have := nA_fin ch A
    refine Measure.ext_of_charFun ?_
    ext t
    have a : charFun ((nA π h A).map fun x => -x) t = charFun (nA π h A) (-t) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop : Continuous fun x : ℝ => Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [inner_neg_left, inner_neg_right]
    rw [a, nA_char ch mA, nA_char ch mA, k0 A mA, k0 A mA, kt_cos_neg]
  rw [Measure.map_apply mN (mA.prod mB), ← nA_apply mB]
  have e : (fun q : S × ℝ => (q.1, -q.2)) ⁻¹' (A ×ˢ B) = A ×ˢ ((fun x : ℝ => -x) ⁻¹' B) := by ext q; simp
  rw [e, ← nA_apply (measurable_neg mB), ← Measure.map_apply measurable_neg mB]
  exact congrArg (fun μ => μ B) sy

/-- A channel whose marks carry all the information has a constant entropy function. -/
theorem psi_const (ch : Chan π h) {k : S → ℝ} (hk : ∀ᵐ q ∂(π.prod g1), h q.1 q.2 = k q.1) : Psi π h 1 = Psi π h 0 := by
  have := ch.prob
  have a := Measure.ae_ae_of_ae_prod hk
  refine integral_congr_ae (a.mono fun m hm => ?_)
  have e0 (b : ℝ) : gm (h m) 0 (√0 * b) = k m := by
    unfold gm
    rw [integral_congr_ae (g := fun _ => k m) (hm.mono fun z hz => by simp only [Real.sqrt_zero, zero_mul, zero_add, sub_zero, Real.sqrt_one, one_mul]; exact hz)]
    simp
  have e1 (b : ℝ) : gm (h m) 1 (√1 * b) = h m b := by unfold gm; simp
  simp only [e0, e1]
  exact integral_congr_ae (hm.mono fun b hb => by simp only; rw [hb])

/-- With a sign symmetry and `p > 0` some cosine test is not constant. -/
theorem cos_test (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hS : Sy π h) : ∃ A, MeasurableSet A ∧ ∃ T > 0, ltr π h Real.cos A T ≠ ltr π h Real.cos A 0 := by
  by_contra hc
  push Not at hc
  have := ch.prob
  have := mark_prob ch
  have mN : Measurable fun q : S × ℝ => (q.1, -q.2) := by fun_prop
  have s0 (A : Set S) (mA : MeasurableSet A) (t : ℝ) : kt π h Real.sin A t = 0 := by
    have a : (nA π h A).map (fun x => -x) = nA π h A := by
      refine Measure.ext fun B mB => ?_
      rw [Measure.map_apply measurable_neg mB, nA_apply (measurable_neg mB), nA_apply mB]
      conv_rhs => rw [← hS]
      rw [Measure.map_apply mN (mA.prod mB)]
      congr 1
    have b : kt π h Real.sin A t = -kt π h Real.sin A t := by
      rw [← kt_sin_neg, kt_eq ch Tf.sin mA, kt_eq ch Tf.sin mA]
      conv_lhs => rw [← a]
      rw [integral_map (by fun_prop) (by fun_prop : Continuous fun x : ℝ => Real.sin (t * x)).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [mul_neg, neg_mul])
    linarith
  have c0 (A : Set S) (mA : MeasurableSet A) (t : ℝ) : kt π h Real.cos A t = Real.exp (-t ^ 2 / 2) * kt π h Real.cos A 0 := by
    have pos (t : ℝ) (ht : 0 < t) : kt π h Real.cos A t = Real.exp (-t ^ 2 / 2) * kt π h Real.cos A 0 := by
      have := hc A mA t ht
      unfold ltr at this
      rw [zero_pow two_ne_zero, zero_div, Real.exp_zero, one_mul] at this
      rw [← this, ← mul_assoc, ← Real.exp_add]
      have e : -t ^ 2 / 2 + t ^ 2 / 2 = 0 := by ring
      rw [e, Real.exp_zero, one_mul]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := pos (-t) (by linarith); rwa [kt_cos_neg, neg_sq] at this
    · simp
    · exact pos t ht
  -- the law is a product
  have prodL : markLaw π h = ((markLaw π h).map Prod.fst).prod g1 := by
    have pf : IsProbabilityMeasure ((markLaw π h).map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    refine Measure.ext_prod fun {A B} mA mB => ?_
    have := nA_fin ch A
    have k : nA π h A = (markLaw π h (A ×ˢ univ)) • g1 := by
      have f : IsFiniteMeasure ((markLaw π h (A ×ˢ univ)) • g1) := ⟨by simp [measure_lt_top]⟩
      refine Measure.ext_of_charFun ?_
      ext t
      have r1 : kt π h Real.cos A 0 = (markLaw π h (A ×ˢ univ)).toReal := by
        rw [kt_eq ch Tf.cos mA]; simp [nA_apply MeasurableSet.univ, measureReal_def]
      rw [nA_char ch mA, s0 A mA, c0 A mA, r1, charFun_apply, integral_smul_measure, ← charFun_apply, charFun_gaussianReal, Complex.real_smul]
      push_cast
      rw [mul_comm]; simp only [zero_mul, mul_zero, add_zero, zero_sub, one_mul]
      congr 2; ring
    rw [← nA_apply mB, k, Measure.prod_prod, Measure.map_apply measurable_fst mA, Measure.smul_apply, smul_eq_mul]
    congr 2; ext q; simp
  -- hence the density depends on the mark only
  set k : S → ℝ≥0∞ := fun m => ∫⁻ z, ENNReal.ofReal (h m z) ∂g1 with hk
  have mh : Measurable fun q : S × ℝ => ENNReal.ofReal (h q.1 q.2) := ch.meas.ennreal_ofReal
  have mk : Measurable k := mh.lintegral_prod_right'
  have fs : (markLaw π h).map Prod.fst = π.withDensity k := by
    refine Measure.ext fun A mA => ?_
    rw [Measure.map_apply measurable_fst mA, markLaw, withDensity_apply _ (measurable_fst mA), withDensity_apply _ mA]
    have e : (Prod.fst ⁻¹' A : Set (S × ℝ)) = A ×ˢ univ := by ext q; simp
    rw [e, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ mh.aemeasurable]
  have eqD : (π.prod g1).withDensity (fun q => ENNReal.ofReal (h q.1 q.2)) = (π.prod g1).withDensity fun q => k q.1 := by
    have a : (π.withDensity k).prod g1 = (π.prod g1).withDensity fun q => k q.1 := prod_withDensity_left mk
    rw [← a, ← fs]; exact prodL
  have fin : ∫⁻ q, ENNReal.ofReal (h q.1 q.2) ∂(π.prod g1) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ch.int (Eventually.of_forall fun _ => ch.nn _ _)]; exact ENNReal.ofReal_ne_top
  have ae := (withDensity_eq_iff mh.aemeasurable (mk.comp measurable_fst).aemeasurable fin).mp eqD
  have H := psi_const ch (k := fun m => (k m).toReal) (ae.mono fun q hq => by
    have : ENNReal.ofReal (h q.1 q.2) = k q.1 := hq
    rw [← this, ENNReal.toReal_ofReal (ch.nn _ _)])
  have h1 := hu.lt 0 ⟨le_rfl, zero_lt_one⟩ hp.ne
  have h2 := ch.psi_mono ⟨hu.mem.1, hu.mem.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.mem.2.le
  have h3 := mul_nonneg (by positivity : 0 ≤ l / 2) (neg_nonneg.mpr (rlog_le hu.mem.2))
  unfold Jp at h1
  simp only [sub_zero, Real.log_one, zero_mul, add_zero, mul_zero] at h1
  linarith
end Full
