import Full.Gi13
/-! **The scalar rule** `k(j, ζ) = E[χ(M, G) | M = j, ζ]` in the terms of the paper: a bounded measurable function that is continuous at the points of the open range of `ζ` and a version of the conditional
expectation. Such a function exists and its values on the open range are determined. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ k : S → ℝ → ℝ} {p K : ℝ}

/-- The value `E[G | M = m, B = b] / √p` of `ζ`. For fixed `m` these values form the open range of `ζ` given `M = m`. -/
def ztf (h : S → ℝ → ℝ) (p : ℝ) (m : S) (b : ℝ) : ℝ :=
  (∫ z, (√p * b + √(1 - p) * z) * h m (√p * b + √(1 - p) * z) ∂g1) / (∫ z, h m (√p * b + √(1 - p) * z) ∂g1) / √p

/-- **A rule** `k(j, ζ) = E[χ(M, G) | M = j, ζ]`: bounded, measurable, continuous at every point of the open range of `ζ` for each mark, and with `k(M, ζ)` a version of the conditional expectation of
`χ(M, G)` given `(M, ζ)`. -/
structure Rule (π : Measure S) (h χ : S → ℝ → ℝ) (p : ℝ) (k : S → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  bd : ∃ K, ∀ m y, |k m y| ≤ K
  cont : ∀ m b, ContinuousAt (k m) (ztf h p m b)
  cond : ∀ A : Set (S × ℝ), MeasurableSet A → ∫ ω in {ω | (ω.1.1, zet π h p ω) ∈ A}, χ ω.1.1 ω.1.2 ∂(scl π h) = ∫ ω in {ω | (ω.1.1, zet π h p ω) ∈ A}, k ω.1.1 (zet π h p ω) ∂(scl π h)

theorem ztf_eq (m : S) (b : ℝ) : ztf h p m b = Rc h p m b / √p := rfl

/-- **`ζ` is this value at the observation `B`.** -/
theorem zet_ae (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : zet π h p =ᵐ[scl π h] fun ω => ztf h p ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2) :=
  (cm_ae ch h0 h1).mono fun ω hω => by rw [zet, ← hω]; rfl

variable [Fintype S] [MeasurableSingletonClass S]

theorem hx_prod (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) : Integrable (fun q : S × ℝ => hx h χ q.1 q.2) (π.prod g1) := by
  refine Integrable.mono' (M.chan.int.const_mul K) (hx_int M mχ bχ).1.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [hx, norm_mul, Real.norm_of_nonneg (M.nn _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (bχ _ _) (M.nn _ _)

/-- Averages of `χ(M, G)` over sets of values of the mark and the observation. -/
theorem tst_ae (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 ≤ p) (h1 : p ≤ 1) {A : Set (S × ℝ)} (mA : MeasurableSet A) :
    ∫ ω in mbo p ⁻¹' A, χ ω.1.1 ω.1.2 ∂(scl π h) = ∫ q in A, sm (hx h χ) p q.1 q.2 ∂(π.prod g1) := by
  have ch := M.chan
  have := ch.prob
  have mb : Measurable (mbo p : (S × ℝ) × ℝ → S × ℝ) := mbo_meas p
  have R := rot_two (π := π) h0 h1
  have s1 := Real.sq_sqrt h0
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  let H : (S × ℝ) × ℝ → ℝ := fun ω => (mbo p ⁻¹' A).indicator (fun ω : (S × ℝ) × ℝ => hx h χ ω.1.1 ω.1.2) ω
  have mm : Measurable fun q : S × ℝ => hx h χ q.1 q.2 := (hx_int M mχ bχ).1
  have mH : Measurable H := (mm.comp measurable_fst).indicator (mb mA)
  have e3 : ∫ ω in mbo p ⁻¹' A, χ ω.1.1 ω.1.2 ∂(scl π h) = ∫ ω, H ω ∂((π.prod g1).prod g1) := by
    rw [← integral_indicator (mb mA), scl_int ch]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hA : ω ∈ mbo p ⁻¹' A
    · simp only [H, indicator_of_mem hA, hx]
    · simp only [H, indicator_of_notMem hA, mul_zero]
  have e4 (ω : (S × ℝ) × ℝ) : H ((ω.1.1, √p * ω.1.2 + √(1 - p) * ω.2), √(1 - p) * ω.1.2 - √p * ω.2) = A.indicator (fun _ => hx h χ ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2)) ω.1 := by
    have : mbo p ((ω.1.1, √p * ω.1.2 + √(1 - p) * ω.2), √(1 - p) * ω.1.2 - √p * ω.2) = ω.1 := by
      have : √p * (√p * ω.1.2 + √(1 - p) * ω.2) + √(1 - p) * (√(1 - p) * ω.1.2 - √p * ω.2) = (√p ^ 2 + √(1 - p) ^ 2) * ω.1.2 := by ring
      rw [mbo]; simp only; rw [this, s1, s2]; ext <;> simp
    by_cases hA : ω.1 ∈ A
    · rw [indicator_of_mem hA]; exact indicator_of_mem (by rw [mem_preimage, this]; exact hA) _
    · rw [indicator_of_notMem hA]; exact indicator_of_notMem (by rw [mem_preimage, this]; exact hA) _
  rw [e3, ← R.map_eq, integral_map R.measurable.aemeasurable mH.aestronglyMeasurable]
  simp only [e4]
  have iH : Integrable (fun ω : (S × ℝ) × ℝ => A.indicator (fun _ => hx h χ ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2)) ω.1) ((π.prod g1).prod g1) := by
    have a : Integrable H ((π.prod g1).prod g1) := ((hx_prod M mχ bχ).comp_fst g1).indicator (mb mA)
    exact (R.integrable_comp_of_integrable a).congr (Eventually.of_forall e4)
  rw [integral_prod _ iH, ← integral_indicator mA]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases hA : q ∈ A
  · simp only [indicator_of_mem hA]; rfl
  · simp only [indicator_of_notMem hA, integral_zero]

/-- Averages of a function of the mark and the observation. -/
theorem obs_ae (M : Margin π h) {κ : S × ℝ → ℝ} (mκ : Measurable κ) (h0 : 0 ≤ p) (h1 : p ≤ 1) {A : Set (S × ℝ)} (mA : MeasurableSet A) :
    ∫ ω in mbo p ⁻¹' A, κ (mbo p ω) ∂(scl π h) = ∫ q in A, sm h p q.1 q.2 * κ q ∂(π.prod g1) := by
  have ch := M.chan
  have ms : Measurable fun q : S × ℝ => ENNReal.ofReal (sm h p q.1 q.2) := (sm_meas' ch.meas p).ennreal_ofReal
  have e1 : ∫ ω in mbo p ⁻¹' A, κ (mbo p ω) ∂(scl π h) = ∫ q, A.indicator κ q ∂(lw π h p) := by
    rw [← mbo_law ch h0 h1, integral_map (mbo_meas p).aemeasurable (mκ.indicator mA).aestronglyMeasurable, ← integral_indicator (mbo_meas p mA)]; rfl
  rw [e1, lw, integral_withDensity_eq_integral_toReal_smul ms (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator mA]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (sm_nn M.nn _ _ _)]
  by_cases hA : q ∈ A
  · simp only [indicator_of_mem hA]
  · simp only [indicator_of_notMem hA, mul_zero]

/-- Mark and observation as a function of mark and fitted value. -/
theorem tz_emb (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) : MeasurableEmbedding fun q : S × ℝ => (q.1, ztf h p q.1 q.2) := by
  have s0 := Real.sqrt_pos.mpr h0
  have mR := Rc_meas M.chan.meas p
  refine Measurable.measurableEmbedding (measurable_fst.prodMk (mR.div_const _)) fun q q' hq => ?_
  obtain ⟨m, b⟩ := q
  obtain ⟨m', b'⟩ := q'
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, h2⟩ := hq
  rw [ztf_eq, ztf_eq, div_left_inj' s0.ne'] at h2
  rw [(Rc_smono M h0 h1 m).injective h2]

/-- The condition on `k` through the mark and the observation. -/
theorem cond_iff (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (mk : Measurable (Function.uncurry k)) (h0 : 0 < p) (h1 : p < 1) {A : Set (S × ℝ)} (mA : MeasurableSet A) :
    (∫ ω in {ω | (ω.1.1, zet π h p ω) ∈ A}, χ ω.1.1 ω.1.2 ∂(scl π h) = ∫ ω in {ω | (ω.1.1, zet π h p ω) ∈ A}, k ω.1.1 (zet π h p ω) ∂(scl π h)) ↔
      ∫ q in (fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) ⁻¹' A, sm (hx h χ) p q.1 q.2 ∂(π.prod g1) = ∫ q in (fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) ⁻¹' A, sm h p q.1 q.2 * k q.1 (ztf h p q.1 q.2) ∂(π.prod g1) := by
  have T := (tz_emb M h0 h1).measurable
  have z := zet_ae M.chan h0.le h1.le
  have e : {ω : (S × ℝ) × ℝ | (ω.1.1, zet π h p ω) ∈ A} =ᵐ[scl π h] mbo p ⁻¹' ((fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) ⁻¹' A) :=
    z.mono fun ω hω => by
      change ((ω.1.1, zet π h p ω) ∈ A) = ((ω.1.1, ztf h p ω.1.1 (√p * ω.1.2 + √(1 - p) * ω.2)) ∈ A)
      rw [hω]
  have mκ : Measurable fun q : S × ℝ => k q.1 (ztf h p q.1 q.2) := by
    have := Measurable.comp (g := Function.uncurry k) (f := fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) mk T
    exact this
  rw [setIntegral_congr_set e, setIntegral_congr_set e, tst_ae M mχ bχ h0.le h1.le (T mA), ← obs_ae M mκ h0.le h1.le (T mA)]
  rw [show ∫ ω in mbo p ⁻¹' ((fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) ⁻¹' A), k ω.1.1 (zet π h p ω) ∂(scl π h) = ∫ ω in mbo p ⁻¹' ((fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) ⁻¹' A), k (mbo p ω).1 (ztf h p (mbo p ω).1 (mbo p ω).2) ∂(scl π h) from
    integral_congr_ae (ae_restrict_of_ae (z.mono fun ω hω => by simp only [hω, mbo]))]

/-- **The values of a rule on the open range.** -/
theorem rule_key (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 < p) (h1 : p < 1) (R : Rule π h χ p k) (m : S) (b : ℝ) : k m (Rc h p m b / √p) = Kc h χ p m b := by
  have := M.prob
  have T := tz_emb M h0 h1
  obtain ⟨K', bk⟩ := R.bd
  have mhx := (hx_int M mχ bχ).1
  have i1 := (sm_ib mhx (hx_prod M mχ bχ) h0.le h1.le).2.1
  have i0 := (sm_ib M.chan.meas M.chan.int h0.le h1.le).2.1
  have mκ : Measurable fun q : S × ℝ => k q.1 (ztf h p q.1 q.2) := by
    have := Measurable.comp (g := Function.uncurry k) (f := fun q : S × ℝ => (q.1, ztf h p q.1 q.2)) R.meas T.measurable
    exact this
  have i2 : Integrable (fun q : S × ℝ => sm h p q.1 q.2 * k q.1 (ztf h p q.1 q.2)) (π.prod g1) :=
    (i0.bdd_mul mκ.aestronglyMeasurable (Eventually.of_forall fun q => bk _ _)).congr (Eventually.of_forall fun q => mul_comm _ _)
  have ae := Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1 i2 fun B mB _ => by
    have := (cond_iff M mχ bχ R.meas h0 h1 (T.measurableSet_image.mpr mB)).mp (R.cond _ (T.measurableSet_image.mpr mB))
    rwa [T.injective.preimage_image] at this
  have a2 := Measure.ae_ae_of_ae_prod ae
  rw [ae_iff_of_countable] at a2
  have a3 : ∀ᵐ b ∂g1, sm (hx h χ) p m b = sm h p m b * k m (ztf h p m b) := a2 m (M.full m).ne'
  have a4 : (fun b => sm (hx h χ) p m b) =ᵐ[volume] fun b => sm h p m b * k m (ztf h p m b) := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le a3
  have c1 : Continuous fun b => sm (hx h χ) p m b := ef_shift_cont (F := hx h χ m) (mhx.comp measurable_prodMk_left) ((hx_int M mχ bχ).2 m) h0 h1
  have c0 : Continuous fun b => sm h p m b := ef_shift_cont (M.meas m) (M.h_int m) h0 h1
  have cz : Continuous (ztf h p m) := (Rc_cont M h0 h1 m).div_const _
  have c2 : Continuous fun b => k m (ztf h p m b) := continuous_iff_continuousAt.mpr fun b => ContinuousAt.comp (g := k m) (f := ztf h p m) (R.cont m b) cz.continuousAt
  have e := congrFun (Measure.eq_of_ae_eq a4 c1 (c0.mul c2)) b
  have s := sm_pos M h0 h1 m b
  rw [← ztf_eq, Kc, eq_div_iff s.ne', mul_comm]; exact e.symm

/-- The values of `ζ` given the mark: the function `ztf` is continuous and strictly increasing in the observation, and its range is open. -/
theorem ztf_range (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) (m : S) : Continuous (ztf h p m) ∧ StrictMono (ztf h p m) ∧ IsOpen (range (ztf h p m)) := by
  have s0 := Real.sqrt_pos.mpr h0
  have c : Continuous (ztf h p m) := (Rc_cont M h0 h1 m).div_const _
  have s : StrictMono (ztf h p m) := fun b b' hb => div_lt_div_of_pos_right (Rc_smono M h0 h1 m hb) s0
  refine ⟨c, s, isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨b, rfl⟩
  filter_upwards [Ioo_mem_nhds (s (sub_one_lt b)) (s (lt_add_one b))] with y hy
  exact mem_range_of_exists_le_of_exists_ge c ⟨_, hy.1.le⟩ ⟨_, hy.2.le⟩

/-- **A rule exists.** -/
theorem rule_ex (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 < p) (h1 : p < 1) : ∃ k, Rule π h χ p k := by
  have := M.prob
  have s0 := Real.sqrt_pos.mpr h0
  have cz (m : S) : Continuous (ztf h p m) := (Rc_cont M h0 h1 m).div_const _
  have iz (m : S) : Function.Injective (ztf h p m) := fun b b' hb => (Rc_smono M h0 h1 m).injective (by rwa [ztf_eq, ztf_eq, div_left_inj' s0.ne'] at hb)
  have ex (m : S) := ((cz m).measurableEmbedding (iz m)).exists_measurable_extend (Kc_cont M mχ bχ h0 h1 m).measurable fun _ => ⟨0⟩
  choose k' mk' ek' using ex
  set k : S → ℝ → ℝ := fun m y => max (-K) (min (k' m y) K) with hk
  have key (m : S) (b : ℝ) : k m (Rc h p m b / √p) = Kc h χ p m b := by
    have e : k' m (Rc h p m b / √p) = Kc h χ p m b := congrFun (ek' m) b
    have := abs_le.mp (Kc_bd M bχ h0 h1 m b)
    simp only [hk]; rw [e, min_eq_left this.2, max_eq_right this.1]
  have mk : Measurable (Function.uncurry k) := measurable_from_prod_countable_right fun m => measurable_const.max ((mk' m).min measurable_const)
  refine ⟨k, mk, ⟨K, fun m y => ?_⟩, fun m b => ?_, fun A mA => (cond_iff M mχ bχ mk h0 h1 mA).mpr ?_⟩
  · have K0 : 0 ≤ K := (abs_nonneg _).trans (bχ m 0)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · have a := k_cont M mχ bχ h0 h1 key m b
    have e : k m = (fun y => k m (y / √p)) ∘ fun y => y * √p := by funext y; simp only [Function.comp_apply]; rw [mul_div_cancel_right₀ _ s0.ne']
    have e2 : ztf h p m b * √p = Rc h p m b := by rw [ztf_eq, div_mul_cancel₀ _ s0.ne']
    rw [e]
    refine ContinuousAt.comp (g := fun y => k m (y / √p)) (f := fun y => y * √p) ?_ (by fun_prop)
    rw [e2]; exact a
  · refine setIntegral_congr_fun ((tz_emb M h0 h1).measurable mA) fun q _ => ?_
    have s := sm_pos M h0 h1 q.1 q.2
    rw [ztf_eq, key, Kc, mul_div_cancel₀ _ s.ne']
end Full

#print axioms Full.zet_ae
#print axioms Full.ztf_range
#print axioms Full.rule_ex
