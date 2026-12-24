import Full.Gi14
/-! **A coupling through a finite partition**: two laws have a coupling that keeps the cell up to the sum of the differences of the cell probabilities. For marks and numbers this bounds the quadratic transport cost. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {Z Y I : Type} [MeasurableSpace Z] [MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] {μ : Measure Z} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q1 : Z → I} {q2 : Y → I}

theorem lint_q (m2 : Measurable q2) {f : I → ℝ} (f0 : ∀ c, 0 ≤ f c) : ∫⁻ y, ENNReal.ofReal (f (q2 y)) ∂ν = ENNReal.ofReal (∑ c, ν.real (q2 ⁻¹' {c}) * f c) := by
  have a := lintegral_map (μ := ν) (measurable_of_finite fun c => ENNReal.ofReal (f c)) m2
  rw [← a, lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg measureReal_nonneg (f0 c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Measure.map_apply m2 (measurableSet_singleton c), ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]

theorem mass_ae (q1 : Z → I) : ∀ᵐ z ∂μ, 0 < μ.real (q1 ⁻¹' {q1 z}) := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ c ∈ {c | μ (q1 ⁻¹' {c}) = 0}, q1 ⁻¹' {c}) (fun z hz => ?_) ((measure_biUnion_null_iff (Set.toFinite _).countable).mpr fun c hc => hc)
  have hz : ¬ 0 < μ.real (q1 ⁻¹' {q1 z}) := hz
  have e : μ (q1 ⁻¹' {q1 z}) = 0 := (measureReal_eq_zero_iff).mp (le_antisymm (not_lt.mp hz) measureReal_nonneg)
  exact Set.mem_biUnion (x := q1 z) e rfl

theorem dens_fst (m1 : Measurable q1) (m2 : Measurable q2) {G : I → I → ℝ} (G0 : ∀ c c', 0 ≤ G c c') (H : ∀ c, 0 < μ.real (q1 ⁻¹' {c}) → ∑ c', ν.real (q2 ⁻¹' {c'}) * G c c' = 1) :
    ((μ.prod ν).withDensity fun x => ENNReal.ofReal (G (q1 x.1) (q2 x.2))).map Prod.fst = μ := by
  have mG : Measurable fun x : Z × Y => ENNReal.ofReal (G (q1 x.1) (q2 x.2)) := by
    have := (measurable_of_finite fun c : I × I => ENNReal.ofReal (G c.1 c.2)).comp ((m1.comp measurable_fst).prodMk (m2.comp measurable_snd) : Measurable fun x : Z × Y => (q1 x.1, q2 x.2))
    exact this
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m3 : Measurable fun x : Z × Y => F x.1 := mF.comp measurable_fst
  rw [lintegral_map mF measurable_fst, lintegral_withDensity_eq_lintegral_mul _ mG m3, lintegral_prod _ (mG.mul m3).aemeasurable]
  refine lintegral_congr_ae ((mass_ae q1).mono fun z hz => ?_)
  have mz : Measurable fun y => ENNReal.ofReal (G (q1 z) (q2 y)) := mG.comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ mz, lint_q m2 (G0 (q1 z)), H _ hz, ENNReal.ofReal_one, one_mul]

theorem dens_snd (m1 : Measurable q1) (m2 : Measurable q2) {G : I → I → ℝ} (G0 : ∀ c c', 0 ≤ G c c') (H : ∀ c', 0 < ν.real (q2 ⁻¹' {c'}) → ∑ c, μ.real (q1 ⁻¹' {c}) * G c c' = 1) :
    ((μ.prod ν).withDensity fun x => ENNReal.ofReal (G (q1 x.1) (q2 x.2))).map Prod.snd = ν := by
  have mG : Measurable fun x : Z × Y => ENNReal.ofReal (G (q1 x.1) (q2 x.2)) := by
    have := (measurable_of_finite fun c : I × I => ENNReal.ofReal (G c.1 c.2)).comp ((m1.comp measurable_fst).prodMk (m2.comp measurable_snd) : Measurable fun x : Z × Y => (q1 x.1, q2 x.2))
    exact this
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m3 : Measurable fun x : Z × Y => F x.2 := mF.comp measurable_snd
  rw [lintegral_map mF measurable_snd, lintegral_withDensity_eq_lintegral_mul _ mG m3, lintegral_prod_symm _ (mG.mul m3).aemeasurable]
  refine lintegral_congr_ae ((mass_ae q2).mono fun y hy => ?_)
  have mz : Measurable fun z => ENNReal.ofReal (G (q1 z) (q2 y)) := mG.comp measurable_prodMk_right
  simp only [Pi.mul_apply]
  rw [lintegral_mul_const _ mz, lint_q (f := fun c => G c (q2 y)) m1 (fun c => G0 c _), H _ hy, ENNReal.ofReal_one, one_mul]

theorem mass_one {q : Z → I} (mq : Measurable q) : ∑ c, μ.real (q ⁻¹' {c}) = 1 := by
  have := lint_q (ν := μ) (f := fun _ => 1) mq fun _ => zero_le_one
  simp only [ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at this
  have h := congrArg ENNReal.toReal this
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => measureReal_nonneg), ENNReal.toReal_one] at h
  exact h.symm

theorem mx_a {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : a * (1 - b * (max a b)⁻¹) = a - min a b := by
  by_cases hm : max a b = 0
  · have h1 : a = 0 := le_antisymm (hm ▸ le_max_left _ _) a0
    rw [h1, zero_mul, min_eq_left b0, sub_zero]
  · have := max_mul_min a b
    field_simp; linarith

theorem mx_u {a b : ℝ} (a0 : 0 ≤ a) : 0 ≤ 1 - b * (max a b)⁻¹ := by
  by_cases hm : max a b = 0
  · simp [hm]
  · have h1 : 0 < max a b := lt_of_le_of_ne (le_max_of_le_left a0) (Ne.symm hm)
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one h1]; exact le_max_right _ _

/-- One row of the density. -/
theorem mx_row [DecidableEq I] {b w v : I → ℝ} {u r : ℝ} (hr : ∑ c, b c * w c = r) (c : I) : ∑ c', b c' * ((if c = c' then v c else 0) + u * w c' * r⁻¹) = b c * v c + u * (r * r⁻¹) := by
  have e (c' : I) : b c' * ((if c = c' then v c else 0) + u * w c' * r⁻¹) = (if c = c' then b c' * v c else 0) + (b c' * w c') * (u * r⁻¹) := by split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul]
  rw [hr]; ring

/-- **Density of the coupling of two laws on a finite set.** -/
theorem mxg [DecidableEq I] {a b : I → ℝ} (a0 : ∀ c, 0 ≤ a c) (b0 : ∀ c, 0 ≤ b c) (sa : ∑ c, a c = 1) (sb : ∑ c, b c = 1) : ∃ G : I → I → ℝ, (∀ c c', 0 ≤ G c c') ∧ (∀ c, 0 < a c → ∑ c', b c' * G c c' = 1) ∧
    (∀ c', 0 < b c' → ∑ c, a c * G c c' = 1) ∧ ∑ c, a c * ∑ c', b c' * (if c = c' then 0 else G c c') ≤ ∑ c, |a c - b c| := by
  obtain ⟨v, hv⟩ : ∃ v : I → ℝ, v = fun c => (max (a c) (b c))⁻¹ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : I → ℝ, u = fun c => 1 - b c * v c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : I → ℝ, w = fun c => 1 - a c * v c := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ c, (b c - min (a c) (b c)) := ⟨_, rfl⟩
  have v0 (c : I) : 0 ≤ v c := by rw [hv]; exact inv_nonneg.mpr (le_max_of_le_left (a0 c))
  have ka (c : I) : a c * u c = a c - min (a c) (b c) := by rw [hu, hv]; exact mx_a (a0 c) (b0 c)
  have kb (c : I) : b c * w c = b c - min (a c) (b c) := by simp only [hw, hv]; rw [max_comm, min_comm]; exact mx_a (b0 c) (a0 c)
  have u0 (c : I) : 0 ≤ u c := by rw [hu, hv]; exact mx_u (a0 c)
  have w0 (c : I) : 0 ≤ w c := by simp only [hw, hv]; rw [max_comm]; exact mx_u (b0 c)
  have hr' : r = ∑ c, (a c - min (a c) (b c)) := by rw [hr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sa, sb]
  have r0 : 0 ≤ r := hr ▸ Finset.sum_nonneg fun c _ => sub_nonneg.mpr (min_le_right _ _)
  have ru : ∑ c, a c * u c = r := by rw [hr']; exact Finset.sum_congr rfl fun c _ => ka c
  have rw' : ∑ c, b c * w c = r := by rw [hr]; exact Finset.sum_congr rfl fun c _ => kb c
  have ri : 0 ≤ r⁻¹ := inv_nonneg.mpr r0
  refine ⟨fun c c' => (if c = c' then v c else 0) + u c * w c' * r⁻¹, fun c c' => add_nonneg (by split_ifs; exacts [v0 c, le_rfl]) (mul_nonneg (mul_nonneg (u0 c) (w0 c')) ri), fun c hc => ?_, fun c' hc => ?_, ?_⟩
  · rw [mx_row rw' c]
    have h3 : u c = 1 - b c * v c := by rw [hu]
    by_cases hz : r = 0
    · have h1 : a c * u c = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (a0 c) (u0 c)).mp (ru.trans hz) c (Finset.mem_univ c)
      have h2 : u c = 0 := (mul_eq_zero.mp h1).resolve_left hc.ne'
      rw [h2, zero_mul]; linarith
    · rw [mul_inv_cancel₀ hz]; linarith
  · have e (c : I) : a c * ((if c = c' then v c else 0) + u c * w c' * r⁻¹) = a c * ((if c' = c then v c' else 0) + w c' * u c * r⁻¹) := by
      by_cases hh : c = c'
      · subst hh; ring
      · rw [if_neg hh, if_neg (Ne.symm hh)]; ring
    simp only [e]
    rw [mx_row ru c']
    have h3 : w c' = 1 - a c' * v c' := by rw [hw]
    by_cases hz : r = 0
    · have h1 : b c' * w c' = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (b0 c) (w0 c)).mp (rw'.trans hz) c' (Finset.mem_univ c')
      have h2 : w c' = 0 := (mul_eq_zero.mp h1).resolve_left hc.ne'
      rw [h2, zero_mul]; linarith
    · rw [mul_inv_cancel₀ hz]; linarith
  · have s1 (c : I) : ∑ c', b c' * (if c = c' then 0 else (if c = c' then v c else 0) + u c * w c' * r⁻¹) ≤ u c * (r * r⁻¹) := by
      have : u c * (r * r⁻¹) = ∑ c', b c' * (u c * w c' * r⁻¹) := by
        conv_lhs => rw [← rw', Finset.sum_mul, Finset.mul_sum]
        rw [rw']
        exact Finset.sum_congr rfl fun c' _ => by ring
      rw [this]
      refine Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left ?_ (b0 c')
      split_ifs
      · exact mul_nonneg (mul_nonneg (u0 c) (w0 c')) ri
      · rw [zero_add]
    have s2 : ∑ c, a c * (u c * (r * r⁻¹)) = r * (r * r⁻¹) := by
      conv_rhs => rw [← ru, Finset.sum_mul]
      rw [ru]
      exact Finset.sum_congr rfl fun c _ => by ring
    have s3 : r * (r * r⁻¹) ≤ r := by
      by_cases hz : r = 0
      · simp [hz]
      · rw [mul_inv_cancel₀ hz, mul_one]
    refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (s1 c) (a0 c)).trans (s2.le.trans (s3.trans ?_))
    rw [hr]
    refine Finset.sum_le_sum fun c _ => ?_
    rcases le_total (a c) (b c) with h | h
    · rw [min_eq_left h, abs_sub_comm]; exact le_abs_self _
    · rw [min_eq_right h, sub_self]; exact abs_nonneg _

/-- **Coupling through a finite partition.** -/
theorem qcpl (m1 : Measurable q1) (m2 : Measurable q2) : ∃ Γ : Measure (Z × Y), Coupling μ ν Γ ∧ Γ {x | q1 x.1 ≠ q2 x.2} ≤ ENNReal.ofReal (∑ c, |μ.real (q1 ⁻¹' {c}) - ν.real (q2 ⁻¹' {c})|) := by
  classical
  obtain ⟨G, G0, H1, H2, H3⟩ := mxg (a := fun c => μ.real (q1 ⁻¹' {c})) (b := fun c => ν.real (q2 ⁻¹' {c})) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) (mass_one m1) (mass_one m2)
  have d1 := dens_fst (μ := μ) (ν := ν) m1 m2 G0 H1
  have d2 := dens_snd (μ := μ) (ν := ν) m1 m2 G0 H2
  set Γ := (μ.prod ν).withDensity fun x => ENNReal.ofReal (G (q1 x.1) (q2 x.2)) with hΓ
  have pΓ : IsProbabilityMeasure Γ := ⟨by
    have := congrArg (fun m : Measure Z => m univ) d1
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ] at this
    exact this⟩
  refine ⟨Γ, ⟨pΓ, d1, d2⟩, le_trans ?_ (ENNReal.ofReal_le_ofReal H3)⟩
  have mq : Measurable fun x : Z × Y => (q1 x.1, q2 x.2) := (m1.comp measurable_fst).prodMk (m2.comp measurable_snd)
  have mS : MeasurableSet {x : Z × Y | q1 x.1 ≠ q2 x.2} := mq (Set.toFinite {c : I × I | c.1 ≠ c.2}).measurableSet
  have mG : Measurable fun x : Z × Y => ENNReal.ofReal (if q1 x.1 = q2 x.2 then 0 else G (q1 x.1) (q2 x.2)) := (measurable_of_finite fun c : I × I => ENNReal.ofReal (if c.1 = c.2 then 0 else G c.1 c.2)).comp mq
  have G0' (c c' : I) : 0 ≤ if c = c' then 0 else G c c' := by split_ifs; exacts [le_rfl, G0 c c']
  have s1 : Γ {x | q1 x.1 ≠ q2 x.2} ≤ ∫⁻ x, ENNReal.ofReal (if q1 x.1 = q2 x.2 then 0 else G (q1 x.1) (q2 x.2)) ∂(μ.prod ν) := by
    rw [hΓ, withDensity_apply _ mS]
    refine (setLIntegral_mono mG fun x hx => ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans (setLIntegral_le_lintegral _ _)
    rw [if_neg hx]
  refine s1.trans (le_of_eq ?_)
  rw [lintegral_prod _ mG.aemeasurable]
  have e (z : Z) := lint_q (ν := ν) (f := fun c' => if q1 z = c' then 0 else G (q1 z) c') m2 fun c' => G0' (q1 z) c'
  simp only [e]
  exact lint_q (ν := μ) (f := fun c => ∑ c', ν.real (q2 ⁻¹' {c'}) * if c = c' then 0 else G c c') m1 fun c => Finset.sum_nonneg fun c' _ => mul_nonneg measureReal_nonneg (G0' c c')
end
end Full
