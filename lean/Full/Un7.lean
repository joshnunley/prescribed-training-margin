import Full.Un6
/-! **The candidate is good with high probability.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

theorem mean_low {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (mX : Measurable X) (h1 : ∀ᵐ ω ∂μ, |X ω| ≤ 1) {a : ℝ} (ha : a ≤ 1) : a - 2 * μ.real {ω | X ω < a} ≤ ∫ ω, X ω ∂μ := by
  have mA : MeasurableSet {ω | X ω < a} := measurableSet_lt mX measurable_const
  have iX : Integrable X μ := Integrable.of_bound mX.aestronglyMeasurable 1 h1
  have iA : Integrable ({ω | X ω < a}.indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator mA
  have := integral_mono_ae ((integrable_const a).sub (iA.const_mul 2)) iX (h1.mono fun ω h => ?_)
  · simp only [Pi.sub_apply] at this
    rw [integral_sub (integrable_const a) (iA.const_mul 2), integral_const_mul, integral_indicator_const _ mA] at this
    simpa using this
  · simp only [Pi.sub_apply]
    by_cases hω : ω ∈ {ω | X ω < a}
    · rw [indicator_of_mem hω]; linarith [(abs_le.mp h).1]
    · rw [indicator_of_notMem hω]; have : a ≤ X ω := not_lt.mp hω
      linarith

theorem mean_mar {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (mX : Measurable X) (h1 : ∀ᵐ ω ∂μ, |X ω| ≤ 1) {b c : ℝ} (hc : -1 ≤ c) (hb : c ≤ b) :
    (b - c) * μ.real {ω | X ω < c} ≤ b - ∫ ω, X ω ∂μ + 2 * μ.real {ω | b < X ω} := by
  have mA : MeasurableSet {ω | X ω < c} := measurableSet_lt mX measurable_const
  have mB : MeasurableSet {ω | b < X ω} := measurableSet_lt measurable_const mX
  have iX : Integrable X μ := Integrable.of_bound mX.aestronglyMeasurable 1 h1
  have iA : Integrable ({ω | X ω < c}.indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator mA
  have iB : Integrable ({ω | b < X ω}.indicator fun _ => (1:ℝ)) μ := (integrable_const 1).indicator mB
  have i1 := (integrable_const (μ := μ) b).sub (iA.const_mul (b - c))
  have := integral_mono_ae iX (i1.add (iB.const_mul 2)) (h1.mono fun ω h => ?_)
  · rw [integral_add' i1 (iB.const_mul 2), integral_sub' (integrable_const b) (iA.const_mul _), integral_const_mul, integral_const_mul, integral_indicator_const _ mA, integral_indicator_const _ mB] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at this
    linarith
  · simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hω : ω ∈ {ω | X ω < c}
    · have h2 : ω ∉ {ω | b < X ω} := fun h2 => absurd (lt_trans h2 hω) (not_lt.mpr hb)
      rw [indicator_of_mem hω, indicator_of_notMem h2]; have : X ω < c := hω; linarith
    · rw [indicator_of_notMem hω]
      by_cases h2 : ω ∈ {ω | b < X ω}
      · rw [indicator_of_mem h2]; linarith [(abs_le.mp h).2]
      · rw [indicator_of_notMem h2]; have : X ω ≤ b := not_lt.mp h2; linarith

theorem smp_unit (H : Mx dU (U1 f) r p) (d n : ℕ) : MeasurePreserving (fun q : Ed d × (Fin n → Unit × Ed d) => (q, ())) (smp dU (U1 f) d n) ((smp dU (U1 f) d n).prod (Measure.dirac ())) := by
  have := smp_prob H.m.chan d n
  exact ⟨by fun_prop, (Measure.prod_dirac ()).symm⟩

namespace Cls
variable (C : Cls f)
include C

/-- The prediction rule without extra randomness. -/
theorem pred0 (H : Mx dU (U1 f) r p) (w : ∀ k : ℕ × ℕ, (Fin k.2 → Unit × Ed k.1) → Ed k.1) (mw : ∀ k, Measurable (w k)) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ‖w k q.2‖ = 1 ∧ η < |⟪w k q.2, q.1⟫ - √p * ⟪w k q.2, fitDir (U1 f) k.1 k.2 q.2⟫|} :=
by
  have E := H.pred (g := fun k : ℕ × ℕ => k) tendsto_id (Ξ := fun _ => Unit) (fun _ => Measure.dirac ()) (fun k q => w k q.1) (fun k => (mw k).comp measurable_fst) hη
  exact E.map (f := fun k q => (q, ())) (fun k => (smp_unit H k.1 k.2).measurable) fun k => (smp_unit H k.1 k.2).map_eq

/-- **The prediction rule is uniform** over all measurable rules. -/
theorem pred_un (H : Mx dU (U1 f) r p) (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ k : ℕ × ℕ in Rg r, ∀ w : (Fin k.2 → Unit × Ed k.1) → Ed k.1, Measurable w →
    smp dU (U1 f) k.1 k.2 {q | ‖w q.2‖ = 1 ∧ η < |⟪w q.2, q.1⟫ - √p * ⟪w q.2, fitDir (U1 f) k.1 k.2 q.2⟫|} ≤ ENNReal.ofReal δ := by
  classical
  let P (k : ℕ × ℕ) (w : (Fin k.2 → Unit × Ed k.1) → Ed k.1) : Prop := Measurable w ∧ ¬ smp dU (U1 f) k.1 k.2 {q | ‖w q.2‖ = 1 ∧ η < |⟪w q.2, q.1⟫ - √p * ⟪w q.2, fitDir (U1 f) k.1 k.2 q.2⟫|} ≤ ENNReal.ofReal δ
  have ex (k : ℕ × ℕ) : ∃ w : (Fin k.2 → Unit × Ed k.1) → Ed k.1, Measurable w ∧ ((∃ w', P k w') → P k w) := by
    by_cases h : ∃ w', P k w'
    · obtain ⟨w', hw⟩ := h; exact ⟨w', hw.1, fun _ => hw⟩
    · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' h⟩
  choose W mW hW using ex
  filter_upwards [(C.pred0 H W mW hη).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with k hk w mw
  by_contra hc
  exact (hW k ⟨w, mw, hc⟩).2 hk.le

theorem fit_near (H : Mx dU (U1 f) r p) (hη : 0 < η) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖fitDir (U1 f) k.1 k.2 q.2‖ = 1 ∧ |⟪q.1, fitDir (U1 f) k.1 k.2 q.2⟫ - √p| < η)} := by
  have E1 := C.pred0 H (fun k => fitDir (U1 f) k.1 k.2) (fun k => C.fdm H _ _) (half_pos hη)
  have E2 : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ ‖fitDir (U1 f) k.1 k.2 q.2‖ = 1} := H.fd_one.map (fun k => measurable_snd) fun k => rfl
  refine (E1.union E2).mono (Eventually.of_forall fun k q hq => ?_)
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.mp hc
  have c2 : ‖fitDir (U1 f) k.1 k.2 q.2‖ = 1 := not_not.mp c2
  have c1 := not_lt.mp fun hh => c1 ⟨c2, hh⟩
  rw [real_inner_self_eq_norm_sq, c2, one_pow, mul_one, real_inner_comm] at c1
  exact hq ⟨c2, by linarith⟩

/-- The mean alignment of the fitted direction. -/
theorem fit_mean (H : Mx dU (U1 f) r p) (hη : 0 < η) : ∀ᶠ k in Rg r, √p - η ≤ ∫ q, ⟪q.1, fitDir (U1 f) k.1 k.2 q.2⟫ ∂(smp dU (U1 f) k.1 k.2) := by
  have E := C.fit_near H (half_pos hη)
  filter_upwards [E.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < η / 4 by positivity))), H.nontriv] with k hk _
  have := smp_prob H.m.chan k.1 k.2
  have mF : Measurable fun q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) => fitDir (U1 f) k.1 k.2 q.2 := (C.fdm H _ _).comp measurable_snd
  have h := mean_low (μ := smp dU (U1 f) k.1 k.2) (X := fun q => ⟪q.1, fitDir (U1 f) k.1 k.2 q.2⟫) (measurable_fst.inner mF) ((smp_nm H.m.chan).mono fun q hq => (abs_real_inner_le_norm _ _).trans (by rw [hq, one_mul]; exact dr_le _))
    (a := √p - η / 2) (by have := Real.sqrt_le_one.mpr H.uni.mem.2.le; linarith)
  have h2 : (smp dU (U1 f) k.1 k.2).real {q | ⟪q.1, fitDir (U1 f) k.1 k.2 q.2⟫ < √p - η / 2} ≤ η / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun q hq => ?_).trans hk.le)
    intro hh
    have : ⟪q.1, fitDir (U1 f) k.1 k.2 q.2⟫ < √p - η / 2 := hq
    linarith [(abs_lt.mp hh.2).1]
  linarith

/-- **A good candidate in the mean**: some listed model, for some number of rows below `(1 - ε) n`. -/
theorem cand_smp (H : Mx dU (U1 f) r p) (hδ : 0 < δ) : ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ ∀ᶠ q in Rg r, ∃ m : ℕ, (m : ℝ) ≤ (1 - ε) * q.2 ∧ √p - δ ≤ ∫ z, ⟪z.1, cnd (sphU (Ed q.1)) (sfu k) z.2⟫ ∂(jm C.dns q.1 m) := by
  obtain ⟨a, a0, a1, p', hp', hd⟩ := near_ratio H.m.chan H.r0 H.uni (show 0 < (δ / 4) ^ 2 by positivity) one_pos
  have a2 : 0 < 1 - a := by linarith
  have H' : Mx dU (U1 f) (r / (1 - a)) p' := C.mx (div_pos H.r0 a2) hp'
  have sq : √p ≤ √p' + δ / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := Real.sq_sqrt H'.p0.le
    have := Real.sqrt_nonneg p'
    nlinarith [(abs_lt.mp hd).1]
  obtain ⟨k, N, hN⟩ := cand_ex C.dns C.mean_pos (show 0 < δ / 4 by positivity) a0 a1
  refine ⟨k, a / 2, by positivity, by linarith, ?_⟩
  filter_upwards [(Rg.fl (l := r) a2).eventually (C.fit_mean H' (show 0 < δ / 4 by positivity)), Rg.rows.eventually_ge_atTop (N : ℝ), H.nontriv] with q h1 h2 _
  obtain ⟨m, m1, m2, hm⟩ := hN q.2 (by exact_mod_cast h2) (Ed q.1) (sphU (Ed q.1)) sphU_sph
  refine ⟨m, m2, ?_⟩
  have le : ⌊(1 - a) * (q.2 : ℝ)⌋₊ ≤ m := by
    have : ((⌊(1 - a) * (q.2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ m := (Nat.floor_le (by positivity)).trans m1
    exact_mod_cast this
  set m0 := ⌊(1 - a) * (q.2 : ℝ)⌋₊
  have mU : Measurable fun (x : Fin m → Ed q.1) (i : Fin m) => ((), x i) := by fun_prop
  have mf := C.fdm H' q.1 m0
  have h3 : ∫ z, ⟪z.1, fitDir (U1 f) q.1 m0 (fst le fun i => ((), z.2 i))⟫ ∂(jm C.dns q.1 m) ≤ ∫ z, ⟪z.1, cnd (sphU (Ed q.1)) (sfu k) z.2⟫ ∂(jm C.dns q.1 m) + δ / 4 :=
    hm (fun x => fitDir (U1 f) q.1 m0 (fst le fun i => ((), x i))) (mf.comp ((fst_meas le).comp mU)) fun x => dr_le _
  have T := smp_jl C.dns H.m.chan (d := q.1) m
  have T' := smp_fst H.m.chan (d := q.1) le
  have mG : Measurable fun z : Ed q.1 × (Fin m → Ed q.1) => ⟪z.1, fitDir (U1 f) q.1 m0 (fst le fun i => ((), z.2 i))⟫ := measurable_fst.inner (mf.comp ((fst_meas le).comp (mU.comp measurable_snd)))
  have mG' : Measurable fun z : Ed q.1 × (Fin m0 → Unit × Ed q.1) => ⟪z.1, fitDir (U1 f) q.1 m0 z.2⟫ := measurable_fst.inner (mf.comp measurable_snd)
  have e1 := integral_map (μ := smp dU (U1 f) q.1 m) T.measurable.aemeasurable (f := fun z => ⟪z.1, fitDir (U1 f) q.1 m0 (fst le fun i => ((), z.2 i))⟫) mG.aestronglyMeasurable
  have e2 := integral_map (μ := smp dU (U1 f) q.1 m) T'.measurable.aemeasurable (f := fun z => ⟪z.1, fitDir (U1 f) q.1 m0 z.2⟫) mG'.aestronglyMeasurable
  rw [T.map_eq] at e1
  rw [T'.map_eq] at e2
  have e3 : ∫ z, ⟪z.1, fitDir (U1 f) q.1 m0 (fst le fun i => ((), z.2 i))⟫ ∂(jm C.dns q.1 m) = ∫ z, ⟪z.1, fitDir (U1 f) q.1 m0 z.2⟫ ∂(smp dU (U1 f) q.1 m0) := e1.trans e2.symm
  linarith

/-- **From the mean to high probability**, uniformly over all rules with values unit or zero. -/
theorem mean_hp (H : Mx dU (U1 f) r p) (hδ : 0 < δ) (hη : 0 < η) : ∃ δ1 > 0, ∀ᶠ k : ℕ × ℕ in Rg r, ∀ w : (Fin k.2 → Unit × Ed k.1) → Ed k.1, Measurable w → (∀ x, ‖w x‖ = 1 ∨ w x = 0) →
    √p - δ1 ≤ ∫ z, ⟪z.1, w z.2⟫ ∂(smp dU (U1 f) k.1 k.2) → smp dU (U1 f) k.1 k.2 {z | ⟪z.1, w z.2⟫ < √p - δ} ≤ ENNReal.ofReal η := by
  set δ1 := min (η * δ / 4) δ with hδ1
  have d0 : 0 < δ1 := lt_min (by positivity) hδ
  have pp := Real.sqrt_nonneg p
  refine ⟨δ1, d0, ?_⟩
  filter_upwards [C.pred_un H d0 d0, H.nontriv] with k h2 _ w mw w1 mean
  have := smp_prob H.m.chan k.1 k.2
  set X : Ed k.1 × (Fin k.2 → Unit × Ed k.1) → ℝ := fun z => ⟪z.1, w z.2⟫ with hX
  have mX : Measurable X := measurable_fst.inner (mw.comp measurable_snd)
  have wle (x) : ‖w x‖ ≤ 1 := by
    rcases w1 x with h | h
    · exact h.le
    · rw [h, norm_zero]; exact zero_le_one
  have X1 : ∀ᵐ z ∂(smp dU (U1 f) k.1 k.2), |X z| ≤ 1 := (smp_nm H.m.chan).mono fun z hz => (abs_real_inner_le_norm _ _).trans (by rw [hz, one_mul]; exact wle _)
  have up : (smp dU (U1 f) k.1 k.2).real {z | √p + δ1 < X z} ≤ δ1 := by
    refine ENNReal.toReal_le_of_le_ofReal d0.le ((measure_mono fun z hz => ?_).trans (h2 w mw))
    have hz : √p + δ1 < X z := hz
    rcases w1 z.2 with n1 | h0
    · refine ⟨n1, lt_of_lt_of_le ?_ (le_abs_self _)⟩
      have b : ⟪w z.2, fitDir (U1 f) k.1 k.2 z.2⟫ ≤ 1 := by
        refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
        rw [n1, one_mul]; exact dr_le _
      have := mul_le_mul_of_nonneg_left b pp
      rw [real_inner_comm]
      change δ1 < X z - _
      linarith
    · have : X z = 0 := by simp only [hX]; rw [h0, inner_zero_right]
      linarith
  have dl : δ1 ≤ δ := min_le_right _ _
  by_cases hs : √p - δ < -1
  · refine le_of_eq_of_le ?_ zero_le
    refine measure_mono_null (fun z hz => ?_) (ae_iff.mp X1)
    have : X z < √p - δ := hz
    intro hh
    linarith [(abs_le.mp hh).1]
  · have := mean_mar mX X1 (not_lt.mp hs) (show √p - δ ≤ √p + δ1 by linarith)
    have a1 : δ1 ≤ η * δ / 4 := min_le_left _ _
    have a2 : δ * (smp dU (U1 f) k.1 k.2).real {z | X z < √p - δ} ≤ δ * η := by
      have := measureReal_nonneg (μ := smp dU (U1 f) k.1 k.2) (s := {z | X z < √p - δ})
      nlinarith
    have a3 := le_of_mul_le_mul_left a2 hδ
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal a3
end Cls
end Full
