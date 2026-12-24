import Full.Ra3
/-! **Excluded inner products**, for the law of the reference variables. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

theorem fub_two [SFinite ν] [SFinite ρ] {A : Set (X × Y)} {B : Set (X × Z)} (mA : MeasurableSet A) (h : ∀ x, ν {y | (x, y) ∈ A} ≤ 2 * ρ {z | (x, z) ∈ B}) : (μ.prod ν) A ≤ 2 * (μ.prod ρ) B := by
  rw [← measure_toMeasurable (μ := μ.prod ρ) B, Measure.prod_apply mA, Measure.prod_apply (measurableSet_toMeasurable _ _), ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurableSet_toMeasurable _ _))]
  refine lintegral_mono fun x => (h x).trans (mul_le_mul_right (measure_mono fun z hz => ?_) 2)
  exact subset_toMeasurable (μ.prod ρ) B hz

theorem sec_le [IsProbabilityMeasure μ] [SFinite ν] {A : Set (X × Y)} (mA : MeasurableSet A) {C : ℝ≥0∞} (h : ∀ᵐ x ∂μ, ν {y | (x, y) ∈ A} ≤ C) : (μ.prod ν) A ≤ C := by
  rw [Measure.prod_apply mA]
  calc _ ≤ ∫⁻ _, C ∂μ := lintegral_mono_ae h
    _ = C := by simp
end

/-- The reference variables without marks: axis, pairs `(z_i, f_i)`, Gaussian matrix. -/
abbrev Rv (d n : ℕ) : Type := Ed d × (Fin n → ℝ × ℝ) × (Fin n → Ed d)
/-- Law of the reference variables without marks. -/
def rvl (ν : Measure (ℝ × ℝ)) (d n : ℕ) : Measure (Rv d n) := (sphU (Ed d)).prod ((Measure.pi fun _ : Fin n => ν).prod (be (Ed d) n))
/-- Reference matrix. -/
def rfm {d n : ℕ} (q : Rv d n) : Fin n → Ed d := refRow q.1 (fun i => (q.2.1 i).1) (fun i => (q.2.1 i).2) q.2.2

variable {ν : Measure (ℝ × ℝ)} {κ c r η : ℝ} {d n : ℕ}

theorem rfm_meas (d n : ℕ) : Measurable (rfm : Rv d n → Fin n → Ed d) := by unfold rfm refRow; fun_prop

theorem dfn_meas (κ : ℝ) (w : Ed d) : Measurable fun X : Fin n → Ed d => dfn κ X w := by unfold dfn; fun_prop

/-- The pairs with the first Gaussian vector as one list. -/
theorem zip_mp [IsProbabilityMeasure ν] (d n : ℕ) : ((Measure.pi fun _ : Fin n => ν).prod ((Gor.G (Fin n)).prod (stdGaussian (Ed d)))).map (fun q => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) =
    (Measure.pi fun _ : Fin n => ν.prod g1).prod (stdGaussian (Ed d)) := by
  have h1 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => ν) (Gor.G (Fin n)) (stdGaussian (Ed d))).symm
  have h2 := ((measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) ℝ (Fin n) (fun _ => ν) (fun _ => g1)).symm).prod (MeasurePreserving.id (stdGaussian (Ed d)))
  exact (h2.comp h1).map_eq

namespace Sc
variable (h : Sc ν)
include h

/-- Test vectors, uniformly over a compact set of excluded inner products. -/
theorem wit_K (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hf : ∀ c ∈ K, forb ν r κ c) : ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c ∈ K, ∀ y ∈ Tv k.2, tval κ c ‖q.2‖ q.1 y ≤ η * √(k.2:ℝ)} := by
  refine hK.induction_on (p := fun K => ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c ∈ K, ∀ y ∈ Tv k.2, tval κ c ‖q.2‖ q.1 y ≤ η * √(k.2:ℝ)}) ⟨1, one_pos, ?_⟩ ?_ ?_ ?_
  · simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, Sm, measure_empty]; exact tendsto_const_nhds
  · rintro s t hst ⟨η, η0, H⟩
    exact ⟨η, η0, H.mono (Eventually.of_forall fun k q ⟨c, hc, a⟩ => ⟨c, hst hc, a⟩)⟩
  · rintro s t ⟨η, η0, H⟩ ⟨η', η0', H'⟩
    refine ⟨min η η', lt_min η0 η0', (H.union H').mono (Eventually.of_forall fun k q ⟨c, hc, a⟩ => ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl ⟨c, hc, fun y hy => (a y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))⟩
    · exact Or.inr ⟨c, hc, fun y hy => (a y hy).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))⟩
  · intro c hc
    obtain ⟨η, η0, δ, δ0, H⟩ := h.wit hr (hKi hc) (hf c hc)
    refine ⟨Metric.ball c δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c δ0), η, η0, H.mono (Eventually.of_forall fun k q ⟨c', hc', a⟩ => ⟨c', ?_, a⟩)⟩
    rwa [Metric.mem_ball, dist_comm, Real.dist_eq] at hc'

/-- A compact set of excluded inner products has a compact neighbourhood of excluded inner products. -/
theorem forb_nhd {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hf : ∀ c ∈ K, forb ν r κ c) : ∃ δ > 0, ∀ c ∈ Metric.cthickening δ K ∩ Icc (-1:ℝ) 1, forb ν r κ c := by
  have sub : K ⊆ interior {c | c ∈ Icc (-1:ℝ) 1 → forb ν r κ c} := fun c hc => by
    rw [mem_interior_iff_mem_nhds]
    have a := h.forb_open (hKi hc) (hf c hc)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at a
    have b := (tendsto_const_nhds (x := κ)).prodMk (tendsto_id (x := 𝓝[Icc (-1:ℝ) 1] c)) |>.eventually a
    exact eventually_nhdsWithin_iff.mp b
  obtain ⟨δ, δ0, hδ⟩ := hK.exists_cthickening_subset_open isOpen_interior sub
  exact ⟨δ, δ0, fun c hc => interior_subset (hδ hc.1) hc.2⟩

/-- **Excluded inner products.** With high probability no unit vector whose inner product with the axis is in `K` has deficits of norm at most `η √n`. -/
theorem excl (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hf : ∀ c ∈ K, forb ν r κ c) :
    ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => rvl ν k.1 k.2) fun k => {q | ∃ w : Ed k.1, ‖w‖ = 1 ∧ ⟪w, q.1⟫ ∈ K ∧ dfn κ (rfm q) w ≤ η * √(k.2:ℝ)} := by
  have := h.prob
  obtain ⟨δ, δ0, hδ⟩ := h.forb_nhd hK hKi hf
  have cK : IsCompact (Metric.cthickening δ K ∩ Icc (-1:ℝ) 1) := isCompact_Icc.inter_left Metric.isClosed_cthickening
  obtain ⟨η, η0, H⟩ := h.wit_K hr cK inter_subset_right hδ
  refine ⟨η / 4, by positivity, ?_⟩
  have H2 := H.map (ν := fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν).prod ((Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1)))) (f := fun k q => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) (fun k => by fun_prop) (fun k => zip_mp k.1 k.2)
  refine H2.le_two ?_
  filter_upwards [Rg.pos (l := r), (Rg.dim hr).eventually_ge_atTop 2] with k k0 k2
  have hd : 2 ≤ k.1 := by exact_mod_cast k2
  have sn := Real.sqrt_pos.mpr k0
  -- a measurable set containing the event
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense {w : Ed k.1 // ‖w‖ = 1}
  let A : Set (Rv k.1 k.2) := ⋃ w ∈ D, {q | ⟪w.1, q.1⟫ ∈ Metric.thickening δ K ∧ dfn κ (rfm q) w.1 < η / 2 * √(k.2:ℝ)}
  have mA : MeasurableSet A := MeasurableSet.biUnion cD fun w _ => by
    refine MeasurableSet.inter ?_ (measurableSet_lt ((dfn_meas κ w.1).comp (rfm_meas _ _)) measurable_const)
    exact Metric.isOpen_thickening.measurableSet.preimage (by fun_prop)
  have sA : {q : Rv k.1 k.2 | ∃ w : Ed k.1, ‖w‖ = 1 ∧ ⟪w, q.1⟫ ∈ K ∧ dfn κ (rfm q) w ≤ η / 4 * √(k.2:ℝ)} ⊆ A := by
    rintro q ⟨w, hw, hwK, hdf⟩
    have oU : IsOpen {w : {w : Ed k.1 // ‖w‖ = 1} | ⟪w.1, q.1⟫ ∈ Metric.thickening δ K ∧ dfn κ (rfm q) w.1 < η / 2 * √(k.2:ℝ)} :=
      (Metric.isOpen_thickening.preimage (by fun_prop : Continuous fun w : {w : Ed k.1 // ‖w‖ = 1} => ⟪w.1, q.1⟫)).inter (isOpen_lt ((dfn_cont κ (rfm q)).comp continuous_subtype_val) continuous_const)
    obtain ⟨w', hw', hD⟩ := dD.exists_mem_open oU ⟨⟨w, hw⟩, Metric.self_subset_thickening δ0 _ hwK, hdf.trans_lt (by nlinarith)⟩
    exact mem_biUnion hw' hD
  refine (measure_mono sA).trans ?_
  have : Nontrivial (Ed k.1) := by
    have : Nontrivial (Fin k.1) := Fin.nontrivial_iff_two_le.mpr hd
    infer_instance
  have sp := sphU_sph (E := Ed k.1)
  have := sp.prob
  refine sec_le mA ?_
  filter_upwards [sp.nm] with e he
  refine fub_two (measurable_prodMk_left mA) fun x => ?_
  have g := gord1 (κ := κ) hd he (fun i => (x i).1) (fun i => (x i).2) cK (show 0 < η / 2 * √(k.2:ℝ) by positivity)
  refine le_trans (measure_mono ?_) (g.trans (mul_le_mul_right (measure_mono ?_) 2))
  · intro W hW
    obtain ⟨w, -, a, b⟩ := mem_iUnion₂.mp hW
    exact ⟨w.1, w.2, ⟨Metric.thickening_subset_cthickening _ _ a, ip_mem he w.2⟩, b.le⟩
  · rintro q ⟨c, hc, a⟩
    refine ⟨c, hc, fun y hy => (a y hy).trans (by linarith)⟩
end Sc
end Full
