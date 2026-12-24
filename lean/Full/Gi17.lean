import Full.Gi16
/-! **Empirical laws converge in quadratic transport**, also along lists that are only close to independent lists. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] {n : ℕ} {ν : Measure (S × ℝ)}

theorem rcost_meas : Measurable fun x : (S × ℝ) × (S × ℝ) => rcost x.1 x.2 := by
  classical
  have m : Measurable fun x : (S × ℝ) × (S × ℝ) => (x.1.1, x.2.1) := by fun_prop
  have mS : MeasurableSet {x : (S × ℝ) × (S × ℝ) | x.1.1 = x.2.1} := m (Set.toFinite {c : S × S | c.1 = c.2}).measurableSet
  unfold rcost
  exact (Measurable.ite mS measurable_const measurable_const).add (by fun_prop)

/-- Mark and cell. -/
def mcell (R δ : ℝ) (L : ℕ) (x : S × ℝ) : S × Fin (L + 2) := (x.1, cellj R δ L x.2)
theorem mcell_meas (R δ : ℝ) (L : ℕ) : Measurable (mcell R δ L : S × ℝ → S × Fin (L + 2)) := measurable_fst.prodMk ((cellj_meas R δ L).comp measurable_snd)

/-- **Transport bound for a list** from its cell frequencies and its tail. -/
theorem det_cpl [IsProbabilityMeasure ν] (hn : 0 < n) {R δ : ℝ} {L : ℕ} (hδ : 0 < δ) (hL : 2 * R / δ ≤ L) {y : Fin n → S × ℝ} {a τ τ' : ℝ}
    (hc : ∑ c, |avr ((mcell R δ L ⁻¹' {c}).indicator fun _ => (1:ℝ)) y - ν.real (mcell R δ L ⁻¹' {c})| ≤ a) (ht : avr (fun x : S × ℝ => tlr R x.2) y ≤ τ) (it : Integrable (fun x : S × ℝ => tlr R x.2) ν) (ht' : ∫ x, tlr R x.2 ∂ν ≤ τ') :
    ∃ Γ : Measure (Fin n × (S × ℝ)), Coupling (unif n) ν Γ ∧ ∫⁻ x, ENNReal.ofReal (rcost (y x.1) x.2) ∂Γ ≤ ENNReal.ofReal (δ ^ 2 + (1 + 4 * R ^ 2) * a + 4 * τ + 4 * τ') := by
  have := unif_prob hn
  have my : Measurable y := measurable_of_finite y
  have mc : Measurable (mcell R δ L : S × ℝ → S × Fin (L + 2)) := mcell_meas R δ L
  have a0 : 0 ≤ a := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hc
  have τ0 : 0 ≤ τ := (div_nonneg (Finset.sum_nonneg fun i _ => tlr_nn R (y i).2) (Nat.cast_nonneg _)).trans ht
  have τ0' : 0 ≤ τ' := (integral_nonneg fun x : S × ℝ => tlr_nn R x.2).trans ht'
  obtain ⟨Γ, hΓ, bΓ⟩ := qcpl (μ := unif n) (ν := ν) (q1 := fun i => mcell R δ L (y i)) (q2 := mcell R δ L) (mc.comp my) mc
  have := hΓ.1
  have e1 (c : S × Fin (L + 2)) : (unif n).real ((fun i => mcell R δ L (y i)) ⁻¹' {c}) = avr ((mcell R δ L ⁻¹' {c}).indicator fun _ => (1:ℝ)) y := by rw [unif_real hn]; rfl
  simp only [e1] at bΓ
  have bΓ := bΓ.trans (ENNReal.ofReal_le_ofReal hc)
  refine ⟨Γ, hΓ, ?_⟩
  have m0 : Measurable fun x : Fin n × (S × ℝ) => mcell R δ L (y x.1) := mc.comp (my.comp measurable_fst)
  have m1 : Measurable fun x : Fin n × (S × ℝ) => mcell R δ L x.2 := mc.comp measurable_snd
  have mS : MeasurableSet {x : Fin n × (S × ℝ) | mcell R δ L (y x.1) ≠ mcell R δ L x.2} := (m0.prodMk m1) (Set.toFinite {c : (S × Fin (L + 2)) × (S × Fin (L + 2)) | c.1 ≠ c.2}).measurableSet
  have mt : Measurable fun x : S × ℝ => ENNReal.ofReal (4 * tlr R x.2) := (((tlr_meas R).comp measurable_snd).const_mul 4).ennreal_ofReal
  have m3 : Measurable fun x : Fin n × (S × ℝ) => ENNReal.ofReal (4 * tlr R (y x.1).2) := mt.comp (my.comp measurable_fst)
  have m4 : Measurable fun x : Fin n × (S × ℝ) => ENNReal.ofReal (4 * tlr R x.2.2) := mt.comp measurable_snd
  have m2 : Measurable ({x : Fin n × (S × ℝ) | mcell R δ L (y x.1) ≠ mcell R δ L x.2}.indicator fun _ => ENNReal.ofReal (1 + 4 * R ^ 2)) := measurable_const.indicator mS
  have pt (x : Fin n × (S × ℝ)) : ENNReal.ofReal (rcost (y x.1) x.2) ≤ ENNReal.ofReal (δ ^ 2) + {x : Fin n × (S × ℝ) | mcell R δ L (y x.1) ≠ mcell R δ L x.2}.indicator (fun _ => ENNReal.ofReal (1 + 4 * R ^ 2)) x +
      ENNReal.ofReal (4 * tlr R (y x.1).2) + ENNReal.ofReal (4 * tlr R x.2.2) := grid_le hδ hL (y x.1) x.2
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ m4, lintegral_add_right _ m3, lintegral_add_right _ m2, lintegral_const, measure_univ, mul_one, lintegral_indicator_const mS]
  have c1 : ∫⁻ x : Fin n × (S × ℝ), ENNReal.ofReal (4 * tlr R (y x.1).2) ∂Γ ≤ ENNReal.ofReal (4 * τ) := by
    have b := lintegral_map (μ := Γ) (f := fun i : Fin n => ENNReal.ofReal (4 * tlr R (y i).2)) (mt.comp my) measurable_fst
    rw [hΓ.2.1] at b
    rw [← b, unif_lint hn (f := fun i => 4 * tlr R (y i).2) fun i => mul_nonneg (by norm_num) (tlr_nn R _), ← Finset.mul_sum, mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by norm_num))
  have c2 : ∫⁻ x : Fin n × (S × ℝ), ENNReal.ofReal (4 * tlr R x.2.2) ∂Γ ≤ ENNReal.ofReal (4 * τ') := by
    have b := lintegral_map (μ := Γ) mt measurable_snd
    rw [hΓ.2.2] at b
    rw [← b, ← ofReal_integral_eq_lintegral_ofReal (it.const_mul 4) (Eventually.of_forall fun x => mul_nonneg (by norm_num) (tlr_nn R _)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht' (by norm_num))
  have c3 : ENNReal.ofReal (1 + 4 * R ^ 2) * Γ {x : Fin n × (S × ℝ) | mcell R δ L (y x.1) ≠ mcell R δ L x.2} ≤ ENNReal.ofReal ((1 + 4 * R ^ 2) * a) := by
    rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right bΓ _
  have e : ENNReal.ofReal (δ ^ 2 + (1 + 4 * R ^ 2) * a + 4 * τ + 4 * τ') = ENNReal.ofReal (δ ^ 2) + ENNReal.ofReal ((1 + 4 * R ^ 2) * a) + ENNReal.ofReal (4 * τ) + ENNReal.ofReal (4 * τ') := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [e]
  exact add_le_add (add_le_add (add_le_add le_rfl c3) c1) c2

/-- A list has a coupling with small cost. -/
def Gls (ν : Measure (S × ℝ)) (ε : ℝ) (y : Fin n → S × ℝ) : Prop := ∃ Γ : Measure (Fin n × (S × ℝ)), Coupling (unif n) ν Γ ∧ ∫⁻ x, ENNReal.ofReal (rcost (y x.1) x.2) ∂Γ ≤ ENNReal.ofReal ε

/-- **From a list to a nearby list.** -/
theorem det_emp (hn : 0 < n) {Y y : Fin n → S × ℝ} {ε b : ℝ} (hy : Gls ν ε y) (e0 : 0 ≤ ε) (hb : (∑ i, rcost (Y i) (y i)) / n ≤ b) :
    ∃ Γ : Measure ((S × ℝ) × (S × ℝ)), Coupling (emp Y) ν Γ ∧ ∫⁻ x, ENNReal.ofReal (rcost x.1 x.2) ∂Γ ≤ ENNReal.ofReal (2 * b + 2 * ε) := by
  obtain ⟨Γ, hΓ, bΓ⟩ := hy
  have := hΓ.1
  have mY : Measurable Y := measurable_of_finite Y
  have my : Measurable y := measurable_of_finite y
  have mM : Measurable (Prod.map Y id : Fin n × (S × ℝ) → (S × ℝ) × (S × ℝ)) := mY.prodMap measurable_id
  have b0 : 0 ≤ b := (div_nonneg (Finset.sum_nonneg fun i _ => rcost_nn _ _) (Nat.cast_nonneg _)).trans hb
  refine ⟨Γ.map (Prod.map Y id), ⟨Measure.isProbabilityMeasure_map mM.aemeasurable, ?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst mM, ← emp_map, ← hΓ.2.1, Measure.map_map mY measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd mM, ← hΓ.2.2]; rfl
  · have mc : Measurable fun x : (S × ℝ) × (S × ℝ) => ENNReal.ofReal (rcost x.1 x.2) := rcost_meas.ennreal_ofReal
    rw [lintegral_map mc mM]
    have m1 : Measurable fun x : Fin n × (S × ℝ) => ENNReal.ofReal (2 * rcost (y x.1) x.2) := by
      have a : Measurable fun x : Fin n × (S × ℝ) => (y x.1, x.2) := (my.comp measurable_fst).prodMk measurable_snd
      have := (rcost_meas.comp a).const_mul 2
      exact this.ennreal_ofReal
    have pt (x : Fin n × (S × ℝ)) : ENNReal.ofReal (rcost (Prod.map Y id x).1 (Prod.map Y id x).2) ≤ ENNReal.ofReal (2 * rcost (Y x.1) (y x.1)) + ENNReal.ofReal (2 * rcost (y x.1) x.2) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (rcost_nn _ _)) (mul_nonneg (by norm_num) (rcost_nn _ _))]
      exact ENNReal.ofReal_le_ofReal (rcost_tri _ _ _)
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_right _ m1, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · have b := lintegral_map (μ := Γ) (f := fun i : Fin n => ENNReal.ofReal (2 * rcost (Y i) (y i))) (measurable_of_finite _) measurable_fst
      rw [hΓ.2.1] at b
      rw [← b, unif_lint hn (f := fun i => 2 * rcost (Y i) (y i)) fun i => mul_nonneg (by norm_num) (rcost_nn _ _), ← Finset.mul_sum, mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (by norm_num))
    · have e (x : Fin n × (S × ℝ)) : ENNReal.ofReal (2 * rcost (y x.1) x.2) = ENNReal.ofReal 2 * ENNReal.ofReal (rcost (y x.1) x.2) := ENNReal.ofReal_mul (by norm_num)
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
      exact mul_le_mul_right bΓ _

/-- Lists near a good list. -/
def nbd (ν : Measure (S × ℝ)) (ε : ℝ) (n : ℕ) : Set (Fin n → S × ℝ) := {Y | ∃ y, Gls ν ε y ∧ ∑ i, rcost (Y i) (y i) < ε * n}

theorem nbd_meas (ν : Measure (S × ℝ)) (ε : ℝ) (n : ℕ) : MeasurableSet (nbd ν ε n) := by
  classical
  have e : nbd ν ε n = ⋃ m : Fin n → S, {Y | (fun i => (Y i).1) = m} ∩ (fun Y i => (Y i).2) ⁻¹' (⋃ y ∈ {y : Fin n → S × ℝ | Gls ν ε y}, {z : Fin n → ℝ | ∑ i, rcost (m i, z i) (y i) < ε * n}) := by
    ext Y
    simp only [nbd, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨_, rfl, y, h1, h2⟩
    · rintro ⟨m, rfl, y, h1, h2⟩; exact ⟨y, h1, h2⟩
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_
  · have a : Measurable fun (Y : Fin n → S × ℝ) i => (Y i).1 := by fun_prop
    exact a (measurableSet_singleton m)
  · have a : Measurable fun (Y : Fin n → S × ℝ) i => (Y i).2 := by fun_prop
    refine a (IsOpen.measurableSet (isOpen_biUnion fun y _ => isOpen_lt ?_ continuous_const))
    simp only [rcost]
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs <;> fun_prop
end Full
