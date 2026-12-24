import Full.Gi17
/-! **Law of large numbers in quadratic transport**, and its transfer along a coupling. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] {n : ℕ} {ν : Measure (S × ℝ)}

theorem Sm.fin {ι I : Type} [Fintype I] {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : I → ∀ k, Set (Ω k)} (h : ∀ c, Sm F μ (A c)) : Sm F μ fun k => ⋃ c, A c k := by
  have := tendsto_finsetSum Finset.univ fun c (_ : c ∈ Finset.univ) => h c
  rw [Finset.sum_const_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun k => measure_iUnion_fintype_le _ _

/-- Tails of the second moment vanish. -/
theorem tlr_lim (i2 : Integrable (fun x : S × ℝ => x.2 ^ 2) ν) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ Integrable (fun x : S × ℝ => tlr R x.2) ν ∧ ∫ x, tlr R x.2 ∂ν ≤ ε := by
  have m (R : ℝ) : Measurable fun x : S × ℝ => tlr R x.2 := (tlr_meas R).comp measurable_snd
  have b (R z : ℝ) : ‖tlr R z‖ ≤ z ^ 2 := by
    rw [Real.norm_of_nonneg (tlr_nn R z)]; unfold tlr; split_ifs; exacts [le_rfl, sq_nonneg _]
  have t := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun (n : ℕ) (x : S × ℝ) => tlr n x.2) (f := fun _ => 0) (fun x => x.2 ^ 2) (fun n => (m n).aestronglyMeasurable) i2
    (fun n => Eventually.of_forall fun x => b n x.2) (Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge |x.2|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : |x.2| ≤ n := hN.trans (by exact_mod_cast hn)
      rw [tlr, if_neg (not_lt.mpr this)])
  rw [integral_zero] at t
  obtain ⟨n, h1, h2⟩ := ((t.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast h2, i2.mono' (m n).aestronglyMeasurable (Eventually.of_forall fun x => b n x.2), h1⟩

/-- **Independent lists are good** with probability tending to one. -/
theorem iid_lim [IsProbabilityMeasure ν] (i2 : Integrable (fun x : S × ℝ => x.2 ^ 2) ν) {ε : ℝ} (hε : 0 < ε) : Sm atTop (fun n => Measure.pi fun _ : Fin n => ν) fun _ => {y | ¬ Gls ν ε y} := by
  obtain ⟨R, R0, it, hR⟩ := tlr_lim i2 (show 0 < ε / 32 by positivity)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, δ ^ 2 = ε / 4 := ⟨√(ε / 4), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * R / δ)
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, (1 + 4 * R ^ 2) * a = ε / 4 := ⟨ε / 4 / (1 + 4 * R ^ 2), by positivity, by field_simp⟩
  have cI : (0:ℝ) < (Fintype.card (S × Fin (L + 2)) : ℝ) + 1 := by positivity
  set e := a / ((Fintype.card (S × Fin (L + 2)) : ℝ) + 1) with he
  have e0 : 0 < e := by positivity
  have mc : Measurable (mcell R δ L : S × ℝ → S × Fin (L + 2)) := mcell_meas R δ L
  have mi (c : S × Fin (L + 2)) : MeasurableSet (mcell R δ L ⁻¹' {c} : Set (S × ℝ)) := mc (measurableSet_singleton c)
  have l1 (c : S × Fin (L + 2)) := lln (μ := ν) (φ := (mcell R δ L ⁻¹' {c}).indicator fun _ => (1:ℝ)) (measurable_const.indicator (mi c)) ((integrable_const (1:ℝ)).indicator (mi c)) e0
  have l2 := lln (μ := ν) (φ := fun x : S × ℝ => tlr R x.2) ((tlr_meas R).comp measurable_snd) it (show 0 < ε / 32 by positivity)
  refine ((Sm.fin l1).union l2).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn y hy
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine hy ?_
  have h3 (c : S × Fin (L + 2)) : |avr ((mcell R δ L ⁻¹' {c}).indicator fun _ => (1:ℝ)) y - ν.real (mcell R δ L ⁻¹' {c})| ≤ e := by
    have := h1 c
    rwa [integral_indicator_const _ (mi c), smul_eq_mul, mul_one] at this
  have h4 : ∑ c : S × Fin (L + 2), |avr ((mcell R δ L ⁻¹' {c}).indicator fun _ => (1:ℝ)) y - ν.real (mcell R δ L ⁻¹' {c})| ≤ a := by
    refine (Finset.sum_le_sum fun c _ => h3 c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, mul_div_assoc', div_le_iff₀ cI]
    linarith
  have h5 : avr (fun x : S × ℝ => tlr R x.2) y ≤ ε / 16 := by linarith [(abs_le.mp h2).2]
  obtain ⟨Γ, hΓ, bΓ⟩ := det_cpl hn δ0 hL h4 h5 it hR
  exact ⟨Γ, hΓ, bΓ.trans (ENNReal.ofReal_le_ofReal (by rw [hδ, ha]; linarith))⟩

/-- **Transfer along a coupling.** Lists `Y` that are close to independent lists in a coupling have an empirical law close to `ν` in quadratic transport. -/
theorem emp_near [IsProbabilityMeasure ν] {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (hn : 0 < n) {P : Measure Ω} {P' : Measure Ω'} {Γ : Measure (Ω × Ω')} (h1 : Γ.map Prod.fst = P) (h2 : Γ.map Prod.snd = P')
    {Y : Ω → Fin n → S × ℝ} (mY : Measurable Y) {y : Ω' → Fin n → S × ℝ} (my : Measurable y) (hy : P'.map y = Measure.pi fun _ : Fin n => ν) {ε a b : ℝ} (hε : 0 < ε) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hG : (Measure.pi fun _ : Fin n => ν) {y | ¬ Gls ν (ε / 4) y} ≤ ENNReal.ofReal a) (hc : Γ {q | ¬ ∑ i, rcost (Y q.1 i) (y q.2 i) < ε / 4 * n} ≤ ENNReal.ofReal b) :
    P {ω | ¬ ∃ Δ : Measure ((S × ℝ) × (S × ℝ)), Coupling (emp (Y ω)) ν Δ ∧ ∫⁻ x, ENNReal.ofReal (rcost x.1 x.2) ∂Δ ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal (a + b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have mN := nbd_meas ν (ε / 4) n
  have s1 : {ω | ¬ ∃ Δ : Measure ((S × ℝ) × (S × ℝ)), Coupling (emp (Y ω)) ν Δ ∧ ∫⁻ x, ENNReal.ofReal (rcost x.1 x.2) ∂Δ ≤ ENNReal.ofReal ε} ⊆ Y ⁻¹' (nbd ν (ε / 4) n)ᶜ := by
    intro ω hω hh
    obtain ⟨y, hy, hs⟩ := hh
    obtain ⟨Δ, hΔ, bΔ⟩ := det_emp hn (b := ε / 4) hy (by positivity) (by rw [div_le_iff₀ n0]; exact hs.le)
    exact hω ⟨Δ, hΔ, bΔ.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  refine (measure_mono s1).trans ?_
  rw [← h1, Measure.map_apply measurable_fst (mY mN.compl)]
  have s2 : Prod.fst ⁻¹' (Y ⁻¹' (nbd ν (ε / 4) n)ᶜ) ⊆ (Prod.snd ⁻¹' (y ⁻¹' {y | ¬ Gls ν (ε / 4) y})) ∪ {q : Ω × Ω' | ¬ ∑ i, rcost (Y q.1 i) (y q.2 i) < ε / 4 * n} := by
    intro q hq
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at hcon
    exact hq ⟨y q.2, hcon.1, hcon.2⟩
  refine (measure_mono s2).trans (ub ?_ hc a0 b0)
  refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
  rw [h2]
  refine (Measure.le_map_apply my.aemeasurable _).trans ?_
  rw [hy]; exact hG
end Full
