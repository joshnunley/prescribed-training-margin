import Full.Gor3
/-! **Gordon's inequality for a Gaussian matrix**, compact index sets. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
namespace Gor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem half_neg : (1:ℝ≥0∞) ≤ 2 * g1 (Iic 0) := by
  have e : g1 (Ici 0) = g1 (Iic 0) := by
    have : g1.map (fun x => -x) = g1 := by rw [g1, gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← this]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1; ext x; simp
  have : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by ext x; simp
  calc (1:ℝ≥0∞) = g1 univ := measure_univ.symm
    _ ≤ g1 (Iic 0) + g1 (Ici 0) := by rw [this]; exact measure_union_le _ _
    _ = _ := by rw [e, two_mul]

/-- The bilinear form of the Gaussian matrix. -/
def bil (W : Fin n → E) (x : E) (y : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, y i * ⟪W i, x⟫
/-- The form of the two Gaussian vectors. -/
def vec (q : (Fin n → ℝ) × E) (x : E) (y : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, y i * q.1 i + ‖y‖ * ⟪q.2, x⟫

/-- Finite index sets, without the additional scalar. -/
theorem fin_two {I J : Type} [Fintype I] [Fintype J] {x : I × J → E} {y : I × J → EuclideanSpace ℝ (Fin n)} (c : I × J → ℝ) (hx : ∀ p, ‖x p‖ = 1) (same : ∀ i j j', x (i, j) = x (i, j') ∨ y (i, j) = y (i, j'))
    {η : ℝ} (hη : 0 < η) : (be E n) {W | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ -η} ≤ 2 * ((G (Fin n)).prod (stdGaussian E)) {q | ∃ i, ∀ j, vec q (x (i, j)) (y (i, j)) + c (i, j) < η} := by
  classical
  have key := gordon_fin c hx same hη
  have mB : MeasurableSet {q : (Fin n → ℝ) × E | ∀ i, ∃ j, η ≤ XB x y q (i, j) + c (i, j)} := by
    have : {q : (Fin n → ℝ) × E | ∀ i, ∃ j, η ≤ XB x y q (i, j) + c (i, j)} = ⋂ i, ⋃ j, {q | η ≤ XB x y q (i, j) + c (i, j)} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_le measurable_const (((measurable_pi_apply (i, j)).comp (XB_meas x y)).add_const _)
  have mA : MeasurableSet {q : (Fin n → E) × ℝ | ∀ i, ∃ j, -η < XA x y q (i, j) + c (i, j)} := by
    have : {q : (Fin n → E) × ℝ | ∀ i, ∃ j, -η < XA x y q (i, j) + c (i, j)} = ⋂ i, ⋃ j, {q | -η < XA x y q (i, j) + c (i, j)} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (((measurable_pi_apply (i, j)).comp (XA_meas x y)).add_const _)
  have k2 : ((be E n).prod g1) {q | ∀ i, ∃ j, -η < XA x y q (i, j) + c (i, j)}ᶜ ≤ ((G (Fin n)).prod (stdGaussian E)) {q | ∀ i, ∃ j, η ≤ XB x y q (i, j) + c (i, j)}ᶜ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    change ((be E n).prod g1).real _ ≤ ((G (Fin n)).prod (stdGaussian E)).real _
    rw [measureReal_compl mA, measureReal_compl mB, probReal_univ, probReal_univ]
    linarith
  have s1 : ({W : Fin n → E | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ -η} ×ˢ Iic (0:ℝ)) ⊆ {q | ∀ i, ∃ j, -η < XA x y q (i, j) + c (i, j)}ᶜ := by
    rintro ⟨W, γ⟩ ⟨⟨i, hi⟩, hγ⟩ hc
    obtain ⟨j, hj⟩ := hc i
    have := hi j
    have g0 : γ * ‖y (i, j)‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hγ (norm_nonneg _)
    simp only [XA] at hj
    simp only [bil] at this
    linarith
  have s2 : {q : (Fin n → ℝ) × E | ∀ i, ∃ j, η ≤ XB x y q (i, j) + c (i, j)}ᶜ = {q | ∃ i, ∀ j, vec q (x (i, j)) (y (i, j)) + c (i, j) < η} := by
    ext q; simp [XB, vec]
  calc (be E n) {W | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ -η}
      ≤ (be E n) {W | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ -η} * (2 * g1 (Iic 0)) := le_mul_of_one_le_right' half_neg
    _ = 2 * ((be E n).prod g1) ({W | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ -η} ×ˢ Iic (0:ℝ)) := by rw [Measure.prod_prod]; ring
    _ ≤ 2 * ((G (Fin n)).prod (stdGaussian E)) {q | ∃ i, ∀ j, vec q (x (i, j)) (y (i, j)) + c (i, j) < η} := by
      rw [← s2]; gcongr 2 * ?_; exact (measure_mono s1).trans k2

/-- Nets of a compact metric space. -/
theorem nets (K : Type) [MetricSpace K] [CompactSpace K] : ∃ N : ℕ → Finset K, ∀ m x, ∃ y ∈ N m, dist x y < 1 / ((m:ℝ) + 1) := by
  have h (m : ℕ) : ∃ t : Finset K, ∀ x, ∃ y ∈ t, dist x y < 1 / ((m:ℝ) + 1) := by
    obtain ⟨t, -, ht, hc⟩ := isCompact_univ.finite_cover_balls (show (0:ℝ) < 1 / ((m:ℝ) + 1) by positivity) (s := (univ : Set K))
    refine ⟨ht.toFinset, fun x => ?_⟩
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hc (mem_univ x))
    exact ⟨y, ht.mem_toFinset.mpr hy, hx⟩
  choose N hN using h
  exact ⟨N, hN⟩

/-- **Gordon's inequality for a Gaussian matrix**, compact index sets. The matrix has independent standard Gaussian rows. The first index minimizes and the second maximizes. -/
theorem gordon_cpt {I J : Type} [MetricSpace I] [CompactSpace I] [MetricSpace J] [CompactSpace J] {x : I × J → E} {y : I × J → EuclideanSpace ℝ (Fin n)} {c : I × J → ℝ} (cx : Continuous x) (cy : Continuous y) (cc : Continuous c)
    (hx : ∀ p, ‖x p‖ = 1) (same : ∀ i j j', x (i, j) = x (i, j') ∨ y (i, j) = y (i, j')) {η : ℝ} (hη : 0 < η) :
    (be E n) {W | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ 0} ≤ 2 * ((G (Fin n)).prod (stdGaussian E)) {q | ∃ i, ∀ j, vec q (x (i, j)) (y (i, j)) + c (i, j) ≤ η} := by
  obtain ⟨N, hN⟩ := nets I
  obtain ⟨M, hM⟩ := nets J
  set A : ℕ → Set (Fin n → E) := fun m => {W | ∃ i : N m, ∀ j : M m, bil W (x (i.1, j.1)) (y (i.1, j.1)) + (c (i.1, j.1) - η / 2) ≤ -(η / 4)} with hA
  set B : ℕ → Set ((Fin n → ℝ) × E) := fun m => {q | ∃ i : N m, ∀ j : M m, vec q (x (i.1, j.1)) (y (i.1, j.1)) + (c (i.1, j.1) - η / 2) < η / 4} with hB
  have AB (m : ℕ) : (be E n) (A m) ≤ 2 * ((G (Fin n)).prod (stdGaussian E)) (B m) :=
    fin_two (x := fun p : N m × M m => x (p.1.1, p.2.1)) (y := fun p => y (p.1.1, p.2.1)) (fun p => c (p.1.1, p.2.1) - η / 2) (fun p => hx _) (fun i j j' => same _ _ _) (show 0 < η / 4 by positivity)
  -- uniform continuity in the indices
  have uc {F : I × J → ℝ} (hF : Continuous F) : ∃ m0 : ℕ, ∀ m ≥ m0, ∀ p q : I × J, dist p.1 q.1 < 1 / ((m:ℝ) + 1) → dist p.2 q.2 < 1 / ((m:ℝ) + 1) → |F p - F q| < η / 4 := by
    obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hF) (η / 4) (by positivity)
    obtain ⟨m0, h0⟩ := exists_nat_one_div_lt δ0
    refine ⟨m0, fun m hm p q h1 h2 => ?_⟩
    have hm' : (m0:ℝ) ≤ m := by exact_mod_cast hm
    have : 1 / ((m:ℝ) + 1) ≤ 1 / ((m0:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hδ (max_lt (h1.trans_le (this.trans h0.le)) (h2.trans_le (this.trans h0.le)))
  have cA (W : Fin n → E) : Continuous fun p : I × J => bil W (x p) (y p) + c p := by unfold bil; fun_prop
  have cB (q : (Fin n → ℝ) × E) : Continuous fun p : I × J => vec q (x p) (y p) + c p := by unfold vec; fun_prop
  have sA : {W : Fin n → E | ∃ i, ∀ j, bil W (x (i, j)) (y (i, j)) + c (i, j) ≤ 0} ⊆ ⋃ k, ⋂ m ≥ k, A m := by
    rintro W ⟨i, hi⟩
    obtain ⟨m0, h0⟩ := uc (cA W)
    refine mem_iUnion.mpr ⟨m0, mem_iInter₂.mpr fun m hm => ?_⟩
    obtain ⟨i', hi', hd⟩ := hN m i
    refine ⟨⟨i', hi'⟩, fun j => ?_⟩
    have a := abs_lt.mp (h0 m hm (i, j.1) (i', j.1) hd (by rw [dist_self]; positivity))
    have b := hi j.1
    simp only at a ⊢
    linarith [a.1]
  have sB : ⋂ k, ⋃ m ≥ k, B m ⊆ {q | ∃ i, ∀ j, vec q (x (i, j)) (y (i, j)) + c (i, j) ≤ η} := by
    intro q hq
    obtain ⟨m0, h0⟩ := uc (cB q)
    obtain ⟨m, hm, i, hi⟩ := mem_iUnion₂.mp (mem_iInter.mp hq m0)
    refine ⟨i.1, fun j => ?_⟩
    obtain ⟨j', hj', hd⟩ := hM m j
    have a := abs_lt.mp (h0 m hm (i.1, j) (i.1, j') (by rw [dist_self]; positivity) hd)
    have b := hi ⟨j', hj'⟩
    simp only at a b ⊢
    linarith [a.2]
  have mB (m : ℕ) : MeasurableSet (B m) := by
    have : B m = ⋃ i : N m, ⋂ j : M m, {q | vec q (x (i.1, j.1)) (y (i.1, j.1)) + (c (i.1, j.1) - η / 2) < η / 4} := by ext; simp [hB]
    rw [this]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iInter fun j => measurableSet_lt ?_ measurable_const
    unfold vec; fun_prop
  have mono : Monotone fun k => ⋂ m ≥ k, A m := fun k k' hk => biInter_subset_biInter_left fun m (hm : m ≥ k') => hk.trans hm
  have anti : Antitone fun k => ⋃ m ≥ k, B m := fun k k' hk => biUnion_subset_biUnion_left fun m (hm : m ≥ k') => hk.trans hm
  have tB := tendsto_measure_iInter_atTop (μ := (G (Fin n)).prod (stdGaussian E)) (fun k => (MeasurableSet.biUnion (to_countable _) fun m _ => mB m).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  refine (measure_mono sA).trans (le_trans ?_ (mul_le_mul_right (measure_mono sB) 2))
  rw [mono.measure_iUnion]
  refine iSup_le fun k => ge_of_tendsto (ENNReal.Tendsto.const_mul tB (Or.inr (by norm_num))) ((eventually_ge_atTop k).mono fun k' hk => ?_)
  refine (measure_mono (iInter₂_subset k' hk)).trans ((AB k').trans (mul_le_mul_right (measure_mono ?_) 2))
  exact subset_iUnion₂ (s := fun m (_ : m ≥ k') => B m) k' le_rfl
end Gor
end Full
