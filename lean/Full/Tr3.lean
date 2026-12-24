import Full.Tr2
/-! **Excluded and attained alignments for the sample.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p r ε κ κ' c t : ℝ} {d n : ℕ}

/-- Samples and axes with a unit vector of margin at least `κ` and inner product with the axis in `K`. -/
theorem ex_closed (κ : ℝ) {K : Set ℝ} (hK : IsClosed K) : IsClosed {q : (Fin n → Ed d) × Ed d | ∃ w : Ed d, ‖w‖ = 1 ∧ (∀ i, κ ≤ ⟪q.1 i, w⟫) ∧ ⟪w, q.2⟫ ∈ K} := by
  let T : Set (((Fin n → Ed d) × Ed d) × Metric.sphere (0 : Ed d) 1) := {q | (∀ i, κ ≤ ⟪q.1.1 i, q.2.1⟫) ∧ ⟪q.2.1, q.1.2⟫ ∈ K}
  have cT : IsClosed T := by
    refine IsClosed.inter ?_ (hK.preimage (by fun_prop))
    have : {q : ((Fin n → Ed d) × Ed d) × Metric.sphere (0 : Ed d) 1 | ∀ i, κ ≤ ⟪q.1.1 i, q.2.1⟫} = ⋂ i, {q | κ ≤ ⟪q.1.1 i, q.2.1⟫} := by ext; simp
    change IsClosed {q : ((Fin n → Ed d) × Ed d) × Metric.sphere (0 : Ed d) 1 | ∀ i, κ ≤ ⟪q.1.1 i, q.2.1⟫}
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (f := fun _ => κ) (g := fun q : ((Fin n → Ed d) × Ed d) × Metric.sphere (0 : Ed d) 1 => ⟪q.1.1 i, q.2.1⟫) continuous_const (by fun_prop)
  have := isClosedMap_fst_of_compactSpace (X := (Fin n → Ed d) × Ed d) (Y := Metric.sphere (0 : Ed d) 1) T cT
  convert this using 1
  ext q
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨(q, ⟨w, by simpa using h1⟩), ⟨h2, h3⟩, rfl⟩
  · rintro ⟨⟨q', w⟩, ⟨h2, h3⟩, rfl⟩; exact ⟨w.1, by simp, h2, h3⟩

/-- Samples and axes for which the open convex set is not empty. -/
theorem kv_open2 (κ c : ℝ) : IsOpen {q : (Fin n → Ed d) × Ed d | (Kv κ c q.1 q.2).Nonempty} := by
  have : {q : (Fin n → Ed d) × Ed d | (Kv κ c q.1 q.2).Nonempty} = ⋃ (w : Ed d) (_ : ‖w‖ < 1), ((⋂ i, {q | κ < ⟪q.1 i, w⟫}) ∩ {q | c < ⟪w, q.2⟫}) := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    exact Iff.rfl
  rw [this]
  refine isOpen_iUnion fun w => isOpen_iUnion fun _ => IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) ?_
  · exact isOpen_lt (f := fun _ => κ) (g := fun q : (Fin n → Ed d) × Ed d => ⟪q.1 i, w⟫) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ => c) (g := fun q : (Fin n → Ed d) × Ed d => ⟪w, q.2⟫) continuous_const (by fun_prop)

theorem dfn_near {X X' : Fin n → Ed d} {w : Ed d} (hw : ‖w‖ = 1) (H : ∀ i, κ ≤ ⟪X i, w⟫) : dfn κ X' w ≤ √(∑ i, ‖X i - X' i‖ ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) ?_) 2)
  have := (le_abs_self _).trans (abs_real_inner_le_norm (X i - X' i) w)
  rw [hw, mul_one, inner_sub_left] at this
  linarith [H i]

theorem comb_near (X X' : Fin n → Ed d) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) : ‖∑ i, y i • X i - ∑ i, y i • X' i‖ ≤ √(∑ i, ‖X i - X' i‖ ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have := cs_sum (fun i => |y i|) fun i => ‖X i - X' i‖
  simp only [sq_abs] at this
  rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow, Real.sqrt_one, one_mul] at this
  exact (le_abs_self _).trans this

section
variable [Fintype S] [MeasurableSingletonClass S]
namespace Mx
variable (H : Mx π h r p)
include H

theorem tr_sm {A : ∀ k : ℕ × ℕ, Set (Fin k.2 → S × Ed k.1)} (mA : ∀ᶠ k in Rg r, MeasurableSet (A k))
    (hA : ∀ δ > 0, ∃ ε > 0, ∃ B : ∀ k : ℕ × ℕ, Set (Rv k.1 k.2), (∀ᶠ k in Rg r, rvl (zfl π h p) k.1 k.2 (B k) ≤ ENNReal.ofReal δ) ∧
      ∀ᶠ k in Rg r, ∀ x (q : Rv k.1 k.2), ‖q.1‖ = 1 → ∑ i, ‖rws x i - rfm q i‖ ^ 2 ≤ ε * k.2 → ‖fitDir h k.1 k.2 x - q.1‖ ^ 2 ≤ ε → x ∈ A k → q ∈ B k) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) A := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have t : min δ 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have t0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' t
  obtain ⟨ε, ε0, B, h1, h2⟩ := hA _ (half_pos t0)
  filter_upwards [H.tr (lt_min ε0 (half_pos t0)), h1, h2, mA, Rg.pos] with k a b c d k0
  have m1 := min_le_left ε ((min δ 1).toReal / 2)
  refine (a (A k) (B k) d fun x q hq x1 x2 => c x q hq (x1.trans (mul_le_mul_of_nonneg_right m1 k0.le)) (x2.trans m1)).trans ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _)) b).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal t]; exact min_le_left _ _

theorem pair_meas [Nontrivial (Ed d)] : Measurable fun x : Fin n → S × Ed d => (rws x, fitDir h d n x) := rws_meas.prodMk H.fd_meas

theorem nontriv : ∀ᶠ k in Rg r, Nontrivial (Ed k.1) := by
  filter_upwards [(Rg.dim H.r0).eventually_ge_atTop 1] with k d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  infer_instance

/-- **Excluded alignments**: with high probability no unit vector has margin at least `κ` and inner product with the fitted direction in `K`. -/
theorem no_dir (hν : Sc (zfl π h p)) {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hf : ∀ c ∈ K, forb (zfl π h p) r κ c) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ∃ w : Ed k.1, ‖w‖ = 1 ∧ (∀ i, κ ≤ ⟪rws x i, w⟫) ∧ ⟪w, fitDir h k.1 k.2 x⟫ ∈ K} := by
  obtain ⟨δ, δ0, hδ⟩ := hν.forb_nhd hK hKi hf
  obtain ⟨η, η0, E⟩ := hν.excl H.r0 (K := Metric.cthickening δ K ∩ Icc (-1:ℝ) 1) (hK.cthickening.inter_right isClosed_Icc) inter_subset_right hδ
  refine H.tr_sm ?_ fun δ' hδ' => ⟨min (η ^ 2) (δ ^ 2), by positivity, _, E.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hδ')), ?_⟩
  · filter_upwards [H.nontriv] with k _
    exact H.pair_meas (ex_closed κ hK.isClosed).measurableSet
  · filter_upwards [Rg.pos] with k k0 x q hq x1 x2
    rintro ⟨w, w1, w2, w3⟩
    refine ⟨w, w1, ⟨?_, ?_⟩, ?_⟩
    · refine Metric.mem_cthickening_of_dist_le _ _ _ _ w3 ?_
      rw [Real.dist_eq, ← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [w1, one_mul, norm_sub_rev]
      exact le_of_sq_le_sq (x2.trans (min_le_right _ _)) δ0.le
    · have := abs_real_inner_le_norm w q.1
      rw [w1, hq, one_mul] at this
      exact abs_le.mp this
    · refine (dfn_near w1 w2).trans ?_
      rw [← Real.sqrt_sq η0.le, ← Real.sqrt_mul (sq_nonneg η)]
      exact Real.sqrt_le_sqrt (x1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) k0.le))

/-- **Attained alignments**: with high probability the open convex set is not empty. -/
theorem some_dir (hν : Sc (zfl π h p)) (hκ : κ < κ') (hc : c < ell t) (hD : Dk (zfl π h p) κ' t < ENNReal.ofReal r)
    (hb : κ' * √(1 + t ^ 2) * (∫ q, q.2 ∂(zfl π h p)) < t * ∫ q, q.2 * q.1 ∂(zfl π h p)) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ¬ (‖fitDir h k.1 k.2 x‖ = 1 ∧ (Kv κ c (rws x) (fitDir h k.1 k.2 x)).Nonempty)} := by
  obtain ⟨η, η0, E⟩ := hν.slack H.r0 hD hb
  have key : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ‖fitDir h k.1 k.2 x‖ = 1 ∧ ¬ (Kv κ c (rws x) (fitDir h k.1 k.2 x)).Nonempty} := by
    refine H.tr_sm ?_ fun δ hδ => ?_
    · filter_upwards [H.nontriv] with k _
      exact (measurableSet_eq_fun H.fd_meas.norm measurable_const).inter (H.pair_meas (kv_open2 κ c).measurableSet).compl
    · obtain ⟨C, C0, hC⟩ := op_tight hν H.r0 (half_pos hδ)
      set a := η / (2 * ((1 + |t|) + (2 + |t|) * C)) with ha
      have a0 : 0 < a := by positivity
      refine ⟨a ^ 2, by positivity, fun k => {q | ∃ y ∈ Sv k.2, slk (rfm q) q.1 κ' t y ≤ η * √(k.2:ℝ)} ∪ {q | ∃ y : EuclideanSpace ℝ (Fin k.2), y ∈ Sv k.2 ∧ C * √(k.2:ℝ) < ‖∑ i, y i • rfm q i‖}, ?_, ?_⟩
      · filter_upwards [E.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))), hC] with k h1 h2
        refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      · filter_upwards [Rg.pos] with k k0 x q hq x1 x2
        rintro ⟨w1, w2⟩
        by_contra hcon
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
        obtain ⟨b1, b2⟩ := hcon
        refine w2 (kv_ne w1 hκ hc fun y hy => ?_)
        have sn := Real.sqrt_pos.mpr k0
        have n1 := slk_near (κ := κ') (t := t) (X := rws x) (X' := rfm q) w1 hq (b2 y hy) (comb_near (rws x) (rfm q) hy.2)
        have n2 : √(∑ i, ‖rws x i - rfm q i‖ ^ 2) ≤ a * √(k.2:ℝ) := by
          rw [← Real.sqrt_sq a0.le, ← Real.sqrt_mul (sq_nonneg a)]; exact Real.sqrt_le_sqrt x1
        have n3 : ‖fitDir h k.1 k.2 x - q.1‖ ≤ a := le_of_sq_le_sq x2 a0.le
        have n4 : (1 + |t|) * √(∑ i, ‖rws x i - rfm q i‖ ^ 2) + (2 + |t|) * (C * √(k.2:ℝ) * ‖fitDir h k.1 k.2 x - q.1‖) ≤ η / 2 * √(k.2:ℝ) := by
          have e1 : η / 2 * √(k.2:ℝ) = (1 + |t|) * (a * √(k.2:ℝ)) + (2 + |t|) * (C * √(k.2:ℝ) * a) := by
            have : a * ((1 + |t|) + (2 + |t|) * C) = η / 2 := by rw [ha]; field_simp
            rw [← this]; ring
          rw [e1]; gcongr
        have n5 := b1 y hy
        have : 0 < η / 2 * √(k.2:ℝ) := by positivity
        linarith
  refine (key.union H.fd_one).mono (Eventually.of_forall fun k x hx => ?_)
  by_cases h1 : ‖fitDir h k.1 k.2 x‖ = 1
  · exact Or.inl ⟨h1, fun h2 => hx ⟨h1, h2⟩⟩
  · exact Or.inr h1
end Mx
end
end Full
