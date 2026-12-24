import Full.Gi14
import Full.Gi19
import Full.Theorem1
/-! **Proposition 9 of the paper**: prediction of the fitted column and of the rows. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] {π : Measure S} {h χ : S → ℝ → ℝ} {p l K : ℝ}

/-- **Quadratic transport**: some coupling of the two laws has `E[1{M ≠ M'} + |Z - Z'|²] ≤ ε`. -/
def Wclose (μ ν : Measure (S × ℝ)) (ε : ℝ) : Prop := ∃ Δ : Measure ((S × ℝ) × (S × ℝ)), Coupling μ ν Δ ∧ ∫⁻ x, ENNReal.ofReal (rcost x.1 x.2) ∂Δ ≤ ENNReal.ofReal ε

/-- The function `kz` is `E[χ(M, G) | M]`. -/
theorem kz_cond (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (A : Set S) :
    ∫ q in Prod.fst ⁻¹' A, χ q.1 q.2 ∂(markLaw π h) = ∫ q in Prod.fst ⁻¹' A, kz h χ q.1 ∂(markLaw π h) := by
  classical
  have ch := M.chan
  have := ch.prob
  have mA : MeasurableSet (Prod.fst ⁻¹' A : Set (S × ℝ)) := measurable_fst (Set.toFinite A).measurableSet
  have i1 := hx_prod M mχ bχ
  have i2 : Integrable (fun q : S × ℝ => kz h χ q.1 * h q.1 q.2) (π.prod g1) := by
    refine Integrable.mono' (ch.int.const_mul K) (((measurable_of_finite (kz h χ)).comp measurable_fst).mul ch.meas).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M.nn _ _)]
    exact mul_le_mul_of_nonneg_right (kz_bd M bχ q.1) (M.nn _ _)
  rw [← integral_indicator mA, ← integral_indicator mA, mark_int ch, mark_int ch]
  have e1 (q : S × ℝ) : h q.1 q.2 * (Prod.fst ⁻¹' A : Set (S × ℝ)).indicator (fun q : S × ℝ => χ q.1 q.2) q = A.indicator (fun _ => (1:ℝ)) q.1 * hx h χ q.1 q.2 := by
    by_cases a : q.1 ∈ A
    · rw [indicator_of_mem (by exact a), indicator_of_mem a, one_mul, hx]
    · rw [indicator_of_notMem (by exact a), indicator_of_notMem a, mul_zero, zero_mul]
  have e2 (q : S × ℝ) : h q.1 q.2 * (Prod.fst ⁻¹' A : Set (S × ℝ)).indicator (fun q : S × ℝ => kz h χ q.1) q = A.indicator (fun _ => (1:ℝ)) q.1 * (kz h χ q.1 * h q.1 q.2) := by
    by_cases a : q.1 ∈ A
    · rw [indicator_of_mem (by exact a), indicator_of_mem a, one_mul, mul_comm]
    · rw [indicator_of_notMem (by exact a), indicator_of_notMem a, mul_zero, zero_mul]
  have mI : Measurable fun q : S × ℝ => A.indicator (fun _ => (1:ℝ)) q.1 := (measurable_of_finite (A.indicator fun _ => (1:ℝ))).comp measurable_fst
  have bI (q : S × ℝ) : ‖A.indicator (fun _ => (1:ℝ)) q.1‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (by simp)
  simp only [e1, e2]
  rw [integral_prod _ (i1.bdd_mul mI.aestronglyMeasurable (Eventually.of_forall bI)), integral_prod _ (i2.bdd_mul mI.aestronglyMeasurable (Eventually.of_forall bI))]
  refine integral_congr_ae (Eventually.of_forall fun m => ?_)
  simp only [integral_const_mul, M.one, mul_one]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (h m x) (χ m x))

/-- **Proposition 9 (prediction of the fitted column and of the rows).** Let `n → ∞` and `d / n → u² > 0`, and let `p` be the unique maximizer of `Ψ(q) + (u²/2)(q + log(1 - q))` over `0 ≤ q < 1`.
Let `χ` be bounded and measurable.

For `p > 0` the empirical law of `(M_i, ⟪X_i, e⟫)` tends in probability to the law `mzl` of `(M, ζ)` in quadratic transport, where `e` is the fitted axis. For every rule
`k(j, ζ) = E[χ(M, G) | M = j, ζ]` in the sense of `Rule`, and every vector `c` with `∑ c_i² ≤ n` that is computed from the data, the axis and independent randomness,
`(1/n) ∑ c_i (χ(M_i, G_i) - k(M_i, ⟪X_i, e⟫)) → 0` in probability, where `G_i = ⟪X_i, v⟫` for the oriented direction `v`.

For `p = 0` the same holds with `k(j) = E[χ(M, G) | M = j]`, without the axis and the orientation. -/
theorem proposition9 (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) {u : ℝ} (hu : 0 < u) (hp : p ∈ Ico (0:ℝ) 1)
    (hmax : ∀ q ∈ Ico (0:ℝ) 1, q ≠ p → Psi π h q + u ^ 2 / 2 * (q + Real.log (1 - q)) < Psi π h p + u ^ 2 / 2 * (p + Real.log (1 - p)))
    {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) :
    (0 < p →
      (∀ ε > 0, Tendsto (fun k => (((smp π h (d k) (n k)).map Prod.snd).prod (stdGaussian (Ed (d k))))
        {q | ¬ Wclose (emp fun i => ((q.1 i).1, ⟪(q.1 i).2, fitAxis h (d k) (n k) q.1 q.2⟫)) (mzl π h p) ε}) atTop (𝓝 0)) ∧
      ∀ r, Rule π h χ p r →
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)] (c : ∀ k, ((Fin (n k) → S × Ed (d k)) × Ed (d k)) × Ξ k → Fin (n k) → ℝ),
        (∀ k, Measurable (c k)) → (∀ᶠ k in atTop, ∀ x, ∑ i, c k x i ^ 2 ≤ n k) → ∀ ε > 0, Tendsto (fun k => (((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))).prod (κ k))
          {q | ε < |(∑ i, c k ((q.1.1.2, q.1.2), q.2) i * (χ (q.1.1.2 i).1 ⟪(q.1.1.2 i).2, orient h (fitAxis h (d k) (n k) q.1.1.2 q.1.2) q.1.1.1⟫ -
            r (q.1.1.2 i).1 ⟪(q.1.1.2 i).2, fitAxis h (d k) (n k) q.1.1.2 q.1.2⟫)) / n k|}) atTop (𝓝 0)) ∧
    (p = 0 →
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)] (c : ∀ k, (Fin (n k) → S × Ed (d k)) × Ξ k → Fin (n k) → ℝ),
        (∀ k, Measurable (c k)) → (∀ᶠ k in atTop, ∀ x, ∑ i, c k x i ^ 2 ≤ n k) → ∀ ε > 0, Tendsto (fun k => ((smp π h (d k) (n k)).prod (κ k))
          {q | ε < |(∑ i, c k (q.1.2, q.2) i * (χ (q.1.2 i).1 ⟪(q.1.2 i).2, q.1.1⟫ - kz h χ (q.1.2 i).1)) / n k|}) atTop (𝓝 0)) := by
  classical
  have := M.prob
  have ch := M.chan
  have hl : 0 < u ^ 2 := by positivity
  have hU : Uni (Psi π h) (u ^ 2) p := ⟨hp, fun q hq hne => by unfold Jp; simpa using hmax q hq hne⟩
  have R := Rg.seq hn hd
  have d1 : ∀ᶠ k in atTop, 1 ≤ d k := (R.eventually ((Rg.dim hl).eventually_ge_atTop 1)).mono fun k hk => by exact_mod_cast hk
  have pS (k : ℕ) := smp_prob ch (d k) (n k)
  refine ⟨fun hp0 => ⟨fun ε hε => ?_, fun r Rr Ξ _ κ _ c mc hc => tend_prob fun ε hε => ?_⟩, fun hp0 Ξ _ κ _ c mc hc => tend_prob fun ε hε => ?_⟩
  · refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
    have t : min δ 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have t0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' t
    obtain ⟨η, η0, h1, h2⟩ : ∃ η > 0, η ≤ ε ∧ 2 * η ≤ (min δ 1).toReal := ⟨min ε ((min δ 1).toReal / 2), by positivity, min_le_left _ _, by linarith [min_le_right ε ((min δ 1).toReal / 2)]⟩
    filter_upwards [R.eventually (emp_row M hl hU hp0 η0), R.eventually (theorem1_pos ch hl hU hp0 η0), d1] with k a ⟨_, b, _⟩ hd1
    have : Nonempty (Fin (d k)) := ⟨⟨0, hd1⟩⟩
    have b := fit_tail (δ := ENNReal.ofReal η) ch (le_trans (measure_mono (by intro q hq hh; exact hq hh.1)) b)
    have a : (((smp π h (d k) (n k)).map Prod.snd).prod (stdGaussian (Ed (d k)))) {q | ¬ Wclose (emp fun i => ((q.1 i).1, ⟪(q.1 i).2, axis ch (d k) (n k) q.1 q.2⟫)) (mzl π h p) η} ≤ ENNReal.ofReal η := by
      rw [smp_dl ch]; simp only [axis_eq]; exact a
    refine (measure_mono (t := {q | ¬ Wclose (emp fun i => ((q.1 i).1, ⟪(q.1 i).2, axis ch (d k) (n k) q.1 q.2⟫)) (mzl π h p) η} ∪ {q | ¬ ‖axis ch (d k) (n k) q.1 q.2‖ = 1}) fun q hq => ?_).trans ?_
    · by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      obtain ⟨⟨Δ, x1, x2⟩, x3⟩ := hcon
      refine hq ⟨Δ, ?_, x2.trans (ENNReal.ofReal_le_ofReal h1)⟩
      rw [fit_axis M x3]; exact x1
    · refine (measure_union_le _ _).trans ((add_le_add a b).trans ?_)
      rw [← ENNReal.ofReal_add η0.le η0.le]
      refine (ENNReal.ofReal_le_ofReal (by linarith)).trans ((ENNReal.ofReal_toReal t).le.trans (min_le_left _ _))
  · obtain ⟨K', bk⟩ := Rr.bd
    obtain ⟨Q, Q0, q1, q2⟩ : ∃ Q > 0, K ≤ Q ∧ K' ≤ Q := ⟨max 1 (max K K'), by positivity, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    have δ0 : 0 < ε / 2 := by positivity
    have L := row_lim M mχ (fun m x => (bχ m x).trans q1) Q0 Rr.meas (fun m y => (bk m y).trans q2) (rule_key M mχ bχ hp0 hp.2 Rr) hl hU hp0 δ0
    filter_upwards [R.eventually L, R.eventually (theorem1_pos ch hl hU hp0 δ0), d1, hc] with k a ⟨_, b, _⟩ hd1 hk
    have : Nonempty (Fin (d k)) := ⟨⟨0, hd1⟩⟩
    obtain ⟨_, e⟩ := smp_jd (d := d k) (n := n k) ch
    have m1 : Measurable fun q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ed (d k) => (q.1.1, (q.1.2, q.2)) := by fun_prop
    have f := Measure.map_prod_map ((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))) (κ k) (g := id) m1 measurable_id
    rw [e, Measure.map_id] at f
    have a := a (Ξ k) (κ k) (c k) (mc k) hk
    rw [f] at a
    have a := (Measure.le_map_apply (m1.prodMap measurable_id).aemeasurable _).trans a
    have b' : (((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))).prod (κ k)) {q | ¬ ‖axis ch (d k) (n k) q.1.1.2 q.1.2‖ = 1} ≤ ENNReal.ofReal (ε / 2) := by
      refine (Measure.le_map_apply measurable_fst.aemeasurable {q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ed (d k) | ¬ ‖axis ch (d k) (n k) q.1.2 q.2‖ = 1}).trans ?_
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      refine le_trans (measure_mono ?_) b
      intro q hq hh; exact hq hh.1
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add a b').trans ?_))
    · intro q hq
      by_cases x : ‖axis ch (d k) (n k) q.1.1.2 q.1.2‖ = 1
      · left
        change ε / 2 < |prs ch χ r (c k ((q.1.1.2, q.1.2), q.2)) q.1.1.1 (q.1.1.2, q.1.2)|
        rw [Set.mem_ofPred_eq, fit_axis M x, axis_eq, ← orient_eq M] at hq
        exact lt_trans (by linarith) hq
      · exact Or.inr x
    · rw [← ENNReal.ofReal_add δ0.le δ0.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · subst hp0
    have L := row_zero M mχ (fun m x => (bχ m x).trans (le_max_left K 1)) (by positivity) hl hU hε
    filter_upwards [R.eventually L, d1, hc] with k a hd1 hk
    have : Nonempty (Fin (d k)) := ⟨⟨0, hd1⟩⟩
    obtain ⟨_, e⟩ := smp_jd (d := d k) (n := n k) ch
    have m1 : Measurable fun q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ed (d k) => (q.1.1, (q.1.2, q.2)) := by fun_prop
    have f := Measure.map_prod_map ((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))) (κ k) (g := id) m1 measurable_id
    rw [e, Measure.map_id] at f
    have mc' : Measurable fun x : Dt S (Ed (d k)) (n k) × Ξ k => c k (x.1.1, x.2) := (mc k).comp (by fun_prop)
    have a := a (Ξ k) (κ k) (fun x => c k (x.1.1, x.2)) mc' fun x => hk _
    rw [f] at a
    have a := (Measure.le_map_apply (m1.prodMap measurable_id).aemeasurable _).trans a
    have f2 : ((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))).map Prod.fst = smp π h (d k) (n k) := by rw [Measure.map_fst_prod]; simp
    have c2 := Measure.map_prod_map ((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))) (κ k) (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [f2, Measure.map_id] at c2
    have mS : MeasurableSet {q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ξ k | ε < |(∑ i, c k (q.1.2, q.2) i * (χ (q.1.2 i).1 ⟪(q.1.2 i).2, q.1.1⟫ - kz h χ (q.1.2 i).1)) / n k|} := by
      refine measurableSet_lt measurable_const (measurable_abs.comp (Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _))
      have m3 : Measurable fun q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ξ k => c k (q.1.2, q.2) i := (measurable_pi_apply i).comp ((mc k).comp (by fun_prop))
      have m4 : Measurable fun q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ξ k => (q.1.2 i).1 := by fun_prop
      have m5 : Measurable fun q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ξ k => ⟪(q.1.2 i).2, q.1.1⟫ := by fun_prop
      exact m3.mul ((mχ.comp (m4.prodMk m5)).sub ((measurable_of_finite (kz h χ)).comp m4))
    rw [c2, Measure.map_apply (measurable_fst.prodMap measurable_id) mS]
    exact a
end Full

#print axioms Full.kz_cond
#print axioms Full.proposition9
