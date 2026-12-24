import Full.Thm1
/-! **Theorem 1 of the paper.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ}

instance (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : IsProbabilityMeasure (sphU E) :=
  Measure.isProbabilityMeasure_map (by fun_prop : Measurable fun x : E => ‖x‖⁻¹ • x).aemeasurable

theorem smp_prob (ch : Chan π h) (d n : ℕ) : IsProbabilityMeasure (smp π h d n) := by
  have := mark_prob ch
  exact Measure.isProbabilityMeasure_map smf_meas.aemeasurable

theorem Rg.seq {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 l)) : Tendsto (fun k => (d k, n k)) atTop (Rg l) :=
  tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop.comp hn).prodMk hd)

theorem axis_meas [Nontrivial (Ed d)] (ch : Chan π h) : Measurable fun q : (Fin n → S × Ed d) × Ed d => axis ch d n q.1 q.2 := by
  simp only [axis_eq]; exact ax_meas ch

/-- The rare event on which the axis of the proofs is not a unit vector. -/
theorem fit_tail [Nontrivial (Ed d)] (ch : Chan π h) {δ : ℝ≥0∞} (H : ((smp π h d n).prod (stdGaussian (Ed d))) {q | ¬ ‖axis ch d n q.1.2 q.2‖ = 1} ≤ δ) :
    (((smp π h d n).map Prod.snd).prod (stdGaussian (Ed d))) {q | ¬ ‖axis ch d n q.1 q.2‖ = 1} ≤ δ := by
  have := smp_prob ch d n
  have a := Measure.map_prod_map (smp π h d n) (stdGaussian (Ed d)) (f := Prod.snd) (g := id) measurable_snd measurable_id
  rw [Measure.map_id] at a
  have mS : MeasurableSet {q : (Fin n → S × Ed d) × Ed d | ¬ ‖axis ch d n q.1 q.2‖ = 1} := (measurableSet_eq_fun (axis_meas ch).norm measurable_const).compl
  rw [a, Measure.map_apply (measurable_snd.prodMap measurable_id) mS]
  exact H

theorem ref_eq (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : refLaw π h p d n = (sphU (Ed d)).prod ((Measure.pi fun _ : Fin n => nv π h p).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d))) := by
  rw [refLaw, trip_eq ch h0 h1]

/-- **`post` is the conditional law of the direction given the data**: a probability measure on the unit sphere with `E[F(v, D)] = E[∫ F(v', D) dpost(v')]` for every measurable
`F ≥ 0`, for the joint law `smp` of the direction `v` and the data `D = (M_i, X_i)`. -/
theorem post_cond [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) (hd : 0 < d) : (∀ x, IsProbabilityMeasure (post h d n x) ∧ ∀ᵐ v ∂(post h d n x), ‖v‖ = 1) ∧
    ∀ F : Ed d × (Fin n → S × Ed d) → ℝ≥0∞, Measurable F → ∫⁻ q, F q ∂(smp π h d n) = ∫⁻ q, ∫⁻ v, F (v, q.2) ∂(post h d n q.2) ∂(smp π h d n) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨a, b⟩ := pst_cond (d := d) (n := n) M.chan
  simp only [post_eq] at a b
  exact ⟨fun x => ⟨(a x).prob, (a x).nm⟩, b⟩

/-- **Theorem 1 (Gaussian replacement and prediction).** Let `n → ∞` and `d / n → u² > 0`, and let `p` be the unique maximizer of `Ψ(q) + (u²/2)(q + log(1 - q))` over `0 ≤ q < 1`.

For `p > 0` there are couplings of the data `(M_i, X_i)`, with the Gaussian vector used for the axis, and of the reference variables `(e₀, (M_i⁰, z_i, f_i), W)` for which
`‖X - X₀‖_F / √n + ‖e - e₀‖ + #{i | M_i ≠ M_i⁰} / n → 0` in probability, where `X₀ = z e₀ᵀ + P_f^⊥ W P_{e₀}^⊥`. Moreover `‖A - p e eᵀ‖_F → 0` in probability for the posterior second moment `A`,
and `⟪w, v⟫ - √p ⟪w, e⟫ → 0` in probability for all unit vectors `w` computed from the data, the axis and independent randomness.

For `p = 0` the same holds with `X₀ = W` and without the axis: `‖A‖_F → 0` and `⟪w, v⟫ → 0`. -/
theorem theorem1 [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) {u : ℝ} (hu : 0 < u) (hp : p ∈ Ico (0:ℝ) 1)
    (hmax : ∀ q ∈ Ico (0:ℝ) 1, q ≠ p → Psi π h q + u ^ 2 / 2 * (q + Real.log (1 - q)) < Psi π h p + u ^ 2 / 2 * (p + Real.log (1 - p)))
    {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) :
    (0 < p →
      (∃ Γ : ∀ k, Measure (((Fin (n k) → S × Ed (d k)) × Ed (d k)) × (Ed (d k) × (Fin (n k) → S × ℝ × ℝ) × (Fin (n k) → Ed (d k)))),
        (∀ k, Coupling (((smp π h (d k) (n k)).map Prod.snd).prod (stdGaussian (Ed (d k)))) (refLaw π h p (d k) (n k)) (Γ k)) ∧
        ∀ ε > 0, Tendsto (fun k => Γ k {q | ε < gap q.1.1 (fitAxis h (d k) (n k) q.1.1 q.1.2) q.2}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun k => ((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))) {q | ε < √(∑ i, ∑ j, ((∫ v, v i * v j ∂(post h (d k) (n k) q.1.2)) -
        p * (fitAxis h (d k) (n k) q.1.2 q.2 i * fitAxis h (d k) (n k) q.1.2 q.2 j)) ^ 2)}) atTop (𝓝 0)) ∧
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)] (w : ∀ k, ((Fin (n k) → S × Ed (d k)) × Ed (d k)) × Ξ k → Ed (d k)),
        (∀ k, Measurable (w k)) → (∀ᶠ k in atTop, ∀ x, ‖w k x‖ = 1) → ∀ ε > 0, Tendsto (fun k => (((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))).prod (κ k))
          {q | ε < |⟪w k ((q.1.1.2, q.1.2), q.2), orient h (fitAxis h (d k) (n k) q.1.1.2 q.1.2) q.1.1.1⟫ - √p * ⟪w k ((q.1.1.2, q.1.2), q.2), fitAxis h (d k) (n k) q.1.1.2 q.1.2⟫|}) atTop (𝓝 0)) ∧
    (p = 0 →
      (∃ Γ : ∀ k, Measure ((Fin (n k) → S × Ed (d k)) × (Fin (n k) → S × Ed (d k))),
        (∀ k, Coupling ((smp π h (d k) (n k)).map Prod.snd) (Measure.pi fun _ : Fin (n k) => π.prod (stdGaussian (Ed (d k)))) (Γ k)) ∧
        ∀ ε > 0, Tendsto (fun k => Γ k {q | ε < gap0 q.1 q.2}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun k => (smp π h (d k) (n k)) {q | ε < √(∑ i, ∑ j, (∫ v, v i * v j ∂(post h (d k) (n k) q.2)) ^ 2)}) atTop (𝓝 0)) ∧
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)] (w : ∀ k, (Fin (n k) → S × Ed (d k)) × Ξ k → Ed (d k)),
        (∀ k, Measurable (w k)) → (∀ᶠ k in atTop, ∀ x, ‖w k x‖ = 1) → ∀ ε > 0, Tendsto (fun k => ((smp π h (d k) (n k)).prod (κ k)) {q | ε < |⟪w k (q.1.2, q.2), q.1.1⟫|}) atTop (𝓝 0)) := by
  classical
  have := M.prob
  have ch := M.chan
  have hl : 0 < u ^ 2 := by positivity
  have hU : Uni (Psi π h) (u ^ 2) p := ⟨hp, fun q hq hne => by unfold Jp; simpa using hmax q hq hne⟩
  have R := Rg.seq hn hd
  have d1 : ∀ᶠ k in atTop, 1 ≤ d k := (R.eventually ((Rg.dim hl).eventually_ge_atTop 1)).mono fun k hk => by exact_mod_cast hk
  have n1 : ∀ᶠ k in atTop, 0 < n k := hn.eventually_gt_atTop 0
  have small (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, 2 * δ ≤ ε ∧ 2 * √δ + δ ≤ ε ∧ √δ ≤ ε := by
    refine ⟨min (ε / 2) ((ε / 4) ^ 2), by positivity, by linarith [min_le_left (ε / 2) ((ε / 4) ^ 2)], ?_, ?_⟩
    · have := Real.sqrt_le_sqrt (min_le_right (ε / 2) ((ε / 4) ^ 2))
      rw [Real.sqrt_sq (by positivity)] at this
      linarith [min_le_left (ε / 2) ((ε / 4) ^ 2)]
    · have := Real.sqrt_le_sqrt (min_le_right (ε / 2) ((ε / 4) ^ 2))
      rw [Real.sqrt_sq (by positivity)] at this
      linarith
  have pS (k : ℕ) := smp_prob ch (d k) (n k)
  have pD (k : ℕ) : IsProbabilityMeasure ((smp π h (d k) (n k)).map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  refine ⟨fun hp0 => ?_, fun hp0 => ?_⟩
  · have T (ε : ℝ) (hε : 0 < ε) := R.eventually (theorem1_pos ch hl hU hp0 hε)
    have pR (k : ℕ) : IsProbabilityMeasure (refLaw π h p (d k) (n k)) := by
      have := nv_prob ch hp.1 hp.2.le
      rw [ref_eq ch hp.1 hp.2.le]; infer_instance
    refine ⟨one_cpl fun ε hε => ?_, tend_prob fun ε hε => ?_, fun Ξ _ κ _ w mw hw => tend_prob fun ε hε => ?_⟩
    · obtain ⟨δ, δ0, δ1, δ2, -⟩ := small ε hε
      filter_upwards [T δ δ0, d1, n1] with k ⟨⟨Γ, a1, a2, a3, a4⟩, b, _⟩ hd1 hn1
      have : Nonempty (Fin (d k)) := ⟨⟨0, hd1⟩⟩
      refine ⟨Γ, ⟨a1, a2, a3.trans (ref_eq ch hp.1 hp.2.le).symm⟩, ?_⟩
      have c1 : Γ {q | ¬ ‖axis ch (d k) (n k) q.1.1 q.1.2‖ = 1} ≤ ENNReal.ofReal δ := by
        refine (Measure.le_map_apply measurable_fst.aemeasurable {q : (Fin (n k) → S × Ed (d k)) × Ed (d k) | ¬ ‖axis ch (d k) (n k) q.1 q.2‖ = 1}).trans ?_
        rw [a2]
        refine fit_tail ch (le_trans (measure_mono ?_) b)
        intro q hq hh; exact hq hh.1
      have c2 : Γ {q | ¬ ‖q.2.1‖ = 1} = 0 := by
        have mS : MeasurableSet {x : Ed (d k) | ¬ ‖x‖ = 1} := (measurableSet_eq_fun measurable_norm measurable_const).compl
        have e : Γ.map (fun q => q.2.1) = sphU (Ed (d k)) := by
          have := nv_prob ch hp.1 hp.2.le
          have := congrArg (Measure.map Prod.fst) a3
          rw [Measure.map_map measurable_fst measurable_snd, Measure.map_fst_prod] at this
          rw [measure_univ, one_smul] at this
          exact this
        have := Measure.map_apply (μ := Γ) (by fun_prop : Measurable fun q : ((Fin (n k) → S × Ed (d k)) × Ed (d k)) × (Ed (d k) × (Fin (n k) → S × ℝ × ℝ) × (Fin (n k) → Ed (d k))) => q.2.1) mS
        rw [e] at this
        exact this.symm.trans (ae_iff.mp sphU_sph.nm)
      have sub : {q : ((Fin (n k) → S × Ed (d k)) × Ed (d k)) × (Ed (d k) × (Fin (n k) → S × ℝ × ℝ) × (Fin (n k) → Ed (d k))) | ε < gap q.1.1 (fitAxis h (d k) (n k) q.1.1 q.1.2) q.2} ⊆
          ({q | ¬ Ng δ q.1.1 (axis ch (d k) (n k) q.1.1 q.1.2) q.2} ∪ {q | ¬ ‖axis ch (d k) (n k) q.1.1 q.1.2‖ = 1}) ∪ {q | ¬ ‖q.2.1‖ = 1} := by
        intro q hq
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
        obtain ⟨⟨x1, x2⟩, x3⟩ := hc
        have y := rgap_le hn1 x3 x1
        rw [← fit_axis M x2] at y
        exact not_lt.mpr (y.trans δ2) hq
      refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
      rw [c2, add_zero]
      refine (measure_union_le _ _).trans ((add_le_add a4 c1).trans ?_)
      rw [← ENNReal.ofReal_add δ0.le δ0.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · obtain ⟨δ, δ0, δ1, -, δ3⟩ := small ε hε
      filter_upwards [T δ δ0] with k ⟨_, b, _⟩
      refine le_trans (measure_mono ?_) (b.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      intro q hq hh
      rw [post_eq, ← fit_axis M hh.1] at hh
      exact not_lt.mpr ((Real.sqrt_le_sqrt hh.2).trans δ3) hq
    · obtain ⟨δ, δ0, δ1, -, -⟩ := small ε hε
      filter_upwards [T δ δ0, hw] with k ⟨_, b, c⟩ hk
      have c := c (Ξ k) (κ k) (w k) (mw k) hk
      have b' : (((smp π h (d k) (n k)).prod (stdGaussian (Ed (d k)))).prod (κ k)) {q | ¬ ‖axis ch (d k) (n k) q.1.1.2 q.1.2‖ = 1} ≤ ENNReal.ofReal δ := by
        refine (Measure.le_map_apply measurable_fst.aemeasurable {q : (Ed (d k) × (Fin (n k) → S × Ed (d k))) × Ed (d k) | ¬ ‖axis ch (d k) (n k) q.1.2 q.2‖ = 1}).trans ?_
        rw [Measure.map_fst_prod, measure_univ, one_smul]
        refine le_trans (measure_mono ?_) b
        intro q hq hh; exact hq hh.1
      refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add c b').trans ?_))
      · intro q hq
        by_cases x : ‖axis ch (d k) (n k) q.1.1.2 q.1.2‖ = 1
        · left
          change δ < _
          rw [← fit_axis M x, orient_eq M]
          exact lt_of_le_of_lt (by linarith) hq
        · exact Or.inr x
      · rw [← ENNReal.ofReal_add δ0.le δ0.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · subst hp0
    have T (ε : ℝ) (hε : 0 < ε) := R.eventually (theorem1_zero ch M.one hl hU hε)
    refine ⟨one_cpl fun ε hε => ?_, tend_prob fun ε hε => ?_, fun Ξ _ κ _ w mw hw => tend_prob fun ε hε => ?_⟩
    · obtain ⟨δ, δ0, δ1, δ2, -⟩ := small ε hε
      filter_upwards [T δ δ0, n1] with k ⟨⟨Γ, a1, a2, a3, a4⟩, _, _⟩ hn1
      refine ⟨Γ, ⟨a1, a2, a3⟩, le_trans (measure_mono ?_) (a4.trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩
      intro q hq hh
      refine not_lt.mpr ?_ (show ε < gap0 q.1 q.2 from hq)
      have := frob_le hn1 hh.1
      have := card_le hn1 hh.2
      unfold gap0
      linarith [Real.sqrt_nonneg δ]
    · obtain ⟨δ, δ0, δ1, -, δ3⟩ := small ε hε
      filter_upwards [T δ δ0] with k ⟨_, b, _⟩
      refine le_trans (measure_mono ?_) (b.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      intro q hq
      by_contra hc
      have hc := not_lt.mp (show ¬ δ < _ from hc)
      rw [post_eq] at hc
      exact not_lt.mpr ((Real.sqrt_le_sqrt hc).trans δ3) hq
    · filter_upwards [T ε hε, hw] with k ⟨_, _, c⟩ hk
      exact c (Ξ k) (κ k) (w k) (mw k) hk
end Full

#print axioms Full.post_cond
#print axioms Full.theorem1
