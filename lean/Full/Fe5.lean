import Full.Fe4
/-! **Operator norm and slack of the sample.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (Slack)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n : ℕ} {r p κ κ' c t δ : ℝ}

theorem mlw_ig (C : Cls f) (F : ℝ → ℝ) : Integrable F (mlw f) ↔ Integrable (fun x => f x * F x) g1 := by
  have mf := C.dns.meas
  rw [mlw, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (C.nn _), smul_eq_mul]

/-- The one-dimensional law has a second moment. -/
theorem mlw_two (C : Cls f) : Integrable (fun x => x ^ 2) (mlw f) := (mlw_ig C _).mpr (C.dns.two.congr (Eventually.of_forall fun _ => mul_comm _ _))

theorem sgw_op {v : Ed d} (hv : ‖v‖ = 1) (a : Fin n → ℝ) (z : Fin n → Ed d) : ‖rm (sgw v a z)‖ ^ 2 ≤ 2 * ∑ i, a i ^ 2 + 2 * ‖rm z‖ ^ 2 := by
  have h : ‖rm (sgw v a z)‖ ≤ ‖cvc a‖ + ‖rm z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [rm_sgw]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (((rm z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (pef_le hv w) (norm_nonneg _)))
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := norm_inner_le_norm (𝕜 := ℝ) v w
    rwa [hv, one_mul] at this
  have e : ∑ i, a i ^ 2 = ‖cvc a‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖cvc a‖ - ‖rm z‖)]

/-- **Tail of the operator norm of the signed rows**, uniformly in the direction. -/
theorem row_tl (C : Cls f) (hr : 0 < r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ × ℕ in Rg r, ∀ v : Ed k.1, ‖v‖ = 1 → ∀ τ > 0, (Measure.pi fun _ : Fin k.2 => rlw f v) {x | τ * k.2 < ‖rm x‖ ^ 2} ≤ ENNReal.ofReal (B / τ) := by
  have := C.mlw_prob
  obtain ⟨B, B0, hB⟩ := be_op hr
  set m := ∫ x, x ^ 2 ∂(mlw f)
  have m0 : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2 * m + 2 * B, by positivity, ?_⟩
  filter_upwards [Rg.up hr, Rg.pos (l := r)] with k h2 k0 v hv τ hτ
  have := rlw_prob C.dns hv
  have n1 : 1 ≤ k.2 := by exact_mod_cast k0
  have M1 : MeasurePreserving (fun (q : Fin k.2 → ℝ × Ed k.1) i => (q i).1 • v + ((q i).2 - ⟪(q i).2, v⟫ • v)) (Measure.pi fun _ => (mlw f).prod (stdGaussian (Ed k.1))) (Measure.pi fun _ => rlw f v) :=
    measurePreserving_pi _ _ fun _ => sgw_one C.dns hv
  have M2 : MeasurePreserving (fun (q : Fin k.2 → ℝ × Ed k.1) i => (q i).2) (Measure.pi fun _ => (mlw f).prod (stdGaussian (Ed k.1))) (Measure.pi fun _ => stdGaussian (Ed k.1)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_snd
  have i1 : Mb ((mlw f).prod (stdGaussian (Ed k.1))) (fun q => q.1 ^ 2) m := Mb.fst (F := fun x : ℝ => x ^ 2) ⟨mlw_two C, le_rfl⟩
  have i2 := (i1.pi_sum k.2).cmul (a := 2) (by norm_num)
  have i3 := ((hB k.1 k.2 n1 h2).map M2.measurable M2.map_eq).cmul (a := 2) (by norm_num)
  have i4 := (i2.add i3).mk (fun q => by positivity) (show 0 < τ * k.2 by positivity)
  have mA : MeasurableSet {x : Fin k.2 → Ed k.1 | τ * k.2 < ‖rm x‖ ^ 2} := measurableSet_lt measurable_const (rm_meas.pow_const 2)
  rw [← M1.measure_preimage mA.nullMeasurableSet]
  refine (measure_mono fun q hq => ?_).trans (i4.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · have hq : τ * k.2 < ‖rm (sgw v (fun i => (q i).1) fun i => (q i).2)‖ ^ 2 := hq
    exact hq.trans_le (sgw_op hv _ _)
  · field_simp

/-- The same tail for the uniform direction. -/
theorem smp_tl (C : Cls f) (hr : 0 < r) (hδ : 0 < δ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k : ℕ × ℕ in Rg r, smp dU (U1 f) k.1 k.2 {z | ¬ ‖rm (rws z.2)‖ ≤ B * √(k.2:ℝ)} ≤ ENNReal.ofReal δ := by
  obtain ⟨B, B0, hB⟩ := row_tl C hr
  set τ := (B + 1) / δ + 1 with hτ
  have τ1 : 1 ≤ τ := by rw [hτ]; linarith [show 0 ≤ (B + 1) / δ by positivity]
  refine ⟨√τ, Real.one_le_sqrt.mpr τ1, ?_⟩
  filter_upwards [hB, Rg.pos (l := r), (Rg.dim hr).eventually_ge_atTop 1] with k h1 k0 d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have := hρ.prob
  have T := smp_jl C.dns C.marg.chan (d := k.1) k.2
  have mA : MeasurableSet {q : Ed k.1 × (Fin k.2 → Ed k.1) | τ * k.2 < ‖rm q.2‖ ^ 2} := measurableSet_lt measurable_const ((rm_meas.comp measurable_snd).pow_const 2)
  have sub : {z : Ed k.1 × (Fin k.2 → Unit × Ed k.1) | ¬ ‖rm (rws z.2)‖ ≤ √τ * √(k.2:ℝ)} ⊆ (fun q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) => (q.1, rws q.2)) ⁻¹' {q | τ * k.2 < ‖rm q.2‖ ^ 2} := fun z hz => by
    have hz := pow_lt_pow_left₀ (not_le.mp hz) (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt k0.le] at hz
  refine (measure_mono sub).trans ?_
  rw [T.measure_preimage mA.nullMeasurableSet, ← lintegral_indicator_one mA, jm_lint C.dns k.2 (measurable_one.indicator mA)]
  refine (lintegral_mono_ae (hρ.nm.mono fun v hv => ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
  have mv : MeasurableSet {x : Fin k.2 → Ed k.1 | τ * k.2 < ‖rm x‖ ^ 2} := measurableSet_lt measurable_const (rm_meas.pow_const 2)
  have e : ∫⁻ x, {q : Ed k.1 × (Fin k.2 → Ed k.1) | τ * k.2 < ‖rm q.2‖ ^ 2}.indicator 1 (v, x) ∂(Measure.pi fun _ : Fin k.2 => rlw f v) = (Measure.pi fun _ : Fin k.2 => rlw f v) {x | τ * k.2 < ‖rm x‖ ^ 2} := by
    rw [← lintegral_indicator_one mv]; rfl
  rw [e]
  refine (h1 v hv τ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by linarith), hτ]
  have : δ * ((B + 1) / δ + 1) = B + 1 + δ := by field_simp
  rw [this]; linarith

theorem slk_open (κ t a : ℝ) : MeasurableSet {q : (Fin n → Ed d) × Ed d | ∃ y ∈ Sv n, slk q.1 q.2 κ t y < a} := by
  have : {q : (Fin n → Ed d) × Ed d | ∃ y ∈ Sv n, slk q.1 q.2 κ t y < a} = ⋃ y ∈ Sv n, {q | slk q.1 q.2 κ t y < a} := by ext q; simp
  rw [this]
  refine (isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_lt (f := fun q : (Fin n → Ed d) × Ed d => slk q.1 q.2 κ t y) (g := fun _ => a) ?_ continuous_const).measurableSet
  unfold slk pef; fun_prop

section
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} [Fintype S] [MeasurableSingletonClass S]

/-- **Slack of the sample**: every nonnegative unit vector has slack of order `√n` with the fitted direction as the axis. -/
theorem Mx.slk_all (H : Mx π h r p) (hν : Sc (zfl π h p)) (hD : Dk (zfl π h p) κ' t < ENNReal.ofReal r) (hb : κ' * √(1 + t ^ 2) * (∫ q, q.2 ∂(zfl π h p)) < t * ∫ q, q.2 * q.1 ∂(zfl π h p)) :
    ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ¬ (‖fitDir h k.1 k.2 x‖ = 1 ∧ ∀ y ∈ Sv k.2, η * √(k.2:ℝ) ≤ slk (rws x) (fitDir h k.1 k.2 x) κ' t y)} := by
  obtain ⟨η, η0, E⟩ := hν.slack H.r0 hD hb
  refine ⟨η / 2, by positivity, ?_⟩
  have key : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ‖fitDir h k.1 k.2 x‖ = 1 ∧ ∃ y ∈ Sv k.2, slk (rws x) (fitDir h k.1 k.2 x) κ' t y < η / 2 * √(k.2:ℝ)} := by
    refine H.tr_sm ?_ fun δ hδ => ?_
    · filter_upwards [H.nontriv] with k _
      exact (measurableSet_eq_fun H.fd_meas.norm measurable_const).inter (H.pair_meas (slk_open κ' t _))
    · obtain ⟨C, C0, hC⟩ := op_tight hν H.r0 (half_pos hδ)
      set a := η / (2 * ((1 + |t|) + (2 + |t|) * C)) with ha
      have a0 : 0 < a := by positivity
      refine ⟨a ^ 2, by positivity, fun k => {q | ∃ y ∈ Sv k.2, slk (rfm q) q.1 κ' t y ≤ η * √(k.2:ℝ)} ∪ {q | ∃ y : EuclideanSpace ℝ (Fin k.2), y ∈ Sv k.2 ∧ C * √(k.2:ℝ) < ‖∑ i, y i • rfm q i‖}, ?_, ?_⟩
      · filter_upwards [E.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))), hC] with k h1 h2
        refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      · filter_upwards [Rg.pos] with k k0 x q hq x1 x2
        rintro ⟨w1, y, hy, w2⟩
        by_contra hcon
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
        obtain ⟨b1, b2⟩ := hcon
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
        linarith
  refine (key.union H.fd_one).mono (Eventually.of_forall fun k x hx => ?_)
  by_cases h1 : ‖fitDir h k.1 k.2 x‖ = 1
  · refine Or.inl ⟨h1, ?_⟩
    by_contra! hc
    exact hx ⟨h1, hc⟩
  · exact Or.inr h1
end

/-- Sets with arbitrarily small exceptions. -/
theorem Sm.tight {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ∀ k, Set (Ω k)}
    (h : ∀ δ > 0, ∃ D : ∀ k, Set (Ω k), (∀ᶠ k in F, μ k (D k) ≤ ENNReal.ofReal δ) ∧ Sm F μ fun k => A k \ D k) : Sm F μ A := by
  refine Sm.of_le fun δ hδ => ?_
  obtain ⟨D, h1, h2⟩ := h (δ / 2) (half_pos hδ)
  filter_upwards [h1, h2.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))] with k a b
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le (D k) (A k \ D k)).trans ((add_le_add a b).trans ?_))
  · by_cases hD : x ∈ D k
    · exact Or.inl hD
    · exact Or.inr ⟨hx, hD⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
end Full
