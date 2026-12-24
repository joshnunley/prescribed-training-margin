import Full.Gen1
/-! **Reference matrices with close scalar laws are close.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {g h h1 h2 f1 f2 f3 : S → ℝ → ℝ} {p c C Λ l ε θ M2 M3 : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem c3_pieces {A : ℝ} (hA : 0 ≤ A) {x y : Fin n → S × ℝ × ℝ} (H : ∑ i, c3 (x i) (y i) ≤ ENNReal.ofReal A) :
    ∑ i, ((x i).2.1 - (y i).2.1) ^ 2 ≤ A ∧ ∑ i, ((x i).2.2 - (y i).2.2) ^ 2 ≤ A ∧ ∑ i, dc (x i).1 (y i).1 ≤ ENNReal.ofReal A := by
  have key (F : Fin n → ℝ) (h : ∀ i, ENNReal.ofReal (F i ^ 2) ≤ c3 (x i) (y i)) : ∑ i, F i ^ 2 ≤ A := by
    have := (Finset.sum_le_sum fun i _ => h i).trans H
    rwa [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ENNReal.ofReal_le_ofReal_iff hA] at this
  refine ⟨key _ fun i => ?_, key _ fun i => ?_, (Finset.sum_le_sum fun i _ => ?_).trans H⟩
  · exact le_add_self.trans le_self_add
  · exact le_add_self
  · exact le_self_add.trans le_self_add

/-- Deterministic distance of two references with the same axis and Gaussian matrix. -/
theorem X0_sub {a : E} (ha : ‖a‖ = 1) (w : Fin n → E) (x y : Fin n → S × ℝ × ℝ) {A B b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hn : 0 < n) (hB : 0 ≤ B)
    (H : ∑ i, c3 (x i) (y i) ≤ ENNReal.ofReal (A * n)) (H1 : ‖rm w‖ ^ 2 ≤ B * n) (H2 : b * n < ∑ i, (x i).2.2 ^ 2) (h : 100 * (A * (1 + 4 * B / b)) ≤ ε) (h' : A ≤ ε) :
    Rr ε ((a, x, w) : Rf S E n) (a, y, w) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨p1, p2, p3⟩ := c3_pieces (by positivity) H
  refine ⟨?_, rfl, ?_⟩
  · have m := Mt_sub ha ha (fun i => (x i).2.1) (fun i => (y i).2.1) (unv fun i => (x i).2.2) (unv fun i => (y i).2.2) (unv_le _) (unv_le _) w w le_rfl zero_le_one
    have u := unv_sub (fun i => (x i).2.2) (fun i => (y i).2.2) ((mul_pos hb n0).trans H2)
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_add, Finset.sum_const_zero] at m
    refine m.trans ?_
    have u1 : ∑ i, (unv (fun i => (x i).2.2) i - unv (fun i => (y i).2.2) i) ^ 2 ≤ 4 * A / b := by
      refine u.trans ?_
      rw [div_le_div_iff₀ ((mul_pos hb n0).trans H2) hb]
      have := mul_le_mul_of_nonneg_left H2.le (by positivity : 0 ≤ 4 * A)
      nlinarith
    have u2 := mul_le_mul H1 u1 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    have : B * n * (4 * A / b) = A * (4 * B / b) * n := by ring
    rw [this] at u2
    have := mul_le_mul_of_nonneg_right h n0.le
    nlinarith
  · obtain ⟨N, a1, a2⟩ := card_dc _ _ (by positivity) p3
    exact ⟨N, a1, a2.trans (by gcongr)⟩

theorem X0_meas (i : Fin n) : Measurable fun q : Rf S E n => X0 q i := by
  unfold X0 Mt Th rwz gv unv
  fun_prop

theorem marks_meas {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableEq X] {f g : Z → Fin n → X} (mf : Measurable f) (mg : Measurable g) (A : ℝ) :
    MeasurableSet {q | ∃ N : Finset (Fin n), (∀ i, i ∉ N → f q i = g q i) ∧ (N.card : ℝ) ≤ A} := by
  have e : {q | ∃ N : Finset (Fin n), (∀ i, i ∉ N → f q i = g q i) ∧ (N.card : ℝ) ≤ A} = ⋃ N : Finset (Fin n), (⋂ i, {q | i ∉ N → f q i = g q i}) ∩ {_q | (N.card : ℝ) ≤ A} := by
    ext q; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
  rw [e]
  refine MeasurableSet.iUnion fun N => (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.const _)
  by_cases hi : i ∈ N
  · simp only [hi, not_true_eq_false, false_imp_iff, ofPred_true, MeasurableSet.univ]
  · simp only [hi, not_false_eq_true, true_imp_iff]
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp mf) ((measurable_pi_apply i).comp mg)

theorem Rr_meas [MeasurableEq S] (ε : ℝ) : MeasurableSet {q : Rf S E n × Rf S E n | Rr ε q.1 q.2} := by
  have m1 : Measurable fun q : Rf S E n × Rf S E n => ∑ i, ‖X0 q.1 i - X0 q.2 i‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun i _ => (((X0_meas i).comp measurable_fst).sub ((X0_meas i).comp measurable_snd)).norm.pow_const 2
  have m3 := marks_meas (f := fun (q : Rf S E n × Rf S E n) i => (q.1.2.1 i).1) (g := fun q i => (q.2.2.1 i).1) (by fun_prop) (by fun_prop) (ε * n)
  have e : {q : Rf S E n × Rf S E n | Rr ε q.1 q.2} = ({q | ∑ i, ‖X0 q.1 i - X0 q.2 i‖ ^ 2 ≤ ε * n} ∩ {q | q.1.1 = q.2.1}) ∩ {q | ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.1.2.1 i).1 = (q.2.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n} := by
    ext q; exact ⟨fun H => ⟨⟨H.rows, H.axis⟩, H.marks⟩, fun H => ⟨H.1.1, H.1.2, H.2⟩⟩
  rw [e]
  exact ((measurableSet_le m1 measurable_const).inter (measurableSet_eq_fun (by fun_prop) (by fun_prop))).inter m3

theorem Ng_meas [MeasurableEq S] {Z : Type} [MeasurableSpace Z] (ε : ℝ) {D : Z → Fin n → S × E} {e : Z → E} {r : Z → Rf S E n} (mD : Measurable D) (me : Measurable e) (mr : Measurable r) :
    MeasurableSet {q | Ng ε (D q) (e q) (r q)} := by
  have m1 : Measurable fun q => ∑ i, ‖(D q i).2 - X0 (r q) i‖ ^ 2 :=
    Finset.measurable_fun_sum _ fun i _ => ((((measurable_pi_apply i).comp mD).snd).sub ((X0_meas i).comp mr)).norm.pow_const 2
  have m3 := marks_meas (f := fun q i => (D q i).1) (g := fun q i => ((r q).2.1 i).1) (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp mD).fst) (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp mr.snd.fst).fst) (ε * n)
  have e' : {q | Ng ε (D q) (e q) (r q)} = ({q | ∑ i, ‖(D q i).2 - X0 (r q) i‖ ^ 2 ≤ ε * n} ∩ {q | ‖e q - (r q).1‖ ^ 2 ≤ ε}) ∩ {q | ∃ N : Finset (Fin n), (∀ i, i ∉ N → (D q i).1 = ((r q).2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n} := by
    ext q; exact ⟨fun H => ⟨⟨H.rows, H.axis⟩, H.marks⟩, fun H => ⟨H.1.1, H.1.2, H.2⟩⟩
  rw [e']
  exact ((measurableSet_le m1 measurable_const).inter (measurableSet_le ((me.sub mr.fst).norm.pow_const 2) measurable_const)).inter m3
end

instance Rf_sb [StandardBorelSpace S] (d n : ℕ) : StandardBorelSpace (Rf S (Ed d) n) := by
  have a : StandardBorelSpace (Ed d) := inferInstance
  have b : StandardBorelSpace ((Fin n → S × ℝ × ℝ) × (Fin n → Ed d)) := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ a b

/-- **Coupling of two references.** -/
theorem ref_cpl [MeasurableEq S] {ν : Measure (S × ℝ × ℝ)} (hν : ¬ ∀ᵐ q ∂ν, q.2.2 = 0) (hl : 0 < l) (hε : 0 < ε) : ∃ δ > 0, ∀ ρ : Measure (S × ℝ × ℝ), Cl ν ρ δ → ∀ᶠ k in Rg l,
    ∃ Γ : Measure (Rf S (Ed k.1) k.2 × Rf S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = rl ν (Ed k.1) k.2 ∧ Γ.map Prod.snd = rl ρ (Ed k.1) k.2 ∧ Γ {q | ¬ Rr ε q.1 q.2} ≤ ENNReal.ofReal ε := by
  by_cases pν : IsProbabilityMeasure ν
  swap
  · refine ⟨1, one_pos, fun ρ h => ?_⟩
    obtain ⟨Γ, a, b, -⟩ := h
    exact absurd (b ▸ Measure.isProbabilityMeasure_map measurable_fst.aemeasurable) pν
  have mF : Measurable fun q : S × ℝ × ℝ => q.2.2 := by fun_prop
  obtain ⟨b, b0, hb⟩ := low_sum mF hν
  obtain ⟨B, B0, hB⟩ := be_op hl
  set η := ε / 3 with hη
  have η0 : 0 < η := by positivity
  set B' := (B + 1) / η with hB'
  have B0' : 0 < B' := by positivity
  set A := min ε (ε / (100 * (1 + 4 * B' / b))) with hA
  have A0 : 0 < A := by positivity
  have A1 : 100 * (A * (1 + 4 * B' / b)) ≤ ε := by
    have := mul_le_mul_of_nonneg_right (min_le_right ε (ε / (100 * (1 + 4 * B' / b)))) (by positivity : 0 ≤ 100 * (1 + 4 * B' / b))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  refine ⟨A * η, by positivity, fun ρ h => ?_⟩
  obtain ⟨Γ1, p1, m1, m2, hc⟩ := h
  have nat : Tendsto (fun k : ℕ × ℕ => k.2) (Rg l) atTop := tendsto_natCast_atTop_iff.mp Rg.rows
  filter_upwards [(Rg.dim hl).eventually_ge_atTop 1, nat.eventually_ge_atTop 1, Rg.up hl, nat.eventually (hb η η0)] with k d1 n1 up lo
  have n0 : (0:ℝ) < k.2 := by exact_mod_cast n1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hs := sphU_sph (E := Ed k.1)
  have := hs.prob
  have pr : IsProbabilityMeasure ρ := by rw [← m2]; exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set Θ := (sphU (Ed k.1)).prod ((Measure.pi fun _ : Fin k.2 => Γ1).prod (be (Ed k.1) k.2)) with hΘ
  have mpx : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) × (Fin k.2 → Ed k.1) => q.2.1) Θ (Measure.pi fun _ : Fin k.2 => Γ1) := measurePreserving_fst.comp measurePreserving_snd
  have mpw : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) × (Fin k.2 → Ed k.1) => q.2.2) Θ (be (Ed k.1) k.2) := measurePreserving_snd.comp measurePreserving_snd
  have mpa : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) × (Fin k.2 → Ed k.1) => q.1) Θ (sphU (Ed k.1)) := measurePreserving_fst
  have pm {f : (S × ℝ × ℝ) × (S × ℝ × ℝ) → S × ℝ × ℝ} (mf : Measurable f) {μ : Measure (S × ℝ × ℝ)} [IsProbabilityMeasure μ] (hf : Γ1.map f = μ) :
      MeasurePreserving (fun (x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) i => f (x i)) (Measure.pi fun _ : Fin k.2 => Γ1) (Measure.pi fun _ : Fin k.2 => μ) := by
    refine ⟨measurable_pi_lambda _ fun i => mf.comp (measurable_pi_apply i), ?_⟩
    have : IsProbabilityMeasure (Γ1.map f) := by rw [hf]; infer_instance
    rw [Measure.pi_map_pi fun _ => mf.aemeasurable, hf]
  have M1 := (MeasurePreserving.id (sphU (Ed k.1))).prod ((pm measurable_fst m1).prod (MeasurePreserving.id (be (Ed k.1) k.2)))
  have M2 := (MeasurePreserving.id (sphU (Ed k.1))).prod ((pm measurable_snd m2).prod (MeasurePreserving.id (be (Ed k.1) k.2)))
  have mJ := M1.measurable.prodMk M2.measurable
  refine ⟨Θ.map fun q => (Prod.map id (Prod.map (fun (x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) i => (x i).1) id) q, Prod.map id (Prod.map (fun (x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ)) i => (x i).2) id) q),
    Measure.isProbabilityMeasure_map mJ.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mJ]; exact M1.map_eq
  · rw [Measure.map_map measurable_snd mJ]; exact M2.map_eq
  -- the three events
  have E1 : Θ {q | ¬ ∑ i, c3 (q.2.1 i).1 (q.2.1 i).2 ≤ ENNReal.ofReal (A * k.2)} ≤ ENNReal.ofReal η := by
    have mc : Measurable fun x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ) => ∑ i, c3 (x i).1 (x i).2 := Finset.measurable_fun_sum _ fun i _ => c3_meas.comp (measurable_pi_apply i)
    have ms : MeasurableSet {x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ) | ¬ ∑ i, c3 (x i).1 (x i).2 ≤ ENNReal.ofReal (A * k.2)} := (measurableSet_le mc measurable_const).compl
    have := mpx.measure_preimage ms.nullMeasurableSet
    refine this.le.trans (mk_lint mc (by positivity) ?_)
    have mi (i : Fin k.2) : Measurable fun x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ) => c3 (x i).1 (x i).2 := c3_meas.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum _ fun i _ => mi i]
    have e (i : Fin k.2) : ∫⁻ x : Fin k.2 → (S × ℝ × ℝ) × (S × ℝ × ℝ), c3 (x i).1 (x i).2 ∂(Measure.pi fun _ : Fin k.2 => Γ1) = ∫⁻ q, c3 q.1 q.2 ∂Γ1 := (measurePreserving_eval (fun _ : Fin k.2 => Γ1) i).lintegral_comp c3_meas
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_right hc _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  have E2 : Θ {q | B' * k.2 < ‖rm q.2.2‖ ^ 2} ≤ ENNReal.ofReal η := by
    have m := (hB k.1 k.2 n1 up).map mpw.measurable mpw.map_eq
    refine (m.mk (fun _ => sq_nonneg _) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity), hB']
    have : η * ((B + 1) / η * k.2) = (B + 1) * k.2 := by field_simp
    rw [this]; nlinarith
  have E3 : Θ {q | ∑ i, (q.2.1 i).1.2.2 ^ 2 ≤ b * k.2} ≤ ENNReal.ofReal η := by
    have mf := (pm measurable_fst m1).comp mpx
    have ms : MeasurableSet {x : Fin k.2 → S × ℝ × ℝ | ∑ i, (x i).2.2 ^ 2 ≤ b * k.2} := measurableSet_le (by fun_prop) measurable_const
    exact (mf.measure_preimage ms.nullMeasurableSet).le.trans lo
  have E4 : Θ {q | ¬ ‖q.1‖ = 1} = 0 := by
    have ms : MeasurableSet {a : Ed k.1 | ¬ ‖a‖ = 1} := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    exact (mpa.measure_preimage ms.nullMeasurableSet).trans (ae_iff.mp hs.nm)
  have mE : MeasurableSet {q : Rf S (Ed k.1) k.2 × Rf S (Ed k.1) k.2 | ¬ Rr ε q.1 q.2} := (Rr_meas ε).compl
  rw [Measure.map_apply mJ mE]
  refine (measure_mono (t := {q | ¬ ∑ i, c3 (q.2.1 i).1 (q.2.1 i).2 ≤ ENNReal.ofReal (A * k.2)} ∪ {q | B' * k.2 < ‖rm q.2.2‖ ^ 2} ∪ {q | ∑ i, (q.2.1 i).1.2.2 ^ 2 ≤ b * k.2} ∪ {q | ¬ ‖q.1‖ = 1}) ?_).trans ?_
  · intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt, not_le] at hc
    obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := hc
    refine hq ?_
    exact X0_sub x4 q.2.2 (fun i => (q.2.1 i).1) (fun i => (q.2.1 i).2) A0.le b0 (by exact_mod_cast n1) B0'.le x1 x2 x3 A1 (min_le_left _ _)
  · refine (measure_union_le _ _).trans ?_
    rw [E4, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add E1 E2)) E3).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add η0.le η0.le, ← ENNReal.ofReal_add (by positivity) η0.le]; congr 1; rw [hη]; ring
end Full
