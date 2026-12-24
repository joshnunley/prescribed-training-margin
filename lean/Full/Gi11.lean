import Full.Gi10
/-! **Row prediction for the experiment**, `p > 0`: probability of the bad events. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ} {d n : ℕ}

theorem og_meas {Z : Type*} [MeasurableSpace Z] {e v : Z → Ed d} (me : Measurable e) (mv : Measurable v) : Measurable fun z => og π h (e z) (v z) := by
  by_cases hS : Sy π h
  · have : (fun z => og π h (e z) (v z)) = fun z => if ⟪e z, v z⟫ < 0 then -v z else v z := by funext z; simp only [og, hS, true_and]
    rw [this]
    exact Measurable.ite (measurableSet_lt (me.inner mv) measurable_const) mv.neg mv
  · simp only [og_asym hS]; exact mv

theorem sga_or (ch : Chan π h) (t : ℝ≥0) (b0 : Ed d) (x : Dt S (Ed d) n × Ed d) : sga ch d n t b0 x = 1 ∨ (sga ch d n t b0 x = -1 ∧ Sy π h) := by
  unfold sga; split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, h1⟩
  · exact Or.inl rfl

/-- Average residual of the rows. -/
def prs (ch : Chan π h) (χ k : S → ℝ → ℝ) (c : Fin n → ℝ) (v : Ed d) (ω : Dt S (Ed d) n) : ℝ :=
  (∑ i, c i * (χ (ω.1 i).1 ⟪(ω.1 i).2, og π h (ax ch d n ω) v⟫ - k (ω.1 i).1 ⟪(ω.1 i).2, ax ch d n ω⟫)) / n

theorem prs_meas [Nontrivial (Ed d)] (ch : Chan π h) (mχ : Measurable (Function.uncurry χ)) (mk : Measurable (Function.uncurry k)) {Ξ : Type} [MeasurableSpace Ξ] {c : Dt S (Ed d) n × Ξ → Fin n → ℝ} (mc : Measurable c) :
    Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => prs ch χ k (c (q.1.2, q.2)) q.1.1 q.1.2 := by
  unfold prs
  have w1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2, q.2) := by fun_prop
  have w2 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => q.1.2 := by fun_prop
  have w3 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => q.1.1 := by fun_prop
  have ma : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => ax ch d n q.1.2 := (ax_meas ch).comp w2
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  have a1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => c (q.1.2, q.2) i := (measurable_pi_apply i).comp (mc.comp w1)
  have m1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2.1 i).1 := by fun_prop
  have m2 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2.1 i).2 := by fun_prop
  have a2 := Measurable.comp (g := Function.uncurry χ) (f := fun q : (Ed d × Dt S (Ed d) n) × Ξ => ((q.1.2.1 i).1, ⟪(q.1.2.1 i).2, og π h (ax ch d n q.1.2) q.1.1⟫)) mχ (m1.prodMk (m2.inner (og_meas ma w3)))
  have a3 := Measurable.comp (g := Function.uncurry k) (f := fun q : (Ed d × Dt S (Ed d) n) × Ξ => ((q.1.2.1 i).1, ⟪(q.1.2.1 i).2, ax ch d n q.1.2⟫)) mk (m1.prodMk (m2.inner ma))
  exact a1.mul (a2.sub a3)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Removal of the side observation, with further randomness. -/
theorem rp_mp (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {Ξ : Type} [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] :
    MeasurePreserving (fun x : (E × Dt S E n) × (E × Ξ) => ((x.1.1, nz (x.1.2, x.2.1)), x.2.2)) ((jd ch ρ n t).prod ((stdGaussian E).prod κ)) ((jd ch ρ n 0).prod κ) := by
  have := jd_prob ch hρ n t
  have := jd_prob ch hρ n 0
  have m1 : Measurable fun q : (E × Dt S E n) × E => (q.1.1, nz (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) (nz_meas.comp (by fun_prop))
  have a : MeasurePreserving (fun q : (E × Dt S E n) × E => (q.1.1, nz (q.1.2, q.2))) ((jd ch ρ n t).prod (stdGaussian E)) (jd ch ρ n 0) := ⟨m1, rem_jl ch hρ n t⟩
  exact (a.prod (MeasurePreserving.id κ)).comp (measurePreserving_prodAssoc (jd ch ρ n t) (stdGaussian E) κ).symm
end

/-- **Bad events together.** -/
theorem row_core (ch : Chan π h) [Nontrivial (Ed d)] (hn : 0 < n) (hp : 0 < p) (p1 : p ≤ 1) (hK : 0 ≤ K) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (mk : Measurable (Function.uncurry k)) (bk : ∀ m y, |k m y| ≤ K)
    {A A' η P B D ε ε1 ε2 ε' e : ℝ} (hA : ∀ m y y', |H m y - H m y'| ≤ η + A * |y - y'|) (hA' : ∀ m y y', |θ m y - θ m y'| ≤ η + A' * |y - y'|) (A0 : 0 ≤ A) (A0' : 0 ≤ A')
    (near : ∀ m y, |H m y - k m (y / √p)| ≤ 2 * K * θ m y) (h2 : √ε1 + ε2 < √p) (he : 0 ≤ e) (hε : 0 ≤ ε) {t : ℝ≥0} {b0 : Ed d}
    (fin : ε + √(2 * K * (P + (η + A * (√B * (D / √p + √ε1))) + 2 * K * (P + (η + A' * (√B * (D / √p + √ε1)))))) ≤ ε')
    (m1 : ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε1 x} ≤ ENNReal.ofReal e) (m2 : jd ch (sphU (Ed d)) n t {q | ε2 < |⟪q.1, es ch d n t q.2⟫ - √p|} ≤ ENNReal.ofReal e)
    (m3 : dl ch (sphU (Ed d)) n t {ω | D < dv (dp ch (sphU (Ed d)) n t ω) p} ≤ ENNReal.ofReal e) (m4 : jd ch (sphU (Ed d)) n t {q | B * n < ‖rm fun i => (q.2.1 i).2‖ ^ 2} ≤ ENNReal.ofReal e)
    (m5 : ∀ s : ℝ, (s = 1 ∨ (s = -1 ∧ Sy π h)) → (∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S (Ed d) n × Ξ → Fin n → ℝ), Measurable c → (∀ x, ∑ i, c x i ^ 2 ≤ (n:ℝ)) →
        ((jd ch (sphU (Ed d)) n t).prod κ) {x | ε ^ 2 < fa1 ch (sphU (Ed d)) n t (sgf s χ) (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2} ≤ ENNReal.ofReal e) ∧
      dl ch (sphU (Ed d)) n t {ω | P < Pf ch (sphU (Ed d)) n t (sgf s χ) (sgf s H) ω} ≤ ENNReal.ofReal e ∧ dl ch (sphU (Ed d)) n t {ω | P < Pf ch (sphU (Ed d)) n t (fun _ _ => 0) (sgf s θ) ω} ≤ ENNReal.ofReal e)
    (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S (Ed d) n × Ξ → Fin n → ℝ) (mc : Measurable c) (hc : ∀ x, ∑ i, c x i ^ 2 ≤ (n:ℝ)) :
    ((jd ch (sphU (Ed d)) n 0).prod κ) {q | ε' < |prs ch χ k (c (q.1.2, q.2)) q.1.1 q.1.2|} ≤ ENNReal.ofReal (10 * e) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := jd_prob ch hρ n t
  have := dl_prob ch n t hρ
  have mS : MeasurableSet {q : (Ed d × Dt S (Ed d) n) × Ξ | ε' < |prs ch χ k (c (q.1.2, q.2)) q.1.1 q.1.2|} := measurableSet_lt measurable_const (prs_meas ch mχ mk mc).abs
  rw [← (rp_mp ch hρ n t κ).measure_preimage mS.nullMeasurableSet]
  set μ := (jd ch (sphU (Ed d)) n t).prod ((stdGaussian (Ed d)).prod κ) with hμ
  have f1 : MeasurePreserving (Prod.fst : (Ed d × Dt S (Ed d) n) × (Ed d × Ξ) → _) μ (jd ch (sphU (Ed d)) n t) := measurePreserving_fst
  have fs : MeasurePreserving (Prod.snd : Ed d × Dt S (Ed d) n → _) (jd ch (sphU (Ed d)) n t) (dl ch (sphU (Ed d)) n t) := ⟨measurable_snd, jd_snd ch hρ n t⟩
  have f2 : MeasurePreserving (fun x : (Ed d × Dt S (Ed d) n) × (Ed d × Ξ) => x.1.2) μ (dl ch (sphU (Ed d)) n t) := fs.comp f1
  have f3 : MeasurePreserving (fun x : (Ed d × Dt S (Ed d) n) × (Ed d × Ξ) => (x.1.2, x.2.1)) μ ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) := fs.prod measurePreserving_fst
  -- coefficients with the Gaussian vector as further randomness
  set c' : Dt S (Ed d) n × (Ed d × Ξ) → Fin n → ℝ := fun x => c (nz (x.1, x.2.1), x.2.2) with hc'
  have mc' : Measurable c' := mc.comp ((nz_meas.comp (by fun_prop : Measurable fun x : Dt S (Ed d) n × (Ed d × Ξ) => (x.1, x.2.1))).prodMk (by fun_prop))
  set U : ℝ → Set ((Ed d × Dt S (Ed d) n) × (Ed d × Ξ)) := fun s => ({x | ε ^ 2 < fa1 ch (sphU (Ed d)) n t (sgf s χ) (c' (x.1.2, x.2)) x.1.2 x.1.1 ^ 2} ∪
    (fun x => x.1.2) ⁻¹' {ω | P < Pf ch (sphU (Ed d)) n t (sgf s χ) (sgf s H) ω}) ∪ (fun x => x.1.2) ⁻¹' {ω | P < Pf ch (sphU (Ed d)) n t (fun _ _ => 0) (sgf s θ) ω} with hU
  have bU (s : ℝ) (hs : s = 1 ∨ (s = -1 ∧ Sy π h)) : μ (U s) ≤ ENNReal.ofReal (e + e + e) := by
    obtain ⟨a1, a2, a3⟩ := m5 s hs
    exact ub (ub (a1 _ _ c' mc' fun x => hc _) ((f2.measure_preimage_le _).trans a2) he he) ((f2.measure_preimage_le _).trans a3) (by positivity) he
  obtain ⟨V, hV, bV⟩ : ∃ V : Set ((Ed d × Dt S (Ed d) n) × (Ed d × Ξ)), (Sy π h → U (-1) ⊆ V) ∧ μ V ≤ ENNReal.ofReal (e + e + e) := by
    by_cases hS : Sy π h
    · exact ⟨U (-1), fun _ => Subset.rfl, bU _ (Or.inr ⟨rfl, hS⟩)⟩
    · exact ⟨∅, fun hh => absurd hh hS, by simp⟩
  have E0 : μ (Prod.fst ⁻¹' {q | ¬ ‖q.1‖ = 1}) ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact (f1.measure_preimage_le _).trans (le_of_eq (ae_iff.mp (jd_nm ch hρ n t)))
  have tot := ub (ub (ub (ub (ub (ub E0 ((f3.measure_preimage_le _).trans m1) le_rfl he) ((f1.measure_preimage_le _).trans m2) (by positivity) he) ((f2.measure_preimage_le _).trans m3) (by positivity) he)
    ((f1.measure_preimage_le _).trans m4) (by positivity) he) (bU 1 (Or.inl rfl)) (by positivity) (by positivity)) bV (by positivity) (by positivity)
  refine (measure_mono fun x hx => ?_).trans (tot.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_preimage, Set.mem_ofPred_eq, not_not, not_lt] at hcon
  obtain ⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩, y6⟩ := hcon
  have z : x ∉ U (sga ch d n t b0 (x.1.2, x.2.1)) := by
    rcases sga_or ch t b0 (x.1.2, x.2.1) with h1 | ⟨h1, h3⟩
    · rw [h1]; exact y5
    · rw [h1]; exact fun hh => y6 (hV h3 hh)
  simp only [hU, Set.mem_union, not_or, Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at z
  obtain ⟨⟨z1, z2⟩, z3⟩ := z
  have R := det_row ch hn hp p1 hK bχ bk hA hA' A0 A0' near (hc (nz (x.1.2, x.2.1), x.2.2)) y1 y0 y2 h2 y3 y4 z1 hε z2 z3
  exact absurd (R.trans fin) (not_le.mpr hx)
end Full
