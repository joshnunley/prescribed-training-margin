import Full.Rk1
/-! **Prediction and diagonal sequences.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p r ε κ κ' c t : ℝ} {d n : ℕ}

theorem Sm.of_le {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ∀ k, Set (Ω k)} (H : ∀ δ > 0, ∀ᶠ k in F, μ k (A k) ≤ ENNReal.ofReal δ) : Sm F μ A := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have t : min δ 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have t0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' t
  refine (H _ t0).mono fun k hk => hk.trans ?_
  rw [ENNReal.ofReal_toReal t]; exact min_le_left _ _

theorem Sm.of_ev {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ∀ k, Set (Ω k)} (H : ∀ᶠ k in F, μ k (A k) = 0) : Sm F μ A :=
  tendsto_const_nhds.congr' (H.mono fun _ hk => hk.symm)

/-- The direction is a unit vector. -/
theorem smp_nm (ch : Chan π h) [Nontrivial (Ed d)] : ∀ᵐ q ∂(smp π h d n), ‖q.1‖ = 1 := by
  have := mark_prob ch
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  rw [smp, ae_map_iff smf_meas.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact (measurePreserving_fst (μ := sphU (Ed d)) (ν := (Measure.pi fun _ : Fin n => markLaw π h).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d)))).quasiMeasurePreserving.ae hρ.nm

/-- **Diagonal sequences**: events that become rare for every fixed index also become rare along a slowly growing index. -/
theorem diag {ι : Type} {F : Filter ι} {N : ι → ℕ} (hN : Tendsto N F atTop) {P : ι → ℕ → ℝ≥0∞} (H : ∀ m, Tendsto (fun k => P k m) F (𝓝 0)) :
    ∃ m : ι → ℕ, Tendsto m F atTop ∧ Tendsto (fun k => P k (m k)) F (𝓝 0) := by
  classical
  let Q (k : ι) (m : ℕ) : Prop := P k m ≤ ENNReal.ofReal (1 / ((m:ℝ) + 1))
  have ev (M : ℕ) : ∀ᶠ k in F, M ≤ Nat.findGreatest (Q k) (N k) ∧ Q k (Nat.findGreatest (Q k) (N k)) := by
    filter_upwards [hN.eventually_ge_atTop M, (H M).eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (show (0:ℝ) < 1 / ((M:ℝ) + 1) by positivity)))] with k a b
    exact ⟨Nat.le_findGreatest a b, Nat.findGreatest_spec (P := Q k) a b⟩
  have T : Tendsto (fun k => Nat.findGreatest (Q k) (N k)) F atTop := tendsto_atTop.mpr fun M => (ev M).mono fun k hk => hk.1
  refine ⟨fun k => Nat.findGreatest (Q k) (N k), T, ?_⟩
  have l : Tendsto (fun k => ENNReal.ofReal (1 / ((Nat.findGreatest (Q k) (N k) : ℝ) + 1))) F (𝓝 0) := by
    have := (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp T
    rwa [ENNReal.ofReal_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l (Eventually.of_forall fun _ => zero_le) ((ev 0).mono fun k hk => hk.2)

section
variable [Fintype S] [MeasurableSingletonClass S]
namespace Mx
variable (H : Mx π h r p)
include H

/-- **Prediction**: inner products with the direction of rules computed from the sample and independent randomness. -/
theorem pred {ι : Type} {𝓕 : Filter ι} {g : ι → ℕ × ℕ} (hg : Tendsto g 𝓕 (Rg r)) {Ξ : ι → Type} [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)]
    (w : ∀ k, (Fin (g k).2 → S × Ed (g k).1) × Ξ k → Ed (g k).1) (mw : ∀ k, Measurable (w k)) (hε : 0 < ε) : Sm 𝓕 (fun k => (smp π h (g k).1 (g k).2).prod (κ k))
      fun k => {q | ‖w k (q.1.2, q.2)‖ = 1 ∧ ε < |⟪w k (q.1.2, q.2), q.1.1⟫ - √p * ⟪w k (q.1.2, q.2), fitDir h (g k).1 (g k).2 q.1.2⟫|} := by
  classical
  refine Sm.of_le fun δ hδ => ?_
  filter_upwards [hg.eventually (theorem1_pos H.m.chan H.r0 H.uni H.p0 (lt_min hε hδ)), hg.eventually H.nontriv] with k hk _
  have := smp_prob H.m.chan (g k).1 (g k).2
  obtain ⟨e0, he0⟩ := exists_norm_eq (Ed (g k).1) zero_le_one
  let w' : ((Fin (g k).2 → S × Ed (g k).1) × Ed (g k).1) × Ξ k → Ed (g k).1 := fun q => if ‖w k (q.1.1, q.2)‖ = 1 then w k (q.1.1, q.2) else e0
  have mq : Measurable fun q : ((Fin (g k).2 → S × Ed (g k).1) × Ed (g k).1) × Ξ k => w k (q.1.1, q.2) := (mw k).comp (by fun_prop)
  have mw' : Measurable w' := Measurable.ite (measurableSet_eq_fun mq.norm measurable_const) mq measurable_const
  have nw' (q : ((Fin (g k).2 → S × Ed (g k).1) × Ed (g k).1) × Ξ k) : ‖w' q‖ = 1 := by
    simp only [w']
    split_ifs with h'
    · exact h'
    · exact he0
  have b := hk.2.2 (Ξ k) (κ k) w' mw' nw'
  have ns : ¬ Sy π h := fun hh => H.ns ((Symm.iff H.m).mp hh)
  have mp : MeasurePreserving (fun q : ((Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ed (g k).1) × Ξ k => (q.1.1, q.2)) (((smp π h (g k).1 (g k).2).prod (stdGaussian (Ed (g k).1))).prod (κ k)) ((smp π h (g k).1 (g k).2).prod (κ k)) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have mw2 : Measurable fun q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k => w k (q.1.2, q.2) := (mw k).comp (by fun_prop)
  have mf : Measurable fun q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k => fitDir h (g k).1 (g k).2 q.1.2 := H.fd_meas.comp (by fun_prop)
  have mS : MeasurableSet {q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k | ‖w k (q.1.2, q.2)‖ = 1 ∧ ε < |⟪w k (q.1.2, q.2), q.1.1⟫ - √p * ⟪w k (q.1.2, q.2), fitDir h (g k).1 (g k).2 q.1.2⟫|} := by
    have a1 := mw2.inner (𝕜 := ℝ) (by fun_prop : Measurable fun q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k => q.1.1)
    have a2 := mw2.inner (𝕜 := ℝ) mf
    have a3 : MeasurableSet {q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k | ε < |⟪w k (q.1.2, q.2), q.1.1⟫ - √p * ⟪w k (q.1.2, q.2), fitDir h (g k).1 (g k).2 q.1.2⟫|} :=
      measurableSet_lt measurable_const (a1.sub (a2.const_mul _)).abs
    exact (measurableSet_eq_fun mw2.norm measurable_const).inter a3
  rw [← mp.measure_preimage mS.nullMeasurableSet]
  refine (measure_mono fun q hq => ?_).trans (b.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  obtain ⟨h1, h2⟩ := hq
  have e1 : w' ((q.1.1.2, q.1.2), q.2) = w k (q.1.1.2, q.2) := if_pos h1
  change min ε δ < |⟪w' ((q.1.1.2, q.1.2), q.2), og π h (axis H.m.chan (g k).1 (g k).2 q.1.1.2 q.1.2) q.1.1.1⟫ - √p * ⟪w' ((q.1.1.2, q.1.2), q.2), axis H.m.chan (g k).1 (g k).2 q.1.1.2 q.1.2⟫|
  have e2 : og π h (axis H.m.chan (g k).1 (g k).2 q.1.1.2 q.1.2) q.1.1.1 = q.1.1.1 := by unfold og; rw [if_neg fun hh => ns hh.1]
  rw [e1, e2, H.ax_eq]
  exact (min_le_left _ _).trans_lt h2
end Mx
end
end Full
