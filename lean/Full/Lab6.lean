import Full.Lab5
/-! **The unrestricted optimum** `R(√p)`: no rule does better and the direction of the posterior mean attains it. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}
namespace Cls
variable (C : Cls f)
include C

theorem free_err (H : Mx dU (U1 f) r p) (hη : 0 < η) {ι : Type} {𝓕 : Filter ι} {g : ι → ℕ × ℕ} (hg : Tendsto g 𝓕 (Rg r)) {Ξ : ι → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)]
    (w : ∀ k, (Fin (g k).2 → Unit × Ed (g k).1) × Ξ k → Ed (g k).1) (mw : ∀ k, Measurable (w k)) : Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k))
      fun k => {q | ‖w k (q.1.2, q.2)‖ = 1 ∧ risk f ⟪w k (q.1.2, q.2), q.1.1⟫ < risk f √p - η} := by
  have sp := Real.sqrt_pos.mpr H.p0
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p)) η hη
  have E1 := H.pred hg μ w mw (show 0 < δ / 2 by positivity)
  have E3 : Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k)) fun k => {q | ¬ ‖q.1.1‖ = 1} := by
    refine Sm.of_ev ((hg.eventually H.nontriv).mono fun k _ => ?_)
    have := smp_prob H.m.chan (g k).1 (g k).2
    exact ae_iff.mp ((measurePreserving_fst (μ := smp dU (U1 f) (g k).1 (g k).2) (ν := μ k)).quasiMeasurePreserving.ae (smp_nm H.m.chan))
  refine (E1.union E3).mono (Eventually.of_forall fun k q hq => ?_)
  obtain ⟨w1, w3⟩ := hq
  by_contra hc
  obtain ⟨c1, c3⟩ := not_or.mp hc
  have c3 : ‖q.1.1‖ = 1 := not_not.mp c3
  have c1 := not_lt.mp fun hh => c1 ⟨w1, hh⟩
  have b1 : ⟪w k (q.1.2, q.2), q.1.1⟫ ≤ √p + δ / 2 := by
    have a := (abs_le.mp c1).2
    have b : ⟪w k (q.1.2, q.2), fitDir (U1 f) (g k).1 (g k).2 q.1.2⟫ ≤ 1 := by
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [w1, one_mul]; exact dr_le _
    have := mul_le_mul_of_nonneg_left b sp.le
    linarith
  have b2 := abs_real_inner_le_norm (w k (q.1.2, q.2)) q.1.1
  rw [w1, c3, one_mul] at b2
  have b2 := abs_le.mp b2
  rcases lt_or_ge ⟪w k (q.1.2, q.2), q.1.1⟫ √p with b3 | b3
  · have := C.risk_lt b2.1 b3 (Real.sqrt_le_one.mpr H.uni.mem.2.le)
    linarith
  · have := hδ (x := ⟪w k (q.1.2, q.2), q.1.1⟫) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]

/-- **Without a margin constraint** no rule has test error below `R(√p)` by a fixed amount, for the uniform prior. -/
theorem free_low (H : Mx dU (U1 f) r p) (hη : 0 < η) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)) (mw : ∀ k, Measurable (w k)) :
    Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | ‖w k q‖ = 1 ∧ terr f v (w k q) < risk f √p - η} ∂(sphU (Ed (d k)))) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  have E := C.free_err H hη hg (fun k => (Measure.pi fun _ : Fin (n k) => coin).prod (μ k)) (fun k q => w k (lbl (q.1, q.2.1), q.2.2)) (fun k => (mw k).comp (by
    have := (lbl_meas (d := d k) (n := n k)).comp (by fun_prop : Measurable fun q : (Fin (n k) → Unit × Ed (d k)) × ((Fin (n k) → Bool) × Ξ k) => (q.1, q.2.1))
    exact this.prodMk (by fun_prop)))
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) E
  have hρ := sphU_sph (E := Ed (d k))
  have mB : MeasurableSet {q : Ed (d k) × ((Fin (n k) → Ed (d k) × Bool) × Ξ k) | ‖w k q.2‖ = 1 ∧ risk f ⟪w k q.2, q.1⟫ < risk f √p - η} := by
    have m : Measurable fun q : Ed (d k) × ((Fin (n k) → Ed (d k) × Bool) × Ξ k) => w k q.2 := (mw k).comp measurable_snd
    have a1 : MeasurableSet {q : Ed (d k) × ((Fin (n k) → Ed (d k) × Bool) × Ξ k) | ‖w k q.2‖ = 1} := measurableSet_eq_fun m.norm measurable_const
    have a3 : MeasurableSet {q : Ed (d k) × ((Fin (n k) → Ed (d k) × Bool) × Ξ k) | risk f ⟪w k q.2, q.1⟫ < risk f √p - η} := measurableSet_lt (C.risk_cont.measurable.comp (by fun_prop)) measurable_const
    exact a1.inter a3
  refine (C.lab_avg (n := n k) (μ k) mB).symm.trans ?_
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  simp only
  congr 1
  ext q
  refine and_congr_right fun h => ?_
  rw [C.terr_eq hv h]

theorem fdm (H : Mx dU (U1 f) r p) (d n : ℕ) : Measurable (fitDir (U1 f) d n) := by
  rcases subsingleton_or_nontrivial (Ed d) with h | h
  · exact measurable_of_subsingleton_codomain _
  · exact H.fd_meas

/-- **The direction of the posterior mean** has test error tending to `R(√p)`, at every fixed direction. -/
theorem free_att (H : Mx dU (U1 f) r p) (hη : 0 < η) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖fitDir (U1 f) (d k) (n k) (uns z)‖ = 1 ∧ |terr f (v k) (fitDir (U1 f) (d k) (n k) (uns z)) - risk f √p| < η)}) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p)) η hη
  have mp (k : ℕ × ℕ) : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) => (q, ())) (smp dU (U1 f) k.1 k.2) ((smp dU (U1 f) k.1 k.2).prod (Measure.dirac ())) := by
    have := smp_prob H.m.chan k.1 k.2
    exact ⟨by fun_prop, (Measure.prod_dirac ()).symm⟩
  have E1 := (H.pred tendsto_id (fun _ => (Measure.dirac () : Measure Unit)) (fun k q => fitDir (U1 f) k.1 k.2 q.1) (fun k => (C.fdm H _ _).comp measurable_fst) (show 0 < δ / 2 by positivity)).map (fun k => (mp k).measurable) fun k => (mp k).map_eq
  have E2 : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ ‖fitDir (U1 f) k.1 k.2 q.2‖ = 1} := H.fd_one.map (fun k => measurable_snd) fun k => rfl
  have E : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖fitDir (U1 f) k.1 k.2 q.2‖ = 1 ∧ |risk f ⟪fitDir (U1 f) k.1 k.2 q.2, q.1⟫ - risk f √p| < η)} := by
    refine (E1.union E2).mono (Eventually.of_forall fun k q hq => ?_)
    by_contra hc
    obtain ⟨c1, c2⟩ := not_or.mp hc
    have c2 : ‖fitDir (U1 f) k.1 k.2 q.2‖ = 1 := not_not.mp c2
    have c1 := not_lt.mp fun hh => c1 ⟨c2, hh⟩
    have c1 : |⟪fitDir (U1 f) k.1 k.2 q.2, q.1⟫ - √p * ⟪fitDir (U1 f) k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫| ≤ δ / 2 := c1
    rw [real_inner_self_eq_norm_sq, c2, one_pow, mul_one] at c1
    refine hq ⟨c2, ?_⟩
    have := hδ (x := ⟪fitDir (U1 f) k.1 k.2 q.2, q.1⟫) (by rw [Real.dist_eq]; linarith)
    rwa [Real.dist_eq] at this
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) (E.comp hg)
  have mR : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => fitDir (U1 f) (d k) (n k) q.2 := H.fd_meas.comp measurable_snd
  have mA : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ¬ (‖fitDir (U1 f) (d k) (n k) q.2‖ = 1 ∧ |risk f ⟪fitDir (U1 f) (d k) (n k) q.2, q.1⟫ - risk f √p| < η)} := by
    refine MeasurableSet.compl ?_
    have a1 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ‖fitDir (U1 f) (d k) (n k) q.2‖ = 1} := measurableSet_eq_fun mR.norm measurable_const
    have a3 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | |risk f ⟪fitDir (U1 f) (d k) (n k) q.2, q.1⟫ - risk f √p| < η} := by
      have : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => risk f ⟪fitDir (U1 f) (d k) (n k) q.2, q.1⟫ := C.risk_cont.measurable.comp (mR.inner measurable_fst)
      exact measurableSet_lt (this.sub_const _).abs measurable_const
    exact a1.inter a3
  have e := C.fix_lab mA (fun O u x => ?_) (hv k)
  · refine e.symm.trans (congrArg _ ?_)
    ext z
    refine not_congr (and_congr_right fun h => ?_)
    simp only at h ⊢
    rw [C.terr_eq (hv k) h]
  · have eR : fitDir (U1 f) (d k) (n k) (rts O x) = O (fitDir (U1 f) (d k) (n k) x) := fit_rot C.marg.chan.meas (fun _ x => C.nn x) O x
    simp only [Set.mem_ofPred_eq, eR, O.norm_map, O.inner_map_map]
end Cls
end Full
