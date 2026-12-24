import Full.Dg1
/-! **Theorem 2 for a random direction.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

theorem Sc.t_pos {ν : Measure (ℝ × ℝ)} (H : Sc ν) (hκ : 0 < κ) (hD : Dk ν κ t < ⊤) : 0 < t := by
  have a := H.need hD
  have b := H.fm
  have c := H.zf
  have d := mul_pos (mul_pos hκ (s_pos t)) b
  exact (pos_iff_pos_of_mul_pos (d.trans_le a)).mpr c

theorem Sc.dk_mono {ν : Measure (ℝ × ℝ)} (hκ : κ ≤ κ') (t : ℝ) : Dk ν κ t ≤ Dk ν κ' t := by
  refine cost_mono (Eventually.of_forall fun ω => ?_)
  unfold hur
  have := mul_le_mul_of_nonneg_right hκ (s_pos t).le
  linarith

/-- The best alignment is positive. -/
theorem Sc.l_pos {ν : Measure (ℝ × ℝ)} (H : Sc ν) (hκ : 0 ≤ κ) (hk : κ < kst ν r) : 0 < ellE (tst ν r κ) := by
  obtain ⟨κ1, a, t0, b⟩ := H.lt_kst hκ hk
  have t1 : 0 < t0 := H.t_pos (hκ.trans_lt a) (b.trans ENNReal.ofReal_lt_top)
  have : (t0 : EReal) ≤ tst ν r κ := H.tst_ge ((Sc.dk_mono a.le t0).trans b.le)
  have l0 : 0 < ell t0 := by unfold ell; exact div_pos t1 (s_pos _)
  unfold ellE
  split_ifs with h1 h2
  · exact one_pos
  · rw [h2] at this; exact absurd this (by simp)
  · refine l0.trans_le (ell_mono.monotone ?_)
    exact (EReal.coe_le_coe_iff).mp (by rwa [EReal.coe_toReal h1 h2])

theorem ellE_le (x : EReal) : ellE x ≤ 1 := by
  unfold ellE; split_ifs
  · exact le_rfl
  · norm_num
  · exact (ell_lt _).le

/-- **The rule**: direction of the center of mass of the vectors in the open unit ball with margin above `κ` and product with the fitted direction above `c`. -/
def rul (h : S → ℝ → ℝ) (κ c : ℝ) (d n : ℕ) (x : Fin n → S × Ed d) : Ed d := dr (kbar κ c (rws x) (fitDir h d n x))

theorem kbar_meas (κ c : ℝ) : Measurable fun q : (Fin n → Ed d) × Ed d => kbar κ c q.1 q.2 := by
  let T : Set (((Fin n → Ed d) × Ed d) × Ed d) := {q | q.2 ∈ Kv κ c q.1.1 q.1.2}
  have mT : MeasurableSet T := by
    have a1 : MeasurableSet {q : ((Fin n → Ed d) × Ed d) × Ed d | ‖q.2‖ < 1} := measurableSet_lt (by fun_prop) measurable_const
    have a3 : MeasurableSet {q : ((Fin n → Ed d) × Ed d) × Ed d | c < ⟪q.2, q.1.2⟫} := measurableSet_lt measurable_const (by fun_prop)
    refine a1.inter (MeasurableSet.inter ?_ a3)
    have : {q : ((Fin n → Ed d) × Ed d) × Ed d | ∀ i, κ < ⟪q.1.1 i, q.2⟫} = ⋂ i, {q | κ < ⟪q.1.1 i, q.2⟫} := by ext; simp
    change MeasurableSet {q : ((Fin n → Ed d) × Ed d) × Ed d | ∀ i, κ < ⟪q.1.1 i, q.2⟫}
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
  have s : StronglyMeasurable fun q : ((Fin n → Ed d) × Ed d) × Ed d => T.indicator (fun q => q.2) q := (measurable_snd.indicator mT).stronglyMeasurable
  have := (s.integral_prod_right' (ν := (volume : Measure (Ed d)))).measurable
  have e : (fun q : (Fin n → Ed d) × Ed d => kbar κ c q.1 q.2) = fun q => ∫ w, T.indicator (fun q => q.2) (q, w) := by
    funext q
    rw [kbar, ← integral_indicator (kv_open κ c q.1 q.2).measurableSet]; rfl
  rw [e]; exact this

section
variable [Fintype S] [MeasurableSingletonClass S]
namespace Mx
variable (H : Mx π h r p)
include H

theorem rul_meas (κ c : ℝ) [Nontrivial (Ed d)] : Measurable (rul h κ c d n) := by
  have a : Measurable fun x : Fin n → S × Ed d => kbar κ c (rws x) (fitDir h d n x) := Measurable.comp (g := fun q : (Fin n → Ed d) × Ed d => kbar κ c q.1 q.2) (f := fun x : Fin n → S × Ed d => (rws x, fitDir h d n x)) (kbar_meas κ c) H.pair_meas
  unfold rul; exact dr_meas.comp a

/-- Events of the sample alone, in the joint experiment. -/
theorem up {ι : Type} {𝓕 : Filter ι} {g : ι → ℕ × ℕ} (hg : Tendsto g 𝓕 (Rg r)) {Ξ : ι → Type} [∀ k, MeasurableSpace (Ξ k)] (κ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (κ k)]
    {A : ∀ k : ℕ × ℕ, Set (Fin k.2 → S × Ed k.1)} (hA : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) A) :
    Sm 𝓕 (fun k => (smp π h (g k).1 (g k).2).prod (κ k)) fun k => {q | q.1.2 ∈ A (g k)} := by
  refine (hA.comp hg).map (f := fun k (q : (Ed (g k).1 × (Fin (g k).2 → S × Ed (g k).1)) × Ξ k) => q.1.2) (fun k => by fun_prop) fun k => ?_
  have := smp_prob H.m.chan (g k).1 (g k).2
  have := Measure.map_map (μ := (smp π h (g k).1 (g k).2).prod (κ k)) (g := Prod.snd) (f := Prod.fst) measurable_snd measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at this
  exact this.symm

/-- **No better alignment**: with high probability no unit vector with margin at least `κ` has product more than `l(t_κ) + δ` with the fitted direction. -/
theorem no_better (hν : Sc (zfl π h p)) (hκ : 0 ≤ κ) (hk : κ < kst (zfl π h p) r) {δ : ℝ} (hδ : 0 < δ) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ∃ w : Ed k.1, ‖w‖ = 1 ∧ (∀ i, κ ≤ ⟪rws x i, w⟫) ∧ ellE (tst (zfl π h p) r κ) + δ < ⟪w, fitDir h k.1 k.2 x⟫} := by
  have l0 := hν.l_pos hκ hk
  refine (H.no_dir hν (κ := κ) (K := Icc (ellE (tst (zfl π h p) r κ) + δ) 1) isCompact_Icc (fun c hc => ⟨by linarith [hc.1], hc.2⟩) fun c hc => hν.forb_beyond H.r0 hκ hk ⟨by linarith [hc.1], hc.2⟩ (by linarith [hc.1])).mono
    (Eventually.of_forall fun k x hx => ?_)
  obtain ⟨w, a, b, e⟩ := hx
  refine ⟨w, a, b, e.le, ?_⟩
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [a, one_mul]; exact dr_le _

theorem all_dir (hν : Sc (zfl π h p)) (hf : ∀ c ∈ Icc (-1:ℝ) 1, forb (zfl π h p) r κ c) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ∃ w : Ed k.1, ‖w‖ = 1 ∧ ∀ i, κ ≤ ⟪rws x i, w⟫} := by
  refine (H.no_dir hν (κ := κ) (K := Icc (-1:ℝ) 1) isCompact_Icc le_rfl hf).mono (Eventually.of_forall fun k x hx => ?_)
  obtain ⟨w, a, b⟩ := hx
  refine ⟨w, a, b, abs_le.mp ((abs_real_inner_le_norm _ _).trans ?_)⟩
  rw [a, one_mul]; exact dr_le _

/-- **The rule at a fixed level below the best alignment.** -/
theorem rul_ok (hν : Sc (zfl π h p)) (hκ : 0 ≤ κ) (hk : κ < kst (zfl π h p) r) (c0 : 0 ≤ c) (hc : c < ellE (tst (zfl π h p) r κ)) :
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ¬ (‖rul h κ c k.1 k.2 x‖ = 1 ∧ (∀ i, κ < ⟪rws x i, rul h κ c k.1 k.2 x⟫) ∧ c < ⟪rul h κ c k.1 k.2 x, fitDir h k.1 k.2 x⟫)} := by
  obtain ⟨κ', a, t, _, b, e, g⟩ := hν.reach H.r0 hκ hk hc
  refine (H.some_dir hν a b e g).mono (Eventually.of_forall fun k x hx hh => hx (kbar_ok hκ c0 hh.2))

/-- **A sequence of rules** whose alignment converges to the best one. -/
theorem rules (hν : Sc (zfl π h p)) (hκ : 0 ≤ κ) (hk : κ < kst (zfl π h p) r) : ∃ c : ℕ × ℕ → ℝ, ∀ δ > 0,
    Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ¬ (‖rul h κ (c k) k.1 k.2 x‖ = 1 ∧ (∀ i, κ < ⟪rws x i, rul h κ (c k) k.1 k.2 x⟫) ∧
      |⟪rul h κ (c k) k.1 k.2 x, fitDir h k.1 k.2 x⟫ - ellE (tst (zfl π h p) r κ)| ≤ δ)} := by
  set L := ellE (tst (zfl π h p) r κ)
  have l0 : 0 < L := hν.l_pos hκ hk
  let a : ℕ → ℝ := fun m => L * (1 - 1 / ((m:ℝ) + 1))
  have a0 (m : ℕ) : 0 ≤ a m := mul_nonneg l0.le (sub_nonneg.mpr (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
  have a1 (m : ℕ) : a m < L := by
    have : 0 < 1 / ((m:ℝ) + 1) := by positivity
    simp only [a]; nlinarith
  have aL : Tendsto a atTop (𝓝 L) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).const_mul L
    rwa [sub_zero, mul_one] at this
  obtain ⟨m, hm, hP⟩ := diag (Rg.snd (r := r)) fun m => H.rul_ok hν hκ hk (a0 m) (a1 m)
  refine ⟨fun k => a (m k), fun δ hδ => ?_⟩
  have hP : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) _ := hP
  refine (hP.union (H.no_better hν hκ hk hδ)).mono ?_
  filter_upwards [(aL.comp hm).eventually (lt_mem_nhds (show L - δ < L by linarith))] with k hk1 x hx
  by_contra hc
  simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hc
  refine hx ⟨b1, b2, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hk1 : L - δ < a (m k) := hk1
    linarith
  · by_contra hh
    exact b4 ⟨_, b1, fun i => (b2 i).le, by linarith [not_le.mp hh]⟩
end Mx
end

namespace Cls
variable (C : Cls f)
include C

/-- **Lower bound for the test error.** -/
theorem err_low (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) {ι : Type} {𝓕 : Filter ι} {g : ι → ℕ × ℕ} (hg : Tendsto g 𝓕 (Rg r)) {Ξ : ι → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)]
    (w : ∀ k, (Fin (g k).2 → Unit × Ed (g k).1) × Ξ k → Ed (g k).1) (mw : ∀ k, Measurable (w k)) : Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k))
      fun k => {q | ‖w k (q.1.2, q.2)‖ = 1 ∧ (∀ i, κ ≤ ⟪rws q.1.2 i, w k (q.1.2, q.2)⟫) ∧ risk f ⟪w k (q.1.2, q.2), q.1.1⟫ < risk f (√p * ellE (tst (zfl dU (U1 f) p) r κ)) - η} := by
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ)
  have l0 : 0 < L := hν.l_pos hκ hk
  have l1 : L ≤ 1 := ellE_le _
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p * L)) η hη
  have E1 := H.pred hg μ w mw (show 0 < δ / 4 by positivity)
  have E2 := H.up hg μ (H.no_better hν hκ hk (show 0 < δ / 4 by positivity))
  have E3 : Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k)) fun k => {q | ¬ ‖q.1.1‖ = 1} := by
    refine Sm.of_ev ((hg.eventually H.nontriv).mono fun k _ => ?_)
    have := smp_prob H.m.chan (g k).1 (g k).2
    exact ae_iff.mp ((measurePreserving_fst (μ := smp dU (U1 f) (g k).1 (g k).2) (ν := μ k)).quasiMeasurePreserving.ae (smp_nm H.m.chan))
  refine ((E1.union E2).union E3).mono (Eventually.of_forall fun k q hq => ?_)
  obtain ⟨w1, w2, w3⟩ := hq
  by_contra hc
  simp only [mem_union, not_or, Set.mem_ofPred_eq, not_and, not_lt, not_not, not_exists, not_and] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have c1 := c1 w1
  have c2 := c2 _ w1 w2
  have b1 : ⟪w k (q.1.2, q.2), q.1.1⟫ ≤ √p * L + δ / 2 := by
    have := (abs_le.mp c1).2
    have := mul_le_mul_of_nonneg_left c2 sp.le
    nlinarith
  have b2 := abs_real_inner_le_norm (w k (q.1.2, q.2)) q.1.1
  rw [w1, c3, one_mul] at b2
  have b2 := abs_le.mp b2
  rcases lt_or_ge ⟪w k (q.1.2, q.2), q.1.1⟫ (√p * L) with b3 | b3
  · have := C.risk_lt b2.1 b3 (by nlinarith)
    linarith
  · have := hδ (x := ⟪w k (q.1.2, q.2), q.1.1⟫) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]

/-- **Attainment**: the rules meet the margin strictly and their test error converges to the optimal one. -/
theorem err_att (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) : ∃ c : ℕ × ℕ → ℝ, ∀ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2)
      fun k => {q | ¬ (‖rul (U1 f) κ (c k) k.1 k.2 q.2‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, rul (U1 f) κ (c k) k.1 k.2 q.2⟫) ∧
        |risk f ⟪rul (U1 f) κ (c k) k.1 k.2 q.2, q.1⟫ - risk f (√p * ellE (tst (zfl dU (U1 f) p) r κ))| < η)} := by
  classical
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ)
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  obtain ⟨c, hc⟩ := H.rules hν hκ hk
  refine ⟨c, fun η hη => ?_⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p * L)) η hη
  have E1 : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖rul (U1 f) κ (c k) k.1 k.2 q.2‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, rul (U1 f) κ (c k) k.1 k.2 q.2⟫) ∧
      |⟪rul (U1 f) κ (c k) k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫ - L| ≤ δ / 4)} := (hc (δ / 4) (by positivity)).map (fun k => measurable_snd) fun k => rfl
  have E2 := H.pred tendsto_id (fun _ => (Measure.dirac () : Measure Unit)) (fun k q => if Nontrivial (Ed k.1) then rul (U1 f) κ (c k) k.1 k.2 q.1 else 0) (fun k => by
    split_ifs with hh
    · exact (H.rul_meas κ (c k)).comp measurable_fst
    · exact measurable_const) (show 0 < δ / 4 by positivity)
  have mp (k : ℕ × ℕ) : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) => (q, ())) (smp dU (U1 f) k.1 k.2) ((smp dU (U1 f) k.1 k.2).prod (Measure.dirac ())) := by
    have := smp_prob H.m.chan k.1 k.2
    exact ⟨by fun_prop, (Measure.prod_dirac ()).symm⟩
  have E3 := E2.map (fun k => (mp k).measurable) fun k => (mp k).map_eq
  refine (E1.union E3).mono (H.nontriv.mono fun k hn q hq => ?_)
  by_contra hh
  obtain ⟨a, a4⟩ := not_or.mp hh
  obtain ⟨a1, a2, a3⟩ := not_not.mp a
  refine hq ⟨a1, a2, ?_⟩
  have a4 : ¬ (‖(if Nontrivial (Ed k.1) then rul (U1 f) κ (c k) k.1 k.2 q.2 else 0)‖ = 1 ∧ δ / 4 < |⟪(if Nontrivial (Ed k.1) then rul (U1 f) κ (c k) k.1 k.2 q.2 else 0), q.1⟫ -
    √p * ⟪(if Nontrivial (Ed k.1) then rul (U1 f) κ (c k) k.1 k.2 q.2 else 0), fitDir (U1 f) k.1 k.2 q.2⟫|) := a4
  rw [if_pos hn] at a4
  have a4 := not_lt.mp fun hh => a4 ⟨a1, hh⟩
  have := hδ (x := ⟪rul (U1 f) κ (c k) k.1 k.2 q.2, q.1⟫) (by
    rw [Real.dist_eq]
    have e : ⟪rul (U1 f) κ (c k) k.1 k.2 q.2, q.1⟫ - √p * L = (⟪rul (U1 f) κ (c k) k.1 k.2 q.2, q.1⟫ - √p * ⟪rul (U1 f) κ (c k) k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫) +
      √p * (⟪rul (U1 f) κ (c k) k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫ - L) := by ring
    rw [e]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos sp]
    have := mul_le_mul s1 a3 (abs_nonneg _) zero_le_one
    linarith)
  rwa [Real.dist_eq] at this
end Cls
end Full
