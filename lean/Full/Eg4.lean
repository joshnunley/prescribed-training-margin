import Full.Eg3
/-! **Every rule that meets the margin with the sharp error is close to the cone projection.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin
variable {f : ℝ → ℝ} {p r κ η δ : ℝ} {d n : ℕ}

/-- Events of a rule that are equivariant under rotations. -/
theorem eqr_ev {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} {w : (Fin n → Ed d × Bool) × Ξ → Ed d} (mw : Measurable w) (he : Eqr μ w) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (z : Fin n → Ed d × Bool) {A B : Set (Ed d)} (mA : MeasurableSet A)
    (hB : ∀ y, O y ∈ A ↔ y ∈ B) : μ {ξ | w (rtl O z, ξ) ∈ A} = μ {ξ | w (z, ξ) ∈ B} := by
  have m1 : Measurable fun ξ => w (rtl O z, ξ) := mw.comp measurable_prodMk_left
  have m2 : Measurable fun ξ => O (w (z, ξ)) := O.continuous.measurable.comp (mw.comp measurable_prodMk_left)
  have e := congrArg (fun m => m A) (he O z)
  rw [Measure.map_apply m1 mA, Measure.map_apply m2 mA] at e
  exact e.trans (congrArg μ (Set.ext fun ξ => hB _))

namespace Cls
variable (C : Cls f)
include C

/-- The rule misses the margin or its error exceeds the level `b`. -/
def _root_.Full.mis (f : ℝ → ℝ) (κ b : ℝ) {Ξ : Type} (w : (Fin n → Ed d × Bool) × Ξ → Ed d) : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ)) := {q | ¬ (Mgn κ (w q.2) q.2.1 ∧ risk f ⟪w q.2, q.1⟫ ≤ b)}

theorem mis_meas {Ξ : Type} [MeasurableSpace Ξ] {w : (Fin n → Ed d × Bool) × Ξ → Ed d} (mw : Measurable w) (b : ℝ) : MeasurableSet (mis f κ b w) := by
  have ms := sgy_meas
  have m : Measurable fun q : Ed d × ((Fin n → Ed d × Bool) × Ξ) => w q.2 := mw.comp measurable_snd
  have a1 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ‖w q.2‖ = 1} := measurableSet_eq_fun m.norm measurable_const
  have a2 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ∀ i, κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} := by
    have : {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ∀ i, κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} = ⋂ i, {q | κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} := by ext; simp
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const (Measurable.mul (ms.comp (by fun_prop)) (Measurable.inner (by fun_prop) m))
  have a3 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | risk f ⟪w q.2, q.1⟫ ≤ b} := measurableSet_le (C.risk_cont.measurable.comp (m.inner measurable_fst)) measurable_const
  exact ((a1.inter a2).inter a3).compl

/-- The rule is at distance at least `δ` from the cone projection. -/
def _root_.Full.off (f : ℝ → ℝ) (κ δ : ℝ) {Ξ : Type} (w : (Fin n → Ed d × Bool) × Ξ → Ed d) : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ)) := {q | δ ≤ ‖w q.2 - cwr (U1 f) κ d n (uns q.2.1)‖}

theorem off_meas (H : Mx dU (U1 f) r p) [Nontrivial (Ed d)] {Ξ : Type} [MeasurableSpace Ξ] {w : (Fin n → Ed d × Bool) × Ξ → Ed d} (mw : Measurable w) (δ : ℝ) : MeasurableSet (off f κ δ w) := by
  have m1 : Measurable fun q : Ed d × ((Fin n → Ed d × Bool) × Ξ) => w q.2 := mw.comp measurable_snd
  have m2 : Measurable fun q : Ed d × ((Fin n → Ed d × Bool) × Ξ) => cwr (U1 f) κ d n (uns q.2.1) := (H.cwr_meas κ).comp (uns_meas.comp (by fun_prop))
  exact measurableSet_le measurable_const (m1.sub m2).norm

/-- The joint statement. -/
theorem uniq_joint (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hδ : 0 < δ) {ι : Type} {𝓕 : Filter ι} {g : ι → ℕ × ℕ} (hg : Tendsto g 𝓕 (Rg r)) {Ξ : ι → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)]
    (w : ∀ k, (Fin (g k).2 → Unit × Ed (g k).1) × Ξ k → Ed (g k).1) (mw : ∀ k, Measurable (w k))
    (hw : ∀ η > 0, Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k)) fun k => {q | ¬ (feasible (rws q.1.2) κ (w k (q.1.2, q.2)) ∧ risk f ⟪w k (q.1.2, q.2), q.1.1⟫ ≤ bopt f p r κ + η)}) :
    Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k)) fun k => {q | δ ≤ ‖w k (q.1.2, q.2) - cwr (U1 f) κ (g k).1 (g k).2 q.1.2‖} := by
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ)
  have l0 : 0 < L := hν.l_pos hκ hk
  have l1 : L ≤ 1 := ellE_le _
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  -- the tolerance
  obtain ⟨ε, ε0, e1, e2⟩ : ∃ ε > 0, ε ≤ L / 2 ∧ ε + 2 * ε / √p < min (δ ^ 2 * L / 4) L := by
    have t : Tendsto (fun ε : ℝ => ε + 2 * ε / √p) (𝓝 0) (𝓝 (0 + 2 * 0 / √p)) := by apply Continuous.tendsto; fun_prop
    rw [mul_zero, zero_div, add_zero] at t
    have a := (t.eventually (gt_mem_nhds (show 0 < min (δ ^ 2 * L / 4) L from lt_min (by positivity) l0))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, b1, b2⟩ := (a.and (Ioo_mem_nhdsGT (show 0 < L / 2 by linarith))).exists
    exact ⟨ε, b2.1, b2.2.le, b1⟩
  have sl : √p * L ≤ 1 := mul_le_one₀ s1 l0.le l1
  have low : -1 ≤ √p * L - ε := by have := mul_pos sp l0; linarith
  set η := risk f (√p * L - ε) - risk f (√p * L) with hη
  have η0 : 0 < η := sub_pos.mpr (C.risk_lt low (by linarith) sl)
  have E1 := H.pred hg μ w mw ε0
  have E2 := H.up hg μ (H.cwr_ip hν hκ hk ε0)
  have E3 := hw η η0
  have E4 : Sm 𝓕 (fun k => (smp dU (U1 f) (g k).1 (g k).2).prod (μ k)) fun k => {q | ¬ ‖q.1.1‖ = 1} := by
    refine Sm.of_ev ((hg.eventually H.nontriv).mono fun k _ => ?_)
    have := smp_prob H.m.chan (g k).1 (g k).2
    exact ae_iff.mp ((measurePreserving_fst (μ := smp dU (U1 f) (g k).1 (g k).2) (ν := μ k)).quasiMeasurePreserving.ae (smp_nm H.m.chan))
  refine (((E1.union E2).union E3).union E4).mono (Eventually.of_forall fun k q hq => ?_)
  by_contra hc
  obtain ⟨c, c4⟩ := not_or.mp hc
  have c4 := not_not.mp c4
  obtain ⟨c, c3⟩ := not_or.mp c
  obtain ⟨c1, c2⟩ := not_or.mp c
  obtain ⟨a1, a2⟩ := not_not.mp c2
  obtain ⟨a3, a4⟩ := not_not.mp c3
  have c1 := not_lt.mp fun hh => c1 ⟨a3.1, hh⟩
  set e := fitDir (U1 f) (g k).1 (g k).2 q.1.2
  set W := cwr (U1 f) κ (g k).1 (g k).2 q.1.2
  set y := w k (q.1.2, q.2)
  have b1 : √p * L - ε ≤ ⟪y, q.1.1⟫ := by
    by_contra hh
    have hh := not_le.mp hh
    have yv := (abs_le.mp ((abs_real_inner_le_norm y q.1.1).trans_eq (by rw [a3.1, c4, one_mul]))).1
    have := C.risk_lt yv hh (by linarith)
    have e : bopt f p r κ = risk f (√p * L) := rfl
    linarith
  have b2 : L - 2 * ε / √p ≤ ⟪e, y⟫ := by
    have b := (abs_le.mp c1).2
    have : √p * (L - 2 * ε / √p) ≤ √p * ⟪e, y⟫ := by
      have e : √p * (L - 2 * ε / √p) = √p * L - 2 * ε := by field_simp
      rw [e, real_inner_comm]; linarith
    exact le_of_mul_le_mul_left this sp
  have b3 := abs_le.mp a2
  have b4 : 0 < ⟪e, y⟫ := by
    have := e2.trans_le (min_le_right _ _)
    linarith
  obtain ⟨-, -, g1⟩ := cwr_ok hκ q.1.2 a3 b4
  have hq : δ ≤ ‖y - W‖ := hq
  have g1 : ⟪e, y⟫ + ⟪e, W⟫ * ‖y - W‖ ^ 2 / 2 ≤ ⟪e, W⟫ := g1
  have b5 : L / 2 ≤ ⟪e, W⟫ := by linarith [b3.1]
  have b6 : δ ^ 2 ≤ ‖y - W‖ ^ 2 := pow_le_pow_left₀ hδ.le hq 2
  have b7 := mul_le_mul b5 b6 (sq_nonneg _) (by linarith)
  have := e2.trans_le (min_le_left _ _)
  linarith [b3.2]
/-- **Theorem 3, uniqueness, uniform prior.** If a rule computed from the sample and independent randomness meets the margin and attains the sharp error up to `o_p(1)`, it is `o_p(1)` away from the
normalized cone projection. Probabilities are averaged over the uniform direction. -/
theorem cone_uniq (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hδ : 0 < δ) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)) (mw : ∀ k, Measurable (w k))
    (hw : ∀ η > 0, Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | ¬ (Mgn κ (w k q) q.1 ∧ terr f v (w k q) ≤ bopt f p r κ + η)} ∂(sphU (Ed (d k)))) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | δ ≤ ‖w k q - cwr (U1 f) κ (d k) (n k) (uns q.1)‖} ∂(sphU (Ed (d k)))) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  have ml (k : ℕ) : Measurable fun q : (Fin (n k) → Unit × Ed (d k)) × ((Fin (n k) → Bool) × Ξ k) => (lbl (q.1, q.2.1), q.2.2) := by
    have := (lbl_meas (d := d k) (n := n k)).comp (by fun_prop : Measurable fun q : (Fin (n k) → Unit × Ed (d k)) × ((Fin (n k) → Bool) × Ξ k) => (q.1, q.2.1))
    exact this.prodMk (by fun_prop)
  have E := C.uniq_joint H hκ hk hδ hg (fun k => (Measure.pi fun _ : Fin (n k) => coin).prod (μ k)) (fun k q => w k (lbl (q.1, q.2.1), q.2.2)) (fun k => (mw k).comp (ml k)) (fun η hη => ?_)
  · refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) E
    refine Eq.trans ?_ (C.lab_avg (n := n k) (μ k) (C.off_meas (κ := κ) H (mw k) δ)).symm
    congr 1
    ext q
    change δ ≤ ‖w k (lbl (q.1.2, q.2.1), q.2.2) - cwr (U1 f) κ (d k) (n k) q.1.2‖ ↔ δ ≤ ‖w k (lbl (q.1.2, q.2.1), q.2.2) - cwr (U1 f) κ (d k) (n k) (uns (lbl (q.1.2, q.2.1)))‖
    rw [uns_lbl]
  · refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) (hw η hη)
    have hρ := sphU_sph (E := Ed (d k))
    have e := C.lab_avg (n := n k) (μ k) (C.mis_meas (κ := κ) (mw k) (bopt f p r κ + η))
    refine Eq.trans ?_ (e.trans ?_)
    · refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
      simp only
      congr 1
      ext q
      change ¬ (Mgn κ (w k q) q.1 ∧ terr f v (w k q) ≤ _) ↔ ¬ (Mgn κ (w k q) q.1 ∧ risk f ⟪w k q, v⟫ ≤ _)
      refine not_congr (and_congr_right fun h => ?_)
      rw [C.terr_eq hv h.1]
    · congr 1
      ext q
      change ¬ (Mgn κ (w k (lbl (q.1.2, q.2.1), q.2.2)) (lbl (q.1.2, q.2.1)) ∧ _) ↔ ¬ (feasible (rws q.1.2) κ (w k (lbl (q.1.2, q.2.1), q.2.2)) ∧ _)
      rw [mt_lbl]; rfl

/-- **Theorem 3, uniqueness at fixed directions** for equivariant rules. -/
theorem cone_uniq_fix (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hδ : 0 < δ) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)) (mw : ∀ k, Measurable (w k))
    (he : ∀ k, Eqr (μ k) (w k)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1)
    (hw : ∀ η > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | ¬ (Mgn κ (w k q) q.1 ∧ terr f (v k) (w k q) ≤ bopt f p r κ + η)}) atTop (𝓝 0)) :
    Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | δ ≤ ‖w k q - cwr (U1 f) κ (d k) (n k) (uns q.1)‖}) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) (C.cone_uniq H hκ hk hδ hn hd μ w mw fun η hη => ?_)
  · refine (C.lab_fix (n := n k) (μ k) (C.off_meas (κ := κ) H (mw k) δ) (fun O u z => ?_) (hv k)).symm
    refine eqr_ev (mw k) (he k) O z (A := {y | δ ≤ ‖y - cwr (U1 f) κ (d k) (n k) (uns (rtl O z))‖}) (B := {y | δ ≤ ‖y - cwr (U1 f) κ (d k) (n k) (uns z)‖}) (measurableSet_le measurable_const (by fun_prop)) fun y => ?_
    change δ ≤ ‖O y - cwr (U1 f) κ (d k) (n k) (uns (rtl O z))‖ ↔ δ ≤ ‖y - cwr (U1 f) κ (d k) (n k) (uns z)‖
    rw [uns_rot, cwr_rot hκ C.marg.chan.meas (fun _ x => C.nn x) O, ← map_sub, O.norm_map]
  · refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) (hw η hη)
    have hρ := sphU_sph (E := Ed (d k))
    set b := bopt f p r κ + η
    have eb {u : Ed (d k)} (hu : ‖u‖ = 1) : {q : (Fin (n k) → Ed (d k) × Bool) × Ξ k | ¬ (Mgn κ (w k q) q.1 ∧ terr f u (w k q) ≤ b)} = {q | (u, q) ∈ mis f κ b (w k)} := by
      ext q
      change ¬ (Mgn κ (w k q) q.1 ∧ terr f u (w k q) ≤ b) ↔ ¬ (Mgn κ (w k q) q.1 ∧ risk f ⟪w k q, u⟫ ≤ b)
      refine not_congr (and_congr_right fun h => ?_)
      rw [C.terr_eq hu h.1]
    beta_reduce
    rw [eb (hv k), C.lab_fix (n := n k) (μ k) (C.mis_meas (κ := κ) (mw k) b) (fun O u z => ?_) (hv k)]
    · refine lintegral_congr_ae (hρ.nm.mono fun u hu => ?_)
      simp only
      rw [eb hu]
    · refine eqr_ev (mw k) (he k) O z (A := {y | ¬ (Mgn κ y (rtl O z) ∧ risk f ⟪y, O u⟫ ≤ b)}) (B := {y | ¬ (Mgn κ y z ∧ risk f ⟪y, u⟫ ≤ b)}) (MeasurableSet.compl ?_) fun y => ?_
      · have a1 : MeasurableSet {y : Ed (d k) | ‖y‖ = 1} := measurableSet_eq_fun measurable_norm measurable_const
        have a2 : MeasurableSet {y : Ed (d k) | ∀ i, κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} := by
          have : {y : Ed (d k) | ∀ i, κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} = ⋂ i, {y | κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} := by ext; simp
          rw [this]
          exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
        have a3 : MeasurableSet {y : Ed (d k) | risk f ⟪y, O u⟫ ≤ b} := measurableSet_le (C.risk_cont.measurable.comp (by fun_prop)) measurable_const
        exact (a1.inter a2).inter a3
      · change ¬ (Mgn κ (O y) (rtl O z) ∧ risk f ⟪O y, O u⟫ ≤ b) ↔ ¬ (Mgn κ y z ∧ risk f ⟪y, u⟫ ≤ b)
        rw [mt_rot, O.inner_map_map]
end Cls
end Full
