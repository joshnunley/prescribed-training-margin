import Full.Un13
/-! **The adaptive rule attains the sharp error** for every distribution. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n m : ℕ} {r p η δ κ b : ℝ}
theorem mxw_meas (κ : ℝ) (d n : ℕ) : Measurable fun x : Fin n → Ed d => mxd κ x (est d n x) := by
  have := Measurable.comp (g := fun q : (Fin n → Ed d) × Ed d => mxd κ q.1 q.2) (mxd_meas κ d n) (measurable_id.prodMk (est_meas d n))
  exact this

namespace Cls
variable (C : Cls f)
include C

/-- From the uniform direction and signed rows to a fixed direction and labelled rows. -/
theorem fix_rule {R : (Fin n → Ed d) → Ed d} (mR : Measurable R) (eR : ∀ (O : Ed d ≃ₗᵢ[ℝ] Ed d) x, R (fun i => O (x i)) = O (R x)) [Nontrivial (Ed d)] {v : Ed d} (hv : ‖v‖ = 1) :
    smd f n v {z | ¬ (‖R (rws (uns z))‖ = 1 ∧ (∀ i, κ < sgy (z i).2 * ⟪(z i).1, R (rws (uns z))⟫) ∧ |terr f v (R (rws (uns z))) - b| < η)} =
      smp dU (U1 f) d n {q | ¬ (‖R (rws q.2)‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, R (rws q.2)⟫) ∧ |risk f ⟪R (rws q.2), q.1⟫ - b| < η)} := by
  set A : Set (Ed d × (Fin n → Unit × Ed d)) := {q | ¬ (‖R (rws q.2)‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, R (rws q.2)⟫) ∧ |risk f ⟪R (rws q.2), q.1⟫ - b| < η)} with hA
  have mR : Measurable fun q : Ed d × (Fin n → Unit × Ed d) => R (rws q.2) := mR.comp (rws_meas.comp measurable_snd)
  have mA : MeasurableSet A := by
    refine MeasurableSet.compl ?_
    have a1 : MeasurableSet {q : Ed d × (Fin n → Unit × Ed d) | ‖R (rws q.2)‖ = 1} := measurableSet_eq_fun mR.norm measurable_const
    have a2 : MeasurableSet {q : Ed d × (Fin n → Unit × Ed d) | ∀ i, κ < ⟪rws q.2 i, R (rws q.2)⟫} := by
      have : {q : Ed d × (Fin n → Unit × Ed d) | ∀ i, κ < ⟪rws q.2 i, R (rws q.2)⟫} = ⋂ i, {q | κ < ⟪rws q.2 i, R (rws q.2)⟫} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun i => measurableSet_lt measurable_const (Measurable.inner ?_ mR)
      unfold rws; fun_prop
    have a3 : MeasurableSet {q : Ed d × (Fin n → Unit × Ed d) | |risk f ⟪R (rws q.2), q.1⟫ - b| < η} := by
      have : Measurable fun q : Ed d × (Fin n → Unit × Ed d) => risk f ⟪R (rws q.2), q.1⟫ := C.risk_cont.measurable.comp (mR.inner measurable_fst)
      exact measurableSet_lt (this.sub_const _).abs measurable_const
    exact a1.inter (a2.inter a3)
  have e := C.fix_lab mA (fun O u x => ?_) hv
  · refine Eq.trans (congrArg _ ?_) e
    ext z
    refine not_congr (and_congr_right fun h => ?_)
    simp only
    rw [C.terr_eq hv h]
    simp only [rws_uns]
  · have er : rws (rts O x) = fun i => O (rws x i) := rfl
    simp only [hA, Set.mem_ofPred_eq, er, eR, O.norm_map, O.inner_map_map]

/-- From the uniform direction and signed rows to a fixed direction and labelled rows, without a margin. -/
theorem fix_free {R : (Fin n → Ed d) → Ed d} (mR : Measurable R) (eR : ∀ (O : Ed d ≃ₗᵢ[ℝ] Ed d) x, R (fun i => O (x i)) = O (R x)) [Nontrivial (Ed d)] {v : Ed d} (hv : ‖v‖ = 1) :
    smd f n v {z | ¬ (‖R (rws (uns z))‖ = 1 ∧ |terr f v (R (rws (uns z))) - b| < η)} =
      smp dU (U1 f) d n {q | ¬ (‖R (rws q.2)‖ = 1 ∧ |risk f ⟪R (rws q.2), q.1⟫ - b| < η)} := by
  set A : Set (Ed d × (Fin n → Unit × Ed d)) := {q | ¬ (‖R (rws q.2)‖ = 1 ∧ |risk f ⟪R (rws q.2), q.1⟫ - b| < η)} with hA
  have mR : Measurable fun q : Ed d × (Fin n → Unit × Ed d) => R (rws q.2) := mR.comp (rws_meas.comp measurable_snd)
  have mA : MeasurableSet A := by
    refine MeasurableSet.compl ?_
    have a1 : MeasurableSet {q : Ed d × (Fin n → Unit × Ed d) | ‖R (rws q.2)‖ = 1} := measurableSet_eq_fun mR.norm measurable_const
    have a3 : MeasurableSet {q : Ed d × (Fin n → Unit × Ed d) | |risk f ⟪R (rws q.2), q.1⟫ - b| < η} := by
      have : Measurable fun q : Ed d × (Fin n → Unit × Ed d) => risk f ⟪R (rws q.2), q.1⟫ := C.risk_cont.measurable.comp (mR.inner measurable_fst)
      exact measurableSet_lt (this.sub_const _).abs measurable_const
    exact a1.inter a3
  have e := C.fix_lab mA (fun O u x => ?_) hv
  · refine Eq.trans (congrArg _ ?_) e
    ext z
    refine not_congr (and_congr_right fun h => ?_)
    simp only
    rw [C.terr_eq hv h]
  · have er : rws (rts O x) = fun i => O (rws x i) := rfl
    simp only [hA, Set.mem_ofPred_eq, er, eR, O.norm_map, O.inner_map_map]

/-- **Alignment of the adaptive rule** with the fitted direction. -/
theorem ada_dir (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hδ : 0 < δ) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖mxd κ (rws q.2) (est k.1 k.2 (rws q.2))‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, mxd κ (rws q.2) (est k.1 k.2 (rws q.2))⟫) ∧
      |⟪mxd κ (rws q.2) (est k.1 k.2 (rws q.2)), fitDir (U1 f) k.1 k.2 q.2⟫ - ellE (tst (zfl dU (U1 f) p) r κ)| ≤ δ)} := by
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ)
  have L0 : 0 < L := hν.l_pos hκ hk
  set a := min (δ / 5) (L / 3) with ha
  have a0 : 0 < a := lt_min (by positivity) (by positivity)
  have a1 : a ≤ δ / 5 := min_le_left _ _
  have a2 : a ≤ L / 3 := min_le_right _ _
  obtain ⟨c, hc⟩ := H.rules hν hκ hk
  have E1 := (hc a a0).map (ν := fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) (fun k => measurable_snd) fun k => rfl
  have E2 := (H.no_better hν hκ hk a0).map (ν := fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) (fun k => measurable_snd) fun k => rfl
  have E3 := C.est_near H a0
  have rows : Tendsto (fun q : ℕ × ℕ => q.2) (Rg r) atTop := tendsto_natCast_atTop_iff.mp Rg.rows
  have small : ∀ᶠ k : ℕ × ℕ in Rg r, 1 / ((k.2 : ℝ) + 1) < a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp rows |>.eventually (gt_mem_nhds a0)
  refine ((E1.union E2).union E3).mono (small.mono fun k hs q hq => ?_)
  by_contra hh
  obtain ⟨hh, h3⟩ := not_or.mp hh
  obtain ⟨h1, h2⟩ := not_or.mp hh
  obtain ⟨b1, b2, b3⟩ := not_not.mp h1
  obtain ⟨c1, c2, c3⟩ := not_not.mp h3
  set w := rul (U1 f) κ (c k) k.1 k.2 q.2
  set e := est k.1 k.2 (rws q.2)
  set g := fitDir (U1 f) k.1 k.2 q.2
  have near (y : Ed k.1) (hy : ‖y‖ = 1) : |⟪y, e⟫ - ⟪y, g⟫| ≤ a := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hy, one_mul]; exact c3
  have d1 := (abs_le.mp (near w b1)).1
  have b3 := (abs_le.mp b3).1
  obtain ⟨m1, m2, m3⟩ := mxd_ok (X := rws q.2) (e := e) (w := w) (c := L - 3 * a) hκ b1 c1.le b2 (by linarith) (by linarith)
  have d2 := (abs_le.mp (near _ m1)).2
  refine hq ⟨m1, m2, abs_le.mpr ⟨by linarith, ?_⟩⟩
  by_contra! hh
  exact h2 ⟨_, m1, fun i => (m2 i).le, by linarith⟩

/-- **From the alignment to the test error**, for any rule. -/
theorem dir_err (H : Mx dU (U1 f) r p) {L : ℝ} (w : ∀ k : ℕ × ℕ, (Fin k.2 → Unit × Ed k.1) → Ed k.1) (mw : ∀ k, Measurable (w k)) (P : ∀ k : ℕ × ℕ, (Fin k.2 → Unit × Ed k.1) → Prop)
    (hw : ∀ δ > 0, Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖w k q.2‖ = 1 ∧ P k q.2 ∧ |⟪w k q.2, fitDir (U1 f) k.1 k.2 q.2⟫ - L| ≤ δ)}) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖w k q.2‖ = 1 ∧ P k q.2 ∧ |risk f ⟪w k q.2, q.1⟫ - risk f (√p * L)| < η)} := by
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p * L)) η hη
  refine ((hw (δ / 4) (by positivity)).union (C.pred0 H w mw (show 0 < δ / 4 by positivity))).mono (Eventually.of_forall fun k q hq => ?_)
  by_contra hh
  obtain ⟨h1, h2⟩ := not_or.mp hh
  obtain ⟨a1, a2, a3⟩ := not_not.mp h1
  have a4 := not_lt.mp fun hh => h2 ⟨a1, hh⟩
  refine hq ⟨a1, a2, ?_⟩
  have := hδ (x := ⟪w k q.2, q.1⟫) (by
    rw [Real.dist_eq]
    have e : ⟪w k q.2, q.1⟫ - √p * L = (⟪w k q.2, q.1⟫ - √p * ⟪w k q.2, fitDir (U1 f) k.1 k.2 q.2⟫) + √p * (⟪w k q.2, fitDir (U1 f) k.1 k.2 q.2⟫ - L) := by ring
    rw [e]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos sp]
    have := mul_le_mul s1 a3 (abs_nonneg _) zero_le_one
    linarith)
  rwa [Real.dist_eq] at this

/-- **The adaptive rule attains the sharp error.** -/
theorem ada_att (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖mxd κ (rws q.2) (est k.1 k.2 (rws q.2))‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, mxd κ (rws q.2) (est k.1 k.2 (rws q.2))⟫) ∧
      |risk f ⟪mxd κ (rws q.2) (est k.1 k.2 (rws q.2)), q.1⟫ - bopt f p r κ| < η)} := by
  have mw (k : ℕ × ℕ) : Measurable fun x : Fin k.2 → Unit × Ed k.1 => mxd κ (rws x) (est k.1 k.2 (rws x)) := by
    have := Measurable.comp (g := fun x : Fin k.2 → Ed k.1 => mxd κ x (est k.1 k.2 x)) (mxw_meas κ k.1 k.2) (rws_meas (S := Unit))
    exact this
  exact C.dir_err H (fun k x => mxd κ (rws x) (est k.1 k.2 (rws x))) mw (fun k x => ∀ i, κ < ⟪rws x i, mxd κ (rws x) (est k.1 k.2 (rws x))⟫) (fun δ hδ => C.ada_dir H hκ hk hδ) hη

/-- **The estimate itself attains the optimal error without a margin.** -/
theorem est_att (H : Mx dU (U1 f) r p) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖est k.1 k.2 (rws q.2)‖ = 1 ∧ True ∧ |risk f ⟪est k.1 k.2 (rws q.2), q.1⟫ - risk f (√p * 1)| < η)} := by
  have mw (k : ℕ × ℕ) : Measurable fun x : Fin k.2 → Unit × Ed k.1 => est k.1 k.2 (rws x) := by
    have := Measurable.comp (g := est k.1 k.2) (est_meas k.1 k.2) (rws_meas (S := Unit))
    exact this
  refine C.dir_err H (fun k x => est k.1 k.2 (rws x)) mw (fun _ _ => True) (fun δ hδ => ?_) hη
  refine (C.est_near H hδ).mono (Eventually.of_forall fun k q hq hh => hq ?_)
  obtain ⟨a1, a2, a3⟩ := hh
  refine ⟨a1, trivial, ?_⟩
  have e : ⟪est k.1 k.2 (rws q.2), fitDir (U1 f) k.1 k.2 q.2⟫ - 1 = ⟪est k.1 k.2 (rws q.2), fitDir (U1 f) k.1 k.2 q.2 - est k.1 k.2 (rws q.2)⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, a1, one_pow]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [a1, one_mul, norm_sub_rev]; exact a3
end Cls
end Full
