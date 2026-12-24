import Full.Eg2
import Full.Lab3
/-! **The normalized cone projection attains the sharp error.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin
variable {f : ℝ → ℝ} {p r κ η δ : ℝ}

section
variable {S : Type} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] {π : Measure S} {h : S → ℝ → ℝ}
namespace Mx
variable (H : Mx π h r p)
include H

theorem cwr_meas (κ : ℝ) {d n : ℕ} [Nontrivial (Ed d)] : Measurable (cwr h κ d n) := by
  have a : Measurable fun x : Fin n → S × Ed d => cpr κ (rws x) (fitDir h d n x) := Measurable.comp (g := fun q : (Fin n → Ed d) × Ed d => cpr κ q.1 q.2) (f := fun x : Fin n → S × Ed d => (rws x, fitDir h d n x)) (cpr_meas κ) H.pair_meas
  unfold cwr; exact dr_meas.comp a

/-- The largest inner product with the fitted direction converges, and the projection attains it. -/
theorem cwr_ip (hν : Sc (zfl π h p)) (hκ : 0 ≤ κ) (hk : κ < kst (zfl π h p) r) (hδ : 0 < δ) : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2)
    fun k => {x | ¬ (feasible (rws x) κ (cwr h κ k.1 k.2 x) ∧ |⟪fitDir h k.1 k.2 x, cwr h κ k.1 k.2 x⟫ - ellE (tst (zfl π h p) r κ)| ≤ δ)} := by
  set L := ellE (tst (zfl π h p) r κ)
  have l0 : 0 < L := hν.l_pos hκ hk
  have E1 := H.no_better hν hκ hk hδ
  have E2 := H.rul_ok hν hκ hk (c := max 0 (L - δ)) (le_max_left _ _) (max_lt l0 (by linarith))
  refine (E1.union E2).mono (Eventually.of_forall fun k x hx => ?_)
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.mp hc
  obtain ⟨a1, a2, a3⟩ := not_not.mp c2
  have a3 : max 0 (L - δ) < ⟪fitDir h k.1 k.2 x, rul h κ (max 0 (L - δ)) k.1 k.2 x⟫ := by rw [real_inner_comm]; exact a3
  obtain ⟨b1, b2, b3⟩ := cwr_ok hκ x (w := rul h κ (max 0 (L - δ)) k.1 k.2 x) ⟨a1, fun i => (a2 i).le⟩ ((le_max_left _ _).trans_lt a3)
  refine hx ⟨b1, abs_le.mpr ⟨?_, ?_⟩⟩
  · have m2 := le_max_right 0 (L - δ)
    have n0 := mul_nonneg b2.le (sq_nonneg ‖rul h κ (max 0 (L - δ)) k.1 k.2 x - cwr h κ k.1 k.2 x‖)
    linarith
  · by_contra hh
    refine c1 ⟨_, b1.1, b1.2, ?_⟩
    rw [real_inner_comm]; linarith [not_le.mp hh]
end Mx
end

namespace Cls
variable (C : Cls f)
include C

theorem cwr_joint (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2)
      fun k => {q | ¬ (‖cwr (U1 f) κ k.1 k.2 q.2‖ = 1 ∧ (∀ i, κ ≤ ⟪rws q.2 i, cwr (U1 f) κ k.1 k.2 q.2⟫) ∧ |risk f ⟪cwr (U1 f) κ k.1 k.2 q.2, q.1⟫ - bopt f p r κ| < η)} := by
  classical
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ)
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (C.risk_cont.continuousAt (x := √p * L)) η hη
  have E1 : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (feasible (rws q.2) κ (cwr (U1 f) κ k.1 k.2 q.2) ∧ |⟪fitDir (U1 f) k.1 k.2 q.2, cwr (U1 f) κ k.1 k.2 q.2⟫ - L| ≤ δ / 4)} :=
    (H.cwr_ip hν hκ hk (show 0 < δ / 4 by positivity)).map (fun k => measurable_snd) fun k => rfl
  have E2 := H.pred tendsto_id (fun _ => (Measure.dirac () : Measure Unit)) (fun k q => if Nontrivial (Ed k.1) then cwr (U1 f) κ k.1 k.2 q.1 else 0) (fun k => by
    split_ifs with hh
    · exact (H.cwr_meas κ).comp measurable_fst
    · exact measurable_const) (show 0 < δ / 4 by positivity)
  have mp (k : ℕ × ℕ) : MeasurePreserving (fun q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) => (q, ())) (smp dU (U1 f) k.1 k.2) ((smp dU (U1 f) k.1 k.2).prod (Measure.dirac ())) := by
    have := smp_prob H.m.chan k.1 k.2
    exact ⟨by fun_prop, (Measure.prod_dirac ()).symm⟩
  have E3 := E2.map (fun k => (mp k).measurable) fun k => (mp k).map_eq
  refine (E1.union E3).mono (H.nontriv.mono fun k hn q hq => ?_)
  by_contra hh
  obtain ⟨a, a4⟩ := not_or.mp hh
  obtain ⟨⟨a1, a2⟩, a3⟩ := not_not.mp a
  refine hq ⟨a1, a2, ?_⟩
  have a4 : ¬ (‖(if Nontrivial (Ed k.1) then cwr (U1 f) κ k.1 k.2 q.2 else 0)‖ = 1 ∧ δ / 4 < |⟪(if Nontrivial (Ed k.1) then cwr (U1 f) κ k.1 k.2 q.2 else 0), q.1⟫ -
    √p * ⟪(if Nontrivial (Ed k.1) then cwr (U1 f) κ k.1 k.2 q.2 else 0), fitDir (U1 f) k.1 k.2 q.2⟫|) := a4
  rw [if_pos hn] at a4
  have a4 := not_lt.mp fun hh => a4 ⟨a1, hh⟩
  rw [real_inner_comm] at a3
  have := hδ (x := ⟪cwr (U1 f) κ k.1 k.2 q.2, q.1⟫) (by
    rw [Real.dist_eq]
    have e : ⟪cwr (U1 f) κ k.1 k.2 q.2, q.1⟫ - √p * L = (⟪cwr (U1 f) κ k.1 k.2 q.2, q.1⟫ - √p * ⟪cwr (U1 f) κ k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫) +
      √p * (⟪cwr (U1 f) κ k.1 k.2 q.2, fitDir (U1 f) k.1 k.2 q.2⟫ - L) := by ring
    rw [e]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos sp]
    have := mul_le_mul s1 a3 (abs_nonneg _) zero_le_one
    linarith)
  rwa [Real.dist_eq] at this

/-- **Theorem 3, attainment by the cone projection**, at every fixed direction. -/
theorem cone_att (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ¬ (Mgn κ (cwr (U1 f) κ (d k) (n k) (uns z)) z ∧ |terr f (v k) (cwr (U1 f) κ (d k) (n k) (uns z)) - bopt f p r κ| < η)}) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) ((C.cwr_joint H hκ hk hη).comp hg)
  set R := cwr (U1 f) κ (d k) (n k)
  set A : Set (Ed (d k) × (Fin (n k) → Unit × Ed (d k))) := {q | ¬ (‖R q.2‖ = 1 ∧ (∀ i, κ ≤ ⟪rws q.2 i, R q.2⟫) ∧ |risk f ⟪R q.2, q.1⟫ - bopt f p r κ| < η)} with hA
  have mR : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => R q.2 := (H.cwr_meas κ).comp measurable_snd
  have mA : MeasurableSet A := by
    refine MeasurableSet.compl ?_
    have a1 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ‖R q.2‖ = 1} := measurableSet_eq_fun mR.norm measurable_const
    have a2 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ∀ i, κ ≤ ⟪rws q.2 i, R q.2⟫} := by
      have : {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ∀ i, κ ≤ ⟪rws q.2 i, R q.2⟫} = ⋂ i, {q | κ ≤ ⟪rws q.2 i, R q.2⟫} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun i => measurableSet_le measurable_const (Measurable.inner ?_ mR)
      unfold rws; fun_prop
    have a3 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | |risk f ⟪R q.2, q.1⟫ - bopt f p r κ| < η} := by
      have : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => risk f ⟪R q.2, q.1⟫ := C.risk_cont.measurable.comp (mR.inner measurable_fst)
      exact measurableSet_lt (this.sub_const _).abs measurable_const
    exact a1.inter (a2.inter a3)
  have e := C.fix_lab mA (fun O u x => ?_) (hv k)
  · refine e.symm.trans (congrArg _ ?_)
    ext z
    change ¬ (‖R (uns z)‖ = 1 ∧ (∀ i, κ ≤ ⟪rws (uns z) i, R (uns z)⟫) ∧ _) ↔ ¬ (Mgn κ (R (uns z)) z ∧ _)
    rw [mt_uns, and_assoc]
    refine not_congr (and_congr_right fun h => ?_)
    rw [C.terr_eq (hv k) h]
  · have eR : R (rts O x) = O (R x) := cwr_rot hκ C.marg.chan.meas (fun _ x => C.nn x) O x
    simp only [hA, Set.mem_ofPred_eq, eR, O.norm_map, O.inner_map_map]
    have er (i : Fin (n k)) : rws (rts O x) i = O (rws x i) := rfl
    simp only [er, O.inner_map_map]
end Cls
end Full
