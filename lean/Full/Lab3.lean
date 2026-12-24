import Full.Lab2
import Full.Geo4
/-! **Theorem 2 for labelled samples**: fixed directions, attaining rules, infeasible margins and the largest margin. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

/-- A randomized rule is equivariant when rotating the data rotates the law of its output. -/
def Eqr {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) (w : (Fin n → Ed d × Bool) × Ξ → Ed d) : Prop :=
  ∀ (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, μ.map (fun ξ => w (rtl O z, ξ)) = μ.map (fun ξ => O (w (z, ξ)))

/-- **Largest normalized margin** of a linear classifier on the sample. -/
def mrg (z : Fin n → Ed d × Bool) : ℝ := sSup {m : ℝ | ∃ w, Mgn m w z}

theorem mrg_le {m : ℝ} (hn : 0 < n) {z : Fin n → Ed d × Bool} {w : Ed d} (h : Mgn m w z) : m ≤ mrg z := by
  refine le_csSup ⟨‖(z ⟨0, hn⟩).1‖, ?_⟩ ⟨w, h⟩
  rintro m' ⟨w', a, b⟩
  refine (b ⟨0, hn⟩).trans ((le_abs_self _).trans ?_)
  have s : |sgy (z ⟨0, hn⟩).2| = 1 := by cases (z ⟨0, hn⟩).2 <;> simp [sgy]
  rw [abs_mul, s, one_mul]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [a, mul_one])

theorem mrg_lt {m : ℝ} [Nontrivial (Ed d)] {z : Fin n → Ed d × Bool} (h : m < mrg z) : ∃ w, Mgn m w z := by
  have ne : {m : ℝ | ∃ w, Mgn m w z}.Nonempty := by
    obtain ⟨e, he⟩ := exists_norm_eq (Ed d) zero_le_one
    refine ⟨-∑ i, |sgy (z i).2 * ⟪(z i).1, e⟫|, e, he, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => |sgy (z i).2 * ⟪(z i).1, e⟫|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (sgy (z i).2 * ⟪(z i).1, e⟫)
    linarith
  obtain ⟨m', ⟨w, a, b⟩, hm⟩ := exists_lt_of_lt_csSup ne h
  exact ⟨w, a, fun i => hm.le.trans (b i)⟩

namespace Cls
variable (C : Cls f)
include C

theorem bad_terr {Ξ : Type} (w : (Fin n → Ed d × Bool) × Ξ → Ed d) (b : ℝ) {v : Ed d} (hv : ‖v‖ = 1) : {q : (Fin n → Ed d × Bool) × Ξ | Mgn κ (w q) q.1 ∧ terr f v (w q) < b} = {q | (v, q) ∈ bad f κ b w} := by
  ext q
  change _ ↔ (Mgn κ (w q) q.1 ∧ risk f ⟪w q, v⟫ < b)
  exact and_congr_right fun h => by rw [C.terr_eq hv h.1]

/-- **Theorem 2, lower bound at fixed directions** for equivariant rules. -/
theorem low_fix (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)) (mw : ∀ k, Measurable (w k))
    (he : ∀ k, Eqr (μ k) (w k)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | Mgn κ (w k q) q.1 ∧ terr f (v k) (w k q) < bopt f p r κ - η}) atTop (𝓝 0) := by
  refine Tendsto.congr' (((Rg.seq hn hd).eventually H.nontriv).mono fun k hk => ?_) (C.low_avg H hκ hk hη hn hd μ w mw)
  have hρ := sphU_sph (E := Ed (d k))
  set b := bopt f p r κ - η
  have e := C.lab_fix (n := n k) (μ k) (C.bad_meas (κ := κ) (mw k) b) (fun O u z => ?_) (hv k)
  · beta_reduce
    rw [C.bad_terr (w k) b (hv k), e]
    refine lintegral_congr_ae (hρ.nm.mono fun u hu => ?_)
    simp only
    rw [C.bad_terr (w k) b hu]
  · have m1 : Measurable fun ξ => w k (rtl O z, ξ) := (mw k).comp measurable_prodMk_left
    have m2 : Measurable fun ξ => O (w k (z, ξ)) := O.continuous.measurable.comp ((mw k).comp measurable_prodMk_left)
    have mT : MeasurableSet {y : Ed (d k) | Mgn κ y (rtl O z) ∧ risk f ⟪y, O u⟫ < b} := by
      have a1 : MeasurableSet {y : Ed (d k) | ‖y‖ = 1} := measurableSet_eq_fun measurable_norm measurable_const
      have a2 : MeasurableSet {y : Ed (d k) | ∀ i, κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} := by
        have : {y : Ed (d k) | ∀ i, κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} = ⋂ i, {y | κ ≤ sgy (rtl O z i).2 * ⟪(rtl O z i).1, y⟫} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
      have a3 : MeasurableSet {y : Ed (d k) | risk f ⟪y, O u⟫ < b} := measurableSet_lt (C.risk_cont.measurable.comp (by fun_prop)) measurable_const
      exact (a1.inter a2).inter a3
    have e := congrArg (fun m => m {y : Ed (d k) | Mgn κ y (rtl O z) ∧ risk f ⟪y, O u⟫ < b}) (he k O z)
    rw [Measure.map_apply m1 mT, Measure.map_apply m2 mT] at e
    refine e.trans (congrArg (μ k) ?_)
    ext ξ
    change (Mgn κ (O (w k (z, ξ))) (rtl O z) ∧ risk f ⟪O (w k (z, ξ)), O u⟫ < b) ↔ (Mgn κ (w k (z, ξ)) z ∧ risk f ⟪w k (z, ξ), u⟫ < b)
    rw [mt_rot, O.inner_map_map]

/-- **Theorem 2, attainment.** There are equivariant rules that meet the margin `κ` strictly and whose test error tends to the sharp value, at every fixed direction. -/
theorem att (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) : ∃ W : ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d, (∀ d n, Measurable (W d n)) ∧
    (∀ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, W d n (rtl O z) = O (W d n z)) ∧
    ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0,
      Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖W (d k) (n k) z‖ = 1 ∧ (∀ i, κ < sgy (z i).2 * ⟪(z i).1, W (d k) (n k) z⟫) ∧ |terr f (v k) (W (d k) (n k) z) - bopt f p r κ| < η)}) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := C.err_att H hκ hk
  have mW (d n : ℕ) : Measurable (rul (U1 f) κ (c (d, n)) d n) := by
    rcases subsingleton_or_nontrivial (Ed d) with h | h
    · exact measurable_of_subsingleton_codomain _
    · exact H.rul_meas κ _
  refine ⟨fun d n z => rul (U1 f) κ (c (d, n)) d n (uns z), fun d n => (mW d n).comp uns_meas, fun d n O z => ?_, fun n d hn hd v hv η hη => ?_⟩
  · beta_reduce
    rw [uns_rot]; exact rul_rot C.marg.chan.meas (fun _ x => C.nn x) O _
  · have hg := Rg.seq hn hd
    refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) ((hc η hη).comp hg)
    set R := rul (U1 f) κ (c (d k, n k)) (d k) (n k)
    set A : Set (Ed (d k) × (Fin (n k) → Unit × Ed (d k))) := {q | ¬ (‖R q.2‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, R q.2⟫) ∧ |risk f ⟪R q.2, q.1⟫ - bopt f p r κ| < η)} with hA
    have mR : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => R q.2 := (mW _ _).comp measurable_snd
    have mA : MeasurableSet A := by
      refine MeasurableSet.compl ?_
      have a1 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ‖R q.2‖ = 1} := measurableSet_eq_fun mR.norm measurable_const
      have a2 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ∀ i, κ < ⟪rws q.2 i, R q.2⟫} := by
        have : {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | ∀ i, κ < ⟪rws q.2 i, R q.2⟫} = ⋂ i, {q | κ < ⟪rws q.2 i, R q.2⟫} := by ext; simp
        rw [this]
        refine MeasurableSet.iInter fun i => measurableSet_lt measurable_const (Measurable.inner ?_ mR)
        unfold rws; fun_prop
      have a3 : MeasurableSet {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | |risk f ⟪R q.2, q.1⟫ - bopt f p r κ| < η} := by
        have : Measurable fun q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) => risk f ⟪R q.2, q.1⟫ := C.risk_cont.measurable.comp (mR.inner measurable_fst)
        exact measurableSet_lt (this.sub_const _).abs measurable_const
      exact a1.inter (a2.inter a3)
    have e := C.fix_lab mA (fun O u x => ?_) (hv k)
    · refine e.symm.trans (congrArg _ ?_)
      ext z
      refine not_congr (and_congr_right fun h => ?_)
      simp only
      rw [C.terr_eq (hv k) h]
      simp only [rws_uns]; rfl
    · have eR : R (rts O x) = O (R x) := rul_rot C.marg.chan.meas (fun _ x => C.nn x) O x
      simp only [hA, Set.mem_ofPred_eq, eR, O.norm_map, O.inner_map_map]
      have er (i : Fin (n k)) : rws (rts O x) i = O (rws x i) := rfl
      simp only [er, O.inner_map_map]
end Cls
end Full
