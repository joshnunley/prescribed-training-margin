import Full.Lab1
import Full.Conc
/-! **The test error of a linear classifier** and the lower bound of Theorem 2 for labelled samples. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

/-- **Test error**: probability that a fresh labelled observation `(U, Y)` has `Y ⟪U, w⟫ ≤ 0`. -/
def terr (f : ℝ → ℝ) (v w : Ed d) : ℝ := (obv f v).real {q | sgy q.2 * ⟪q.1, w⟫ ≤ 0}

/-- The unit vector `w` classifies the sample with normalized margin at least `κ`. -/
def Mgn (κ : ℝ) (w : Ed d) (z : Fin n → Ed d × Bool) : Prop := ‖w‖ = 1 ∧ ∀ i, κ ≤ sgy (z i).2 * ⟪(z i).1, w⟫

/-- **The sharp test error** `R(√p l(t_κ))` at margin `κ`. -/
def bopt (f : ℝ → ℝ) (p r κ : ℝ) : ℝ := risk f (√p * ellE (tst (zfl dU (U1 f) p) r κ))

theorem mt_lbl (w : Ed d) (x : Fin n → Unit × Ed d) (y : Fin n → Bool) : Mgn κ w (lbl (x, y)) ↔ ‖w‖ = 1 ∧ ∀ i, κ ≤ ⟪rws x i, w⟫ := by
  have e (i : Fin n) : sgy (lbl (x, y) i).2 * ⟪(lbl (x, y) i).1, w⟫ = ⟪rws x i, w⟫ := by rw [← rws_uns, uns_lbl]
  unfold Mgn; simp only [e]

theorem mt_uns (w : Ed d) (z : Fin n → Ed d × Bool) : Mgn κ w z ↔ ‖w‖ = 1 ∧ ∀ i, κ ≤ ⟪rws (uns z) i, w⟫ := by unfold Mgn; simp only [rws_uns]

theorem mt_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (w : Ed d) (z : Fin n → Ed d × Bool) : Mgn κ (O w) (rtl O z) ↔ Mgn κ w z := by
  unfold Mgn rtl; simp only [O.norm_map, O.inner_map_map]

/-- Law of an inner product with a standard Gaussian vector. -/
theorem ip_law (a : Ed d) {s : ℝ} (hs : ‖a‖ ^ 2 = s ^ 2) : (stdGaussian (Ed d)).map (fun z => ⟪z, a⟫) = g1.map fun x => s * x := by
  have e : (fun z : Ed d => ⟪z, a⟫) = innerSL ℝ a := funext fun z => by rw [innerSL_apply_apply, real_inner_comm]
  have e2 : (g1.map fun x => s * x) = gaussianReal 0 (.mk (s ^ 2) (sq_nonneg _)) := by
    rw [g1, gaussianReal_map_const_mul, mul_zero, mul_one]
  rw [e, Conc.map_dual_stdGaussian, e2, innerSL_apply_norm, hs]
  congr 1
  exact Real.toNNReal_of_nonneg (sq_nonneg _)

namespace Cls
variable (C : Cls f)
include C

/-- **The test error depends only on the inner product with the true direction.** -/
theorem terr_eq {v w : Ed d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : terr f v w = risk f ⟪w, v⟫ := by
  have := C.mlw_prob
  have ms := sgy_meas
  set c := ⟪w, v⟫ with hc
  set a := w - c • v
  have ha : ‖a‖ ^ 2 = √(1 - c ^ 2) ^ 2 := by
    have b := abs_le.mp ((abs_real_inner_le_norm w v).trans_eq (by rw [hv, hw, one_mul]))
    rw [Real.sq_sqrt (by nlinarith), norm_sub_sq_real, norm_smul, hv, hw, inner_smul_right, ← hc, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have m1 : MeasurableSet {q : Ed d × Bool | sgy q.2 * ⟪q.1, w⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have m2 : MeasurableSet {q : ℝ × Ed d | c * q.1 + ⟪q.2, a⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have m3 : MeasurableSet {q : ℝ × ℝ | c * q.1 + q.2 ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  unfold terr risk
  rw [measureReal_def, measureReal_def]
  congr 1
  rw [obv, Measure.map_apply (by fun_prop) m1]
  have e1 : (fun q : (ℝ × Ed d) × Bool => (sgy q.2 • (q.1.1 • v + (q.1.2 - ⟪q.1.2, v⟫ • v)), q.2)) ⁻¹' {q : Ed d × Bool | sgy q.2 * ⟪q.1, w⟫ ≤ 0} = Prod.fst ⁻¹' {q : ℝ × Ed d | c * q.1 + ⟪q.2, a⟫ ≤ 0} := by
    ext q
    have : sgy q.2 * ⟪sgy q.2 • (q.1.1 • v + (q.1.2 - ⟪q.1.2, v⟫ • v)), w⟫ = c * q.1.1 + ⟪q.1.2, a⟫ := by
      rw [real_inner_smul_left, ← mul_assoc, sgy_mul, one_mul, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_smul_right, real_inner_comm w v, ← hc]; ring
    change sgy q.2 * ⟪sgy q.2 • (q.1.1 • v + (q.1.2 - ⟪q.1.2, v⟫ • v)), w⟫ ≤ 0 ↔ c * q.1.1 + ⟪q.1.2, a⟫ ≤ 0
    rw [this]
  rw [e1, (measurePreserving_fst (μ := (mlw f).prod (stdGaussian (Ed d))) (ν := coin)).measure_preimage m2.nullMeasurableSet]
  have p1 : MeasurePreserving (fun z : Ed d => ⟪z, a⟫) (stdGaussian (Ed d)) (g1.map fun x => √(1 - c ^ 2) * x) := ⟨by fun_prop, ip_law a ha⟩
  have p2 : MeasurePreserving (fun x : ℝ => √(1 - c ^ 2) * x) g1 (g1.map fun x => √(1 - c ^ 2) * x) := ⟨by fun_prop, rfl⟩
  have : IsProbabilityMeasure (g1.map fun x => √(1 - c ^ 2) * x) := Measure.isProbabilityMeasure_map (by fun_prop)
  have q1 := ((MeasurePreserving.id (mlw f)).prod p1).measure_preimage m3.nullMeasurableSet
  have q2 := ((MeasurePreserving.id (mlw f)).prod p2).measure_preimage m3.nullMeasurableSet
  exact q1.trans q2.symm

theorem terr_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) {v w : Ed d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : terr f (O v) (O w) = terr f v w := by
  rw [C.terr_eq hv hw, C.terr_eq (by rw [O.norm_map, hv]) (by rw [O.norm_map, hw]), O.inner_map_map]

omit C in
/-- Bad events of the lower bound. -/
def bad (f : ℝ → ℝ) (κ b : ℝ) {Ξ : Type} (w : (Fin n → Ed d × Bool) × Ξ → Ed d) : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ)) := {q | Mgn κ (w q.2) q.2.1 ∧ risk f ⟪w q.2, q.1⟫ < b}

theorem bad_meas {Ξ : Type} [MeasurableSpace Ξ] {w : (Fin n → Ed d × Bool) × Ξ → Ed d} (mw : Measurable w) (b : ℝ) : MeasurableSet (bad f κ b w) := by
  have ms := sgy_meas
  have m : Measurable fun q : Ed d × ((Fin n → Ed d × Bool) × Ξ) => w q.2 := mw.comp measurable_snd
  have a1 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ‖w q.2‖ = 1} := measurableSet_eq_fun m.norm measurable_const
  have a2 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ∀ i, κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} := by
    have : {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | ∀ i, κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} = ⋂ i, {q | κ ≤ sgy (q.2.1 i).2 * ⟪(q.2.1 i).1, w q.2⟫} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  have a3 : MeasurableSet {q : Ed d × ((Fin n → Ed d × Bool) × Ξ) | risk f ⟪w q.2, q.1⟫ < b} := measurableSet_lt (C.risk_cont.measurable.comp (by fun_prop)) measurable_const
  exact (a1.inter a2).inter a3

/-- **Theorem 2, lower bound, uniform prior.** For every rule computed from the labelled sample and independent randomness, the probability, averaged over the uniform direction `v`, of meeting the
margin `κ` with test error below the sharp value minus `η` tends to zero. -/
theorem low_avg (H : Mx dU (U1 f) r p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)) (mw : ∀ k, Measurable (w k)) :
    Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | Mgn κ (w k q) q.1 ∧ terr f v (w k q) < bopt f p r κ - η} ∂(sphU (Ed (d k)))) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  have E := C.err_low H hκ hk hη hg (fun k => (Measure.pi fun _ : Fin (n k) => coin).prod (μ k)) (fun k q => w k (lbl (q.1, q.2.1), q.2.2)) (fun k => (mw k).comp (by
    have := (lbl_meas (d := d k) (n := n k)).comp (by fun_prop : Measurable fun q : (Fin (n k) → Unit × Ed (d k)) × ((Fin (n k) → Bool) × Ξ k) => (q.1, q.2.1))
    exact this.prodMk (by fun_prop)))
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) E
  have hρ := sphU_sph (E := Ed (d k))
  have e := C.lab_avg (n := n k) (μ k) (C.bad_meas (κ := κ) (mw k) (bopt f p r κ - η))
  refine Eq.trans ?_ (e.symm.trans ?_)
  · congr 1
    ext q
    change (‖w k (lbl (q.1.2, q.2.1), q.2.2)‖ = 1 ∧ (∀ i, κ ≤ ⟪rws q.1.2 i, w k (lbl (q.1.2, q.2.1), q.2.2)⟫) ∧ _) ↔ (Mgn κ (w k (lbl (q.1.2, q.2.1), q.2.2)) (lbl (q.1.2, q.2.1)) ∧ _)
    rw [mt_lbl, and_assoc]; rfl
  · refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
    simp only
    congr 1
    ext q
    change (Mgn κ (w k q) q.1 ∧ risk f ⟪w k q, v⟫ < _) ↔ (Mgn κ (w k q) q.1 ∧ terr f v (w k q) < _)
    refine and_congr_right fun h => ?_
    rw [C.terr_eq hv h.1]
end Cls
end Full
