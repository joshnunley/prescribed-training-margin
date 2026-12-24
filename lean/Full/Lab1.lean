import Full.Th2b
/-! **Labelled observations** `(U_i, Y_i)` with `U_i = Y_i X_i` and fair signs `Y_i`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

/-- The label as a sign. -/
def sgy (b : Bool) : ℝ := if b then 1 else -1
/-- A fair label. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance coin_prob : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

theorem sgy_mul (b : Bool) : sgy b * sgy b = 1 := by cases b <;> simp [sgy]
theorem sgy_meas : Measurable sgy := measurable_of_countable _

/-- **Law of a labelled observation** `(U, Y)`: `Y` is a fair sign, `U = Y X`, and `X = G v + (Z - ⟪Z, v⟫ v)`, where `G` has density `f` with respect to the standard normal law and `Z` is
an independent standard Gaussian vector. -/
def obv (f : ℝ → ℝ) (v : Ed d) : Measure (Ed d × Bool) :=
  (((mlw f).prod (stdGaussian (Ed d))).prod coin).map fun q => (sgy q.2 • (q.1.1 • v + (q.1.2 - ⟪q.1.2, v⟫ • v)), q.2)
/-- **Law of the labelled sample.** -/
def smd (f : ℝ → ℝ) (n : ℕ) (v : Ed d) : Measure (Fin n → Ed d × Bool) := Measure.pi fun _ => obv f v

/-- Labelled sample from signed rows and labels. -/
def lbl (q : (Fin n → Unit × Ed d) × (Fin n → Bool)) : Fin n → Ed d × Bool := fun i => (sgy (q.2 i) • (q.1 i).2, q.2 i)
/-- Signed rows of a labelled sample. -/
def uns (z : Fin n → Ed d × Bool) : Fin n → Unit × Ed d := fun i => ((), sgy (z i).2 • (z i).1)

theorem lbl_meas : Measurable (lbl : (Fin n → Unit × Ed d) × (Fin n → Bool) → _) := by
  have := sgy_meas
  unfold lbl; fun_prop
theorem uns_meas : Measurable (uns : (Fin n → Ed d × Bool) → _) := by
  have := sgy_meas
  unfold uns; fun_prop
theorem uns_lbl (q : (Fin n → Unit × Ed d) × (Fin n → Bool)) : uns (lbl q) = q.1 := by
  funext i
  simp only [uns, lbl, smul_smul, sgy_mul, one_smul]
theorem rws_uns (z : Fin n → Ed d × Bool) (i : Fin n) (w : Ed d) : ⟪rws (uns z) i, w⟫ = sgy (z i).2 * ⟪(z i).1, w⟫ := real_inner_smul_left _ _ _

/-- Rotation of a labelled sample. -/
def rtl (O : Ed d ≃ₗᵢ[ℝ] Ed d) (z : Fin n → Ed d × Bool) : Fin n → Ed d × Bool := fun i => (O (z i).1, (z i).2)

theorem lbl_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → Unit × Ed d) (y : Fin n → Bool) : lbl (rts O x, y) = rtl O (lbl (x, y)) := by
  funext i; simp only [lbl, rts, rtl, map_smul]
theorem uns_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (z : Fin n → Ed d × Bool) : uns (rtl O z) = rts O (uns z) := by
  funext i; simp only [uns, rts, rtl, map_smul]

namespace Cls
variable (C : Cls f)
include C

theorem mark_mlw : (markLaw dU (U1 f)).map Prod.snd = mlw f := by
  refine Measure.ext fun s hs => ?_
  have m : Measurable fun q : Unit × ℝ => ENNReal.ofReal (U1 f q.1 q.2) := C.marg.chan.meas.ennreal_ofReal
  rw [Measure.map_apply measurable_snd hs, markLaw, withDensity_apply _ (measurable_snd hs), mlw, withDensity_apply _ hs, ← lintegral_indicator (measurable_snd hs), ← lintegral_indicator hs,
    ← um.lintegral_comp (m.indicator (measurable_snd hs))]
  rfl

theorem obv_eq (v : Ed d) : obv f v = ((rowLaw dU (U1 f) v).prod coin).map fun q => (sgy q.2 • q.1.2, q.2) := by
  have := mark_prob C.marg.chan
  have := C.mlw_prob
  have ms := sgy_meas
  have a : MeasurePreserving (Prod.snd : Unit × ℝ → ℝ) (markLaw dU (U1 f)) (mlw f) := ⟨measurable_snd, C.mark_mlw⟩
  have b := ((a.prod (MeasurePreserving.id (stdGaussian (Ed d)))).prod (MeasurePreserving.id coin)).map_eq
  have mr : Measurable fun p : (Unit × ℝ) × Ed d => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v)) := by fun_prop
  have c : MeasurePreserving _ ((markLaw dU (U1 f)).prod (stdGaussian (Ed d))) (rowLaw dU (U1 f) v) := ⟨mr, rfl⟩
  have := row_prob C.marg.chan v
  have e := (c.prod (MeasurePreserving.id coin)).map_eq
  rw [obv, ← b, ← e, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem obv_prob (v : Ed d) : IsProbabilityMeasure (obv f v) := by
  have := C.mlw_prob
  have ms := sgy_meas
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem smd_prob (v : Ed d) : IsProbabilityMeasure (smd f n v) := by
  have := C.obv_prob v
  unfold smd; infer_instance

theorem lbl_mp (v : Ed d) : MeasurePreserving lbl ((smv dU (U1 f) n v).prod (Measure.pi fun _ : Fin n => coin)) (smd f n v) := by
  have := row_prob C.marg.chan v
  have ms := sgy_meas
  refine ⟨lbl_meas, ?_⟩
  have := pi_two (n := n) (μ := rowLaw dU (U1 f) v) (κ := coin) (φ := fun q => (sgy q.2 • q.1.2, q.2)) (by fun_prop)
  rw [← C.obv_eq v] at this
  exact this

theorem uns_mp (v : Ed d) : MeasurePreserving uns (smd f n v) (smv dU (U1 f) n v) := by
  have := row_prob C.marg.chan v
  have : IsProbabilityMeasure (smv dU (U1 f) n v) := by unfold smv; infer_instance
  refine ⟨uns_meas, ?_⟩
  rw [← (C.lbl_mp v).map_eq, Measure.map_map uns_meas lbl_meas]
  exact (congrArg (fun g => Measure.map g _) (funext uns_lbl)).trans (measurePreserving_fst (μ := smv dU (U1 f) n v) (ν := Measure.pi fun _ : Fin n => coin)).map_eq

/-- **Invariant events of the signed rows at a fixed direction.** -/
theorem fix_lab [Nontrivial (Ed d)] {A : Set (Ed d × (Fin n → Unit × Ed d))} (mA : MeasurableSet A) (hA : ∀ O v x, (O v, rts O x) ∈ A ↔ (v, x) ∈ A) {v : Ed d} (hv : ‖v‖ = 1) :
    smd f n v {z | (v, uns z) ∈ A} = smp dU (U1 f) d n A := by
  rw [← fix_set C.marg.chan mA hA hv]
  exact (C.uns_mp v).measure_preimage (measurable_prodMk_left mA).nullMeasurableSet

/-- **Events of the labelled sample and independent randomness.** -/
theorem lab_int {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))} (mB : MeasurableSet B) (v : Ed d) :
    ((smd f n v).prod μ) {q | (v, q) ∈ B} = ∫⁻ x, ((Measure.pi fun _ : Fin n => coin).prod μ) {e | (v, (lbl (x, e.1), e.2)) ∈ B} ∂(smv dU (U1 f) n v) := by
  have := row_prob C.marg.chan v
  have : IsProbabilityMeasure (smv dU (U1 f) n v) := by unfold smv; infer_instance
  have := C.smd_prob (n := n) v
  have m1 : MeasurePreserving (fun q : (Fin n → Unit × Ed d) × ((Fin n → Bool) × Ξ) => (lbl (q.1, q.2.1), q.2.2)) ((smv dU (U1 f) n v).prod ((Measure.pi fun _ : Fin n => coin).prod μ)) ((smd f n v).prod μ) :=
    ((C.lbl_mp v).prod (MeasurePreserving.id μ)).comp (measurePreserving_prodAssoc _ _ _).symm
  have mS : MeasurableSet {q : (Fin n → Ed d × Bool) × Ξ | (v, q) ∈ B} := measurable_prodMk_left mB
  rw [← m1.measure_preimage mS.nullMeasurableSet, Measure.prod_apply (m1.measurable mS)]
  rfl

/-- The function integrated in `lab_int`. -/
def lbf {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) (B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))) (q : Ed d × (Fin n → Unit × Ed d)) : ℝ≥0∞ :=
  ((Measure.pi fun _ : Fin n => coin).prod μ) {e | (q.1, (lbl (q.2, e.1), e.2)) ∈ B}

omit C in
theorem jl_meas {Ξ : Type} [MeasurableSpace Ξ] : Measurable fun q : (Ed d × (Fin n → Unit × Ed d)) × ((Fin n → Bool) × Ξ) => (q.1.1, (lbl (q.1.2, q.2.1), q.2.2)) := by
  have := (lbl_meas (d := d) (n := n)).comp (by fun_prop : Measurable fun q : (Ed d × (Fin n → Unit × Ed d)) × ((Fin n → Bool) × Ξ) => (q.1.2, q.2.1))
  exact (by fun_prop : Measurable fun q : (Ed d × (Fin n → Unit × Ed d)) × ((Fin n → Bool) × Ξ) => q.1.1).prodMk (this.prodMk (by fun_prop))

omit C in
theorem lbf_meas {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))} (mB : MeasurableSet B) : Measurable (lbf μ B) := by
  exact measurable_measure_prodMk_left (jl_meas mB)

theorem lbf_int {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))} (mB : MeasurableSet B) :
    ((smp dU (U1 f) d n).prod ((Measure.pi fun _ : Fin n => coin).prod μ)) {q | (q.1.1, (lbl (q.1.2, q.2.1), q.2.2)) ∈ B} = ∫⁻ q, lbf μ B q ∂(smp dU (U1 f) d n) := by
  have := smp_prob C.marg.chan d n
  exact Measure.prod_apply (jl_meas mB)

/-- **Uniform prior**: the mean probability of an event is its probability in the joint experiment with the signed rows. -/
theorem lab_avg [Nontrivial (Ed d)] {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))} (mB : MeasurableSet B) :
    ∫⁻ v, ((smd f n v).prod μ) {q | (v, q) ∈ B} ∂(sphU (Ed d)) = ((smp dU (U1 f) d n).prod ((Measure.pi fun _ : Fin n => coin).prod μ)) {q | (q.1.1, (lbl (q.1.2, q.2.1), q.2.2)) ∈ B} := by
  have hρ := sphU_sph (E := Ed d)
  have e := smp_lint (n := n) C.marg.chan (lbf_meas μ mB)
  rw [C.lbf_int μ mB]
  refine Eq.trans ?_ e.symm
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  simp only
  rw [C.lab_int μ mB v, smv, rt_eq C.marg.chan hv]; rfl

/-- **Fixed directions**: for events that are invariant in law the probability at a fixed direction is the mean probability. -/
theorem lab_fix [Nontrivial (Ed d)] {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] {B : Set (Ed d × ((Fin n → Ed d × Bool) × Ξ))} (mB : MeasurableSet B)
    (hB : ∀ (O : Ed d ≃ₗᵢ[ℝ] Ed d) v z, μ {ξ | (O v, (rtl O z, ξ)) ∈ B} = μ {ξ | (v, (z, ξ)) ∈ B}) {v : Ed d} (hv : ‖v‖ = 1) :
    ((smd f n v).prod μ) {q | (v, q) ∈ B} = ∫⁻ v, ((smd f n v).prod μ) {q | (v, q) ∈ B} ∂(sphU (Ed d)) := by
  have := (sphU_sph (E := Ed d)).prob
  have hF (O : Ed d ≃ₗᵢ[ℝ] Ed d) (v : Ed d) (x : Fin n → Unit × Ed d) : lbf μ B (O v, rts O x) = lbf μ B (v, x) := by
    have m (v : Ed d) (x : Fin n → Unit × Ed d) : MeasurableSet {e : (Fin n → Bool) × Ξ | (v, (lbl (x, e.1), e.2)) ∈ B} := by
      have := (lbl_meas (d := d) (n := n)).comp (by fun_prop : Measurable fun e : (Fin n → Bool) × Ξ => (x, e.1))
      exact (measurable_const.prodMk (this.prodMk measurable_snd)) mB
    unfold lbf
    simp only
    rw [Measure.prod_apply (m _ _), Measure.prod_apply (m _ _)]
    refine lintegral_congr fun y => ?_
    have := hB O v (lbl (x, y))
    rw [← lbl_rot] at this
    exact this
  have e := fix_dir (n := n) C.marg.chan (lbf_meas μ mB) hF hv
  rw [C.lab_avg μ mB, C.lab_int μ mB v, C.lbf_int μ mB]
  exact e
end Cls
end Full
