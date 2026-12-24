import Full.Th2b
import Full.Tr3
import MarginCone
/-! **Projection onto the margin cone**: uniqueness, rotations and measurability. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin
variable {κ : ℝ} {d n : ℕ}

/-- **The orthogonal projection of `e` onto the cone** `{w : ⟪X i, w⟫ ≥ κ ‖w‖ for all i}`. -/
def cpr (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d := by
  classical exact if h : 0 ≤ κ then Classical.choose (projection_exists X e h) else 0

theorem cpr_spec (h : 0 ≤ κ) (X : Fin n → Ed d) (e : Ed d) : Projection X κ e (cpr κ X e) := by
  unfold cpr; rw [dif_pos h]; exact Classical.choose_spec (projection_exists X e h)

theorem proj_sq {X : Fin n → Ed d} {e v w : Ed d} (h : Projection X κ e v) (hw : w ∈ cone X κ) : ‖e - v‖ ^ 2 + ‖v - w‖ ^ 2 ≤ ‖e - w‖ ^ 2 := by
  have a : e - w = (e - v) + (v - w) := by abel
  rw [a, norm_add_sq_real, inner_sub_right, h.orth]
  have := h.polar w hw
  linarith

/-- The projection is the unique nearest point of the cone. -/
theorem cpr_near (h : 0 ≤ κ) (X : Fin n → Ed d) (e : Ed d) : cpr κ X e ∈ cone X κ ∧ (∀ w ∈ cone X κ, ‖e - cpr κ X e‖ ≤ ‖e - w‖) ∧ ∀ w ∈ cone X κ, ‖e - w‖ ≤ ‖e - cpr κ X e‖ → w = cpr κ X e := by
  have s := cpr_spec h X e
  refine ⟨s.mem, fun w hw => ?_, fun w hw hl => ?_⟩
  · have := proj_sq s hw
    exact le_of_sq_le_sq (by have := sq_nonneg ‖cpr κ X e - w‖; linarith) (norm_nonneg _)
  · have := proj_sq s hw
    have b := pow_le_pow_left₀ (norm_nonneg _) hl 2
    have c : ‖cpr κ X e - w‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp c))).symm

theorem cone_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (w : Ed d) : O w ∈ cone (fun i => O (X i)) κ ↔ w ∈ cone X κ := by
  unfold cone; simp only [Set.mem_ofPred_eq, O.norm_map, O.inner_map_map]

theorem cpr_rot (h : 0 ≤ κ) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (e : Ed d) : cpr κ (fun i => O (X i)) (O e) = O (cpr κ X e) := by
  obtain ⟨a, b, -⟩ := cpr_near h X e
  obtain ⟨-, -, c⟩ := cpr_near h (fun i => O (X i)) (O e)
  refine (c _ ((cone_rot O X _).mpr a) ?_).symm
  obtain ⟨a', -, -⟩ := cpr_near h (fun i => O (X i)) (O e)
  set y := cpr κ (fun i => O (X i)) (O e)
  have m : O.symm y ∈ cone X κ := (cone_rot O X _).mp (by rwa [O.apply_symm_apply])
  have := b _ m
  rw [← O.norm_map (e - cpr κ X e), ← O.norm_map (e - O.symm y), map_sub, map_sub, O.apply_symm_apply] at this
  exact this

/-- Closedness used for measurability. -/
theorem cone_cl (κ R : ℝ) {F : Set (Ed d)} (hF : IsClosed F) : IsClosed {q : ((Fin n → Ed d) × Ed d) × ℝ | ∃ w ∈ Metric.closedBall (0 : Ed d) R, w ∈ F ∧ w ∈ cone q.1.1 κ ∧ ‖q.1.2 - w‖ ≤ q.2} := by
  let T : Set ((((Fin n → Ed d) × Ed d) × ℝ) × Metric.closedBall (0 : Ed d) R) := {q | q.2.1 ∈ F ∧ q.2.1 ∈ cone q.1.1.1 κ ∧ ‖q.1.1.2 - q.2.1‖ ≤ q.1.2}
  have cT : IsClosed T := by
    refine IsClosed.inter (hF.preimage (by fun_prop)) (IsClosed.inter ?_ ?_)
    · have : {q : (((Fin n → Ed d) × Ed d) × ℝ) × Metric.closedBall (0 : Ed d) R | q.2.1 ∈ cone q.1.1.1 κ} = ⋂ i, {q | κ * ‖q.2.1‖ ≤ ⟪q.1.1.1 i, q.2.1⟫} := by ext; simp [cone]
      change IsClosed {q : (((Fin n → Ed d) × Ed d) × ℝ) × Metric.closedBall (0 : Ed d) R | q.2.1 ∈ cone q.1.1.1 κ}
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (f := fun q : (((Fin n → Ed d) × Ed d) × ℝ) × Metric.closedBall (0 : Ed d) R => κ * ‖q.2.1‖) (g := fun q => ⟪q.1.1.1 i, q.2.1⟫) (by fun_prop) (by fun_prop)
    · exact isClosed_le (f := fun q : (((Fin n → Ed d) × Ed d) × ℝ) × Metric.closedBall (0 : Ed d) R => ‖q.1.1.2 - q.2.1‖) (g := fun q => q.1.2) (by fun_prop) (by fun_prop)
  have := isClosedMap_fst_of_compactSpace (X := ((Fin n → Ed d) × Ed d) × ℝ) (Y := Metric.closedBall (0 : Ed d) R) T cT
  convert this using 1
  ext q
  constructor
  · rintro ⟨w, h1, h2, h3, h4⟩; exact ⟨(q, ⟨w, h1⟩), ⟨h2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨q', w⟩, ⟨h2, h3, h4⟩, rfl⟩; exact ⟨w.1, w.2, h2, h3, h4⟩

theorem cpr_meas (κ : ℝ) : Measurable fun q : (Fin n → Ed d) × Ed d => cpr κ q.1 q.2 := by
  by_cases h : 0 ≤ κ
  swap
  · have : (fun q : (Fin n → Ed d) × Ed d => cpr κ q.1 q.2) = fun _ => 0 := by funext q; unfold cpr; rw [dif_neg h]
    rw [this]; exact measurable_const
  have dm : Measurable fun q : (Fin n → Ed d) × Ed d => ‖q.2 - cpr κ q.1 q.2‖ := by
    refine measurable_of_Iic fun c => ?_
    have : (fun q : (Fin n → Ed d) × Ed d => ‖q.2 - cpr κ q.1 q.2‖) ⁻¹' Iic c = ⋃ R : ℕ, (fun q => (q, c)) ⁻¹' {q : ((Fin n → Ed d) × Ed d) × ℝ | ∃ w ∈ Metric.closedBall (0 : Ed d) R, w ∈ univ ∧ w ∈ cone q.1.1 κ ∧ ‖q.1.2 - w‖ ≤ q.2} := by
      ext q
      obtain ⟨a, b, -⟩ := cpr_near h q.1 q.2
      simp only [mem_preimage, mem_Iic, mem_iUnion, Set.mem_ofPred_eq, mem_univ, true_and]
      constructor
      · intro hq
        obtain ⟨R, hR⟩ := exists_nat_ge ‖cpr κ q.1 q.2‖
        exact ⟨R, _, by simpa using hR, a, hq⟩
      · rintro ⟨R, w, -, w1, w2⟩; exact (b w w1).trans w2
    rw [this]
    exact MeasurableSet.iUnion fun R => ((cone_cl κ R isClosed_univ).preimage (by fun_prop)).measurableSet
  refine measurable_of_isClosed fun F hF => ?_
  have : (fun q : (Fin n → Ed d) × Ed d => cpr κ q.1 q.2) ⁻¹' F = ⋃ R : ℕ, (fun q => (q, ‖q.2 - cpr κ q.1 q.2‖)) ⁻¹' {q : ((Fin n → Ed d) × Ed d) × ℝ | ∃ w ∈ Metric.closedBall (0 : Ed d) R, w ∈ F ∧ w ∈ cone q.1.1 κ ∧ ‖q.1.2 - w‖ ≤ q.2} := by
    ext q
    obtain ⟨a, b, c⟩ := cpr_near h q.1 q.2
    simp only [mem_preimage, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hq
      obtain ⟨R, hR⟩ := exists_nat_ge ‖cpr κ q.1 q.2‖
      exact ⟨R, _, by simpa using hR, hq, a, le_rfl⟩
    · rintro ⟨R, w, -, w0, w1, w2⟩; rw [← c w w1 w2]; exact w0
  rw [this]
  exact MeasurableSet.iUnion fun R => (measurable_id.prodMk dm) (cone_cl κ R hF).measurableSet

variable {S : Type} [MeasurableSpace S] {h : S → ℝ → ℝ}

/-- **The normalized projection** of the fitted direction onto the margin cone. If the projection is zero the value is zero, and any default may be used in its place. -/
def cwr (h : S → ℝ → ℝ) (κ : ℝ) (d n : ℕ) (x : Fin n → S × Ed d) : Ed d := dr (cpr κ (rws x) (fitDir h d n x))

theorem cwr_rot (hκ : 0 ≤ κ) (mh : Measurable (Function.uncurry h)) (nn : ∀ m x, 0 ≤ h m x) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) : cwr h κ d n (rts O x) = O (cwr h κ d n x) := by
  unfold cwr
  rw [fit_rot mh nn, ← dr_rot, ← cpr_rot hκ]; rfl

/-- Consequences of one feasible vector with positive inner product. -/
theorem cwr_ok (hκ : 0 ≤ κ) (x : Fin n → S × Ed d) {w : Ed d} (hw : feasible (rws x) κ w) (hp : 0 < ⟪fitDir h d n x, w⟫) :
    feasible (rws x) κ (cwr h κ d n x) ∧ 0 < ⟪fitDir h d n x, cwr h κ d n x⟫ ∧ ⟪fitDir h d n x, w⟫ + ⟪fitDir h d n x, cwr h κ d n x⟫ * ‖w - cwr h κ d n x‖ ^ 2 / 2 ≤ ⟪fitDir h d n x, cwr h κ d n x⟫ := by
  have s := cpr_spec hκ (rws x) (fitDir h d n x)
  have z := s.positive hw hp
  have e : cwr h κ d n x = unit (cpr κ (rws x) (fitDir h d n x)) := rfl
  rw [e]
  refine ⟨cone_unit s.mem z, by rw [s.value z]; exact norm_pos_iff.mpr z, ?_⟩
  have := s.gap z hw
  rwa [← s.value z] at this
end Full
