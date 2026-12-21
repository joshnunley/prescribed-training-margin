import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section
namespace TrainingMargin

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ι → E} {e w v z : E} {κ a b : ℝ}

/-- X consists of the signed rows. The origin belongs to the margin cone. -/
def cone (X : ι → E) (κ : ℝ) : Set E :=
  {w | ∀ i, κ * ‖w‖ ≤ ⟪X i, w⟫}

def feasible (X : ι → E) (κ : ℝ) (w : E) : Prop :=
  ‖w‖ = 1 ∧ ∀ i, κ ≤ ⟪X i, w⟫

def unit (x : E) := ‖x‖⁻¹ • x

theorem norm_unit (hx : w ≠ 0) : ‖unit w‖ = 1 := by
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem cone_zero : (0 : E) ∈ cone X κ := by
  intro i
  simp

theorem cone_closed (X : ι → E) (κ : ℝ) : IsClosed (cone X κ) := by
  have eq : cone X κ = ⋂ i, {w | κ * ‖w‖ ≤ ⟪X i, w⟫} := by
    ext w
    simp [cone]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_le (continuous_const.mul continuous_norm)
    (continuous_const.inner continuous_id)

theorem cone_add (hk : 0 ≤ κ) (hw : w ∈ cone X κ) (hv : v ∈ cone X κ) :
    w + v ∈ cone X κ := by
  intro i
  rw [inner_add_right]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le w v) hk)
  rw [mul_add]
  exact add_le_add (hw i) (hv i)

theorem cone_smul (ha : 0 ≤ a) (hw : w ∈ cone X κ) : a • w ∈ cone X κ := by
  intro i
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, real_inner_smul_right, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw i) ha

theorem cone_convex (X : ι → E) (hk : 0 ≤ κ) : Convex ℝ (cone X κ) :=
  fun _ hw _ hv _ _ ha hb _ => cone_add hk (cone_smul ha hw) (cone_smul hb hv)

theorem feasible.mem (h : feasible X κ w) : w ∈ cone X κ := by
  intro i
  rw [h.1, mul_one]
  exact h.2 i

theorem cone_unit (h : w ∈ cone X κ) (hw : w ≠ 0) : feasible X κ (unit w) := by
  refine ⟨norm_unit hw, fun i => ?_⟩
  have hi := cone_smul (a := ‖w‖⁻¹) (by positivity) h i
  change κ * ‖unit w‖ ≤ ⟪X i, unit w⟫ at hi
  rwa [norm_unit hw, mul_one] at hi

/-- Metric projection characterized by membership, polarity and orthogonality. -/
structure Projection (X : ι → E) (κ : ℝ) (e v : E) : Prop where
  mem : v ∈ cone X κ
  polar : ∀ w ∈ cone X κ, ⟪e-v,w⟫ ≤ 0
  orth : ⟪e-v,v⟫ = 0

theorem projection_exists [CompleteSpace E] (X : ι → E) (e : E) (hk : 0 ≤ κ) :
    ∃ v, Projection X κ e v := by
  have hc := cone_convex X hk
  obtain ⟨p,hp,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0, cone_zero (X := X) (κ := κ)⟩ (cone_closed X κ).isComplete hc e
  have test := (norm_eq_iInf_iff_real_inner_le_zero hc hp).mp hm
  have pol : ∀ w ∈ cone X κ, ⟪e-p,w⟫ ≤ 0 := by
    intro w hw
    simpa using test _ (cone_add hk hw hp)
  refine ⟨p,hp,pol,le_antisymm (pol p hp) ?_⟩
  simpa using test _ cone_zero

theorem Projection.positive (h : Projection X κ e v) (hw : feasible X κ w)
    (hpos : 0 < ⟪e,w⟫) : v ≠ 0 := by
  intro hv
  have hle := h.polar w hw.mem
  rw [hv, sub_zero] at hle
  exact hpos.not_ge hle

theorem Projection.value (h : Projection X κ e v) (hv : v ≠ 0) :
    ⟪e,unit v⟫ = ‖v‖ := by
  have a := h.orth
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at a
  rw [unit, real_inner_smul_right, a, sq, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-- Quantitative optimizer uniqueness even when several constraints are active. -/
theorem Projection.gap (h : Projection X κ e v) (hv : v ≠ 0)
    (hw : feasible X κ w) :
    ⟪e,w⟫ + ‖v‖ * ‖w - unit v‖ ^ 2 / 2 ≤ ⟪e, unit v⟫ := by
  have hb := h.polar w hw.mem
  rw [inner_sub_left, sub_nonpos] at hb
  have hi : ‖v‖ * ⟪w, unit v⟫ = ⟪v,w⟫ := by
    rw [unit, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),
      one_mul, real_inner_comm]
  rw [h.value hv, norm_sub_sq_real, hw.1, norm_unit hv]
  linarith only [hb,hi]

end TrainingMargin

#print axioms TrainingMargin.norm_unit
#print axioms TrainingMargin.cone_zero
#print axioms TrainingMargin.cone_closed
#print axioms TrainingMargin.cone_add
#print axioms TrainingMargin.cone_smul
#print axioms TrainingMargin.cone_convex
#print axioms TrainingMargin.feasible.mem
#print axioms TrainingMargin.cone_unit
#print axioms TrainingMargin.projection_exists
#print axioms TrainingMargin.Projection.positive
#print axioms TrainingMargin.Projection.value
#print axioms TrainingMargin.Projection.gap
