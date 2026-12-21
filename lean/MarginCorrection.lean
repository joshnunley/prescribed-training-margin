import MarginCone

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Correction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ι → E} {κ δ s c K : ℝ} {w : E} {y : EuclideanSpace ℝ ι}

/-- s is 1 / √n. There is one coordinate for every row, including validation. -/
def residual (X : ι → E) (s κ δ : ℝ) (w : E) (y : EuclideanSpace ℝ ι) :=
  ∀ i, y i = max 0 (s * (κ + δ - ⟪X i,w⟫))

theorem strict_stop [Nonempty ι] (hk : 0 ≤ κ) (hd : 0 < δ) (hs : 0 < s)
    (hw : ‖w‖ ≤ 1) (hy : residual X s κ δ w y) (stop : ‖y‖ < s*δ/2) :
    w ≠ 0 ∧ ‖unit w‖ = 1 ∧ ∀ i, κ + δ/2 < ⟪X i,unit w⟫ := by
  have good (i : ι) : κ + δ/2 < ⟪X i,w⟫ := by
    have h : s * (κ + δ - ⟪X i,w⟫) ≤ y i := by
      rw [hy i]
      exact le_max_right _ _
    have z := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at z
    have hl := (h.trans ((le_abs_self _).trans z)).trans_lt stop
    apply lt_of_mul_lt_mul_left _ hs.le
    linarith only [hl]
  have hn : w ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro he
    have b := good i
    rw [he,inner_zero_right] at b
    linarith
  refine ⟨hn,norm_unit hn,fun i => ?_⟩
  rw [unit,real_inner_smul_right,← div_eq_inv_mul,lt_div_iff₀ (norm_pos_iff.mpr hn)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hw) (good i)

omit [Fintype ι] in
/-- Direct test in §7.1. Positivity of the threshold is essential to remove max. -/
theorem direct_iff [Nonempty ι] (hk : 0 ≤ κ) (hd : 0 < δ) (hs : 0 < s)
    (hw : ‖w‖ ≤ 1) (hy : residual X s κ δ w y) :
    (∀ i, y i < s * (δ + κ * (1 - ‖w‖))) ↔
    w ≠ 0 ∧ ∀ i, κ < ⟪X i,unit w⟫ := by
  have ht : 0 < s * (δ + κ * (1 - ‖w‖)) :=
    mul_pos hs (add_pos_of_pos_of_nonneg hd (mul_nonneg hk (sub_nonneg.mpr hw)))
  have step (i : ι) : y i < s * (δ + κ * (1 - ‖w‖)) ↔ κ * ‖w‖ < ⟪X i,w⟫ := by
    rw [hy i, max_lt_iff, and_iff_right ht, mul_lt_mul_iff_right₀ hs]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    have hn : w ≠ 0 := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      intro hzero
      have a := (step i).mp (h i)
      simp [hzero] at a
    refine ⟨hn, fun i => ?_⟩
    rw [unit, real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ (norm_pos_iff.mpr hn)]
    exact (step i).mp (h i)
  · rintro ⟨hn,h⟩ i
    apply (step i).mpr
    have a := h i
    rwa [unit, real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ (norm_pos_iff.mpr hn)] at a

/-- On a common trajectory the direct test succeeds no later than the norm test. -/
theorem norm_implies_direct [Nonempty ι] (hk : 0 ≤ κ) (hd : 0 < δ) (hs : 0 < s)
    (hw : ‖w‖ ≤ 1) (hy : residual X s κ δ w y) (stop : ‖y‖ < s*δ/2) :
    ∀ i, y i < s * (δ + κ * (1 - ‖w‖)) := by
  obtain ⟨hn, _, h⟩ := strict_stop hk hd hs hw hy stop
  apply (direct_iff hk hd hs hw hy).mpr
  exact ⟨hn, fun i => lt_trans (by linarith only [hd] : κ < κ + δ/2) (h i)⟩

variable {A : E →ₗ[ℝ] EuclideanSpace ℝ ι} {b : EuclideanSpace ℝ ι}

/-- Support-function form of the all-row dual slack. -/
def Slack (A : E →ₗ[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) (c : ℝ) :=
  ∀ y : EuclideanSpace ℝ ι, (∀ i, 0 ≤ y i) →
    ∃ v, ‖v‖ ≤ 1 ∧ c * ‖y‖ ≤ ⟪y,A v-b⟫

theorem progress (sl : Slack A b c)
    (hy : ∀ i, y i = max 0 ((b-A w) i)) :
    ∃ v, ‖v‖ ≤ 1 ∧ c*‖y‖ + ‖y‖^2 ≤ ⟪y,A (v-w)⟫ := by
  obtain ⟨v,hv,h⟩ := sl y (fun i => by rw [hy i]; exact le_max_left _ _)
  have he : ⟪y,b-A w⟫ = ‖y‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.inner_apply,Real.inner_apply,hy i]
    rcases le_total 0 ((b-A w) i) with H|H
    · rw [max_eq_right H]
    · rw [max_eq_left H,zero_mul,zero_mul]
  rw [inner_sub_right] at he h
  refine ⟨v,hv,?_⟩
  rw [map_sub,inner_sub_right]
  linarith only [h,he]

private theorem smooth (x h : ℝ) :
    max 0 (x-h) ^ 2 ≤ max 0 x ^ 2 - 2 * (max 0 x * h) + h ^ 2 := by
  rcases le_total 0 (x-h) with a|a
  · rw [max_eq_right a]
    rcases le_total 0 x with b|b
    · rw [max_eq_right b]
      exact le_of_eq (by ring)
    · rw [max_eq_left b]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg b a,mul_nonpos_of_nonpos_of_nonneg b
        (show 0 ≤ -h by linarith)]
  · rw [max_eq_left a]
    nlinarith only [sq_nonneg (max 0 x - h)]

theorem backtrack (v : E) (hy : ∀ i, y i = max 0 ((b-A w) i))
    (z : EuclideanSpace ℝ ι) (hz : ∀ i, z i = max 0 ((b-A v) i))
    (bound : ∀ x, ‖A x‖^2 ≤ K*‖x‖^2) :
    ‖z‖^2 ≤ ‖y‖^2 - 2*⟪y,A (v-w)⟫ + K*‖v-w‖^2 := by
  refine le_trans ?_ (add_le_add_right (bound (v-w)) _)
  simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Real.inner_apply,
    Finset.mul_sum,← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh : b - A v = b - A w - A (v-w) := by rw [map_sub]; abel
  rw [hz i,hy i,hh]
  simpa only [sq,PiLp.sub_apply] using smooth ((b-A w) i) (A (v-w) i)

end TrainingMargin.Correction

#print axioms TrainingMargin.Correction.strict_stop
#print axioms TrainingMargin.Correction.direct_iff
#print axioms TrainingMargin.Correction.norm_implies_direct
#print axioms TrainingMargin.Correction.progress
#print axioms TrainingMargin.Correction.backtrack
