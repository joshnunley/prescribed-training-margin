import MarginCone

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section
namespace TrainingMargin

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ι → E} {e w v z : E} {κ a b : ℝ}

theorem sum_nonzero [Nonempty ι] (hk : 0 < κ) (hw : feasible X κ w)
    (hv : feasible X κ v) : w + v ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro he
  have h : 2 * κ ≤ ⟪X i, w + v⟫ := by
    rw [inner_add_right, two_mul]
    exact add_le_add (hw.2 i) (hv.2 i)
  rw [he, inner_zero_right] at h
  linarith

/-- This bound is uniform over pairs, including choices depending on the truth. -/
theorem maximum_diameter [Nonempty ι] {C : ℝ} (hk : 0 < κ)
    (cap : ∀ {b : ℝ} {z : E}, feasible X b z → b ≤ C)
    (hw : feasible X κ w) (hv : feasible X κ v) :
    C ^ 2 * ‖w-v‖ ^ 2 ≤ 4 * (C^2 - κ^2) := by
  have hs := sum_nonzero hk hw hv
  have hl : feasible X (2 * κ / ‖w+v‖) (unit (w+v)) := by
    refine ⟨norm_unit hs, fun i => ?_⟩
    rw [unit, real_inner_smul_right, inner_add_right, div_eq_inv_mul, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hw.2 i) (hv.2 i)) (by positivity)
  have hb := (div_le_iff₀ (norm_pos_iff.mpr hs)).mp (cap hl)
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow, mul_pow, norm_add_sq_real, hw.1, hv.1] at hh
  rw [norm_sub_sq_real, hw.1, hv.1]
  linarith only [hh]

theorem Projection.unique (h : Projection X κ e v) (hv : v ≠ 0)
    (hw : feasible X κ w) (hg : ⟪e,unit v⟫ ≤ ⟪e,w⟫) : w = unit v := by
  by_contra hne
  have h1 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h2 : 0 < ‖w - unit v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h3 : 0 < ‖v‖ * ‖w - unit v‖ ^ 2 := by positivity
  linarith only [h3,hg,h.gap hv hw]

theorem Projection.approach {c : ℝ} {P : ℕ → ι → E} {d : ℕ → ℝ}
    {e w v : ℕ → E} (hc : 0 < c)
    (hp : ∀ n, Projection (P n) (d n) (e n) (v n))
    (hl : ∀ n, c ≤ ‖v n‖) (hf : ∀ n, feasible (P n) (d n) (w n))
    (ha : Tendsto (fun n => ⟪e n, unit (v n)⟫ - ⟪e n,w n⟫) atTop (𝓝 0)) :
    Tendsto (fun n => ‖w n - unit (v n)‖) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => ‖w n - unit (v n)‖ ^ 2) atTop (𝓝 0) := by
    have ht := (ha.const_mul 2).div_const c
    rw [mul_zero,zero_div] at ht
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) ht
    have hn := norm_pos_iff.mp (hc.trans_le (hl n))
    have hh := (hp n).gap hn (hf n)
    rw [le_div_iff₀ hc]
    linarith only [hh,mul_le_mul_of_nonneg_right (hl n) (sq_nonneg ‖w n - unit (v n)‖)]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hb.sqrt

end TrainingMargin

#print axioms TrainingMargin.sum_nonzero
#print axioms TrainingMargin.maximum_diameter
#print axioms TrainingMargin.Projection.unique
#print axioms TrainingMargin.Projection.approach
