import Full.Lab1
import MarginRatio
/-! **The examples of Section 3**: links `ℓ` with `ℓ(-g) = 1 - ℓ(g)`, and two spherical Gaussian classes. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ℓ : ℝ → ℝ} {d : ℕ}

/-- A nonconstant nondecreasing link `ℓ` with values in `[0,1]` and `ℓ(-g) = 1 - ℓ(g)` off zero. -/
structure Link (ℓ : ℝ → ℝ) : Prop where
  mono : Monotone ℓ
  nc : ∃ x y, ℓ x ≠ ℓ y
  nn : ∀ x, 0 ≤ ℓ x
  le : ∀ x, ℓ x ≤ 1
  sym : ∀ x, x ≠ 0 → ℓ (-x) = 1 - ℓ x

theorem g1_ne : ∀ᵐ x ∂g1, x ≠ 0 := by
  rw [ae_iff]; simpa using g1_pt 0

namespace Link
variable (L : Link ℓ)
include L

theorem half {F : ℝ → ℝ} (mF : Measurable F) (hF : Integrable F g1) (ev : ∀ x, F (-x) = F x) : ∫ x, F x * (2 * ℓ x) ∂g1 = ∫ x, F x ∂g1 := by
  have ml := L.mono.measurable
  have i : Integrable (fun x => F x * ℓ x) g1 := hF.mul_bdd (c := 1) ml.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (L.nn x)]; exact L.le x)
  have a : ∫ x, F x * ℓ x ∂g1 = ∫ x, (F x - F x * ℓ x) ∂g1 := by
    have e := integral_map (μ := g1) neg_mp.measurable.aemeasurable (f := fun x => F x * ℓ x) (mF.mul ml).aestronglyMeasurable
    rw [neg_mp.map_eq] at e
    refine e.trans (integral_congr_ae (g1_ne.mono fun x hx => ?_))
    simp only
    rw [ev, L.sym x hx]
    ring
  rw [integral_sub hF i] at a
  have e : ∫ x, F x * (2 * ℓ x) ∂g1 = 2 * ∫ x, F x * ℓ x ∂g1 := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e]; linarith

/-- **Links satisfy the assumptions**, with density `2ℓ` and `E G² = 1`. -/
theorem cls : Cls (fun x => 2 * ℓ x) where
  mono x y h := by have := L.mono h; linarith
  nc := by
    obtain ⟨x, y, h⟩ := L.nc
    exact ⟨x, y, fun hh => h (by linarith)⟩
  nn x := mul_nonneg zero_le_two (L.nn x)
  one := by
    have := L.half (F := fun _ => 1) measurable_const (integrable_const _) fun _ => rfl
    simpa using this
  ent := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn continuous_klFun.continuousOn
    refine Integrable.of_bound (measurable_klFun.comp (L.mono.measurable.const_mul 2)).aestronglyMeasurable B (Eventually.of_forall fun x => hB _ ⟨mul_nonneg zero_le_two (L.nn x), by linarith [L.le x]⟩)
  sq := by
    have i : Integrable (fun x : ℝ => x ^ 2) g1 := g1_ml2.integrable_sq
    rw [L.half (by fun_prop) i fun x => neg_sq x]
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at this
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at this
    exact this.ge
  inf c hc h := by
    rw [ae_withDensity_iff ((L.mono.measurable.const_mul 2).ennreal_ofReal), ae_iff] at h
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null (s := Ioo 0 c) (fun x hx => ?_) h)
    · rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this; linarith
    · have a := L.sym x hx.1.ne'
      have b := L.mono (show -x ≤ x by linarith [hx.1])
      change ¬ (ENNReal.ofReal (2 * ℓ x) ≠ 0 → c ≤ x)
      refine fun hh => absurd (hh (ENNReal.ofReal_pos.mpr (by linarith)).ne') (not_le.mpr hx.2)

theorem sq_one : ∫ x, x ^ 2 * (2 * ℓ x) ∂g1 = 1 := by
  rw [L.half (by fun_prop) g1_ml2.integrable_sq fun x => neg_sq x]
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at this
  simpa only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using this
end Link

/-- Law of `(U, Y)` for standard Gaussian features `U` and `P(Y = 1 | U) = ℓ(⟪U, v⟫)`. -/
def lnk (ℓ : ℝ → ℝ) (v : Ed d) : Measure (Ed d × Bool) :=
  ((stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (ℓ ⟪u, v⟫)).map (fun u => (u, true)) + ((stdGaussian (Ed d)).withDensity fun u => ENNReal.ofReal (1 - ℓ ⟪u, v⟫)).map fun u => (u, false)

/-- The logistic link. -/
def logistic (θ x : ℝ) : ℝ := (1 + Real.exp (-(θ * x)))⁻¹
/-- The probit link. -/
def probit (θ x : ℝ) : ℝ := g1.real (Iic (θ * x))
/-- A threshold flipped with probability `η`. -/
def flipped (η x : ℝ) : ℝ := η + (1 - 2 * η) * (if 0 < x then 1 else 0)

theorem logistic_link {θ : ℝ} (hθ : 0 < θ) : Link (logistic θ) where
  mono x y h := by
    have : Real.exp (-(θ * y)) ≤ Real.exp (-(θ * x)) := Real.exp_le_exp.mpr (by nlinarith)
    exact inv_anti₀ (by positivity) (by linarith)
  nc := ⟨0, 1, fun h => by
    have h := inv_injective h
    have := Real.exp_injective (add_left_cancel h)
    linarith⟩
  nn x := by unfold logistic; positivity
  le x := by unfold logistic; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(θ * x))])
  sym x _ := by
    unfold logistic
    have e : Real.exp (-(θ * -x)) = (Real.exp (-(θ * x)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have := Real.exp_pos (-(θ * x))
    rw [e]; field_simp; ring

theorem probit_link {θ : ℝ} (hθ : 0 < θ) : Link (probit θ) where
  mono x y h := measureReal_mono (Iic_subset_Iic.mpr (mul_le_mul_of_nonneg_left h hθ.le))
  nc := ⟨0, 1, fun h => by
    have a : g1.real (Iic (θ * 1)) = g1.real (Iic (θ * 0)) + g1.real (Ioc (θ * 0) (θ * 1)) := by
      rw [← Iic_union_Ioc_eq_Iic (show θ * 0 ≤ θ * 1 by linarith)]
      exact measureReal_union (disjoint_left.mpr fun x hx hy => absurd hy.1 (not_lt.mpr hx)) measurableSet_Ioc
    have b : g1.real (Ioc (θ * 0) (θ * 1)) = 0 := by unfold probit at h; linarith
    rw [measureReal_eq_zero_iff] at b
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero b
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this; linarith⟩
  nn x := measureReal_nonneg
  le x := measureReal_le_one
  sym x _ := by
    have a : g1.real (Iic (θ * -x)) = g1.real (Ici (θ * x)) := by
      rw [measureReal_def, ← neg_mp.measure_preimage measurableSet_Iic.nullMeasurableSet, ← measureReal_def]
      congr 1; ext y
      change -y ≤ θ * -x ↔ θ * x ≤ y
      constructor <;> intro h <;> linarith
    have b : g1.real (Ici (θ * x)) = g1.real (Ioi (θ * x)) := by
      refine measureReal_congr ?_
      have : NullSingletonClass g1 := by unfold g1; exact nullSingletonClass_gaussianReal one_ne_zero
      exact Ioi_ae_eq_Ici.symm
    unfold probit
    rw [a, b, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem flipped_link {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1 / 2) : Link (flipped η) where
  mono x y h := by
    unfold flipped
    have : (if 0 < x then (1:ℝ) else 0) ≤ if 0 < y then 1 else 0 := by
      split_ifs with a b
      · exact le_rfl
      · exact absurd (a.trans_le h) b
      · exact zero_le_one
      · exact le_rfl
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - 2 * η by linarith)
    linarith
  nc := ⟨0, 1, by unfold flipped; norm_num; linarith⟩
  nn x := by unfold flipped; split_ifs <;> linarith
  le x := by unfold flipped; split_ifs <;> linarith
  sym x hx := by
    unfold flipped
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos (by linarith), if_neg (by linarith)]; ring
    · rw [if_neg (by linarith), if_pos h]; ring

/-- **The noiseless threshold has no negative margins**, so by Theorem 2 fitting all labels costs nothing. -/
theorem noiseless : mlw (fun x => 2 * flipped 0 x) (Iio 0) = 0 := by
  rw [mlw, withDensity_apply _ measurableSet_Iio]
  refine (setLIntegral_congr_fun measurableSet_Iio fun x hx => ?_).trans lintegral_zero
  have : ¬ 0 < x := not_lt.mpr (le_of_lt hx)
  simp [flipped, this]
end Full

#print axioms Full.Link.cls
#print axioms Full.logistic_link
#print axioms Full.probit_link
#print axioms Full.flipped_link
#print axioms Full.noiseless
