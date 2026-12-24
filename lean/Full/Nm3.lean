import Full.Nm2
import Full.Orc7
import Full.Theorem2
import Full.Exs3
/-! **Two Gaussian classes**: the entropy function, the law of `(ζ, F)` and the test error. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {μ u p r q s x c : ℝ}

theorem locf_one (a : ℝ) : ∫ x, locf a x ∂g1 = 1 := by
  have := locf_int a (F := fun _ => 1) measurable_const
  simpa using this

theorem locf_ml (a : ℝ) : Integrable (locf a) g1 := by
  by_contra h
  have := locf_one a
  rw [integral_undef h] at this; exact zero_ne_one this

theorem locf_id (a : ℝ) : ∫ x, x * locf a x ∂g1 = a := by
  have := locf_int a (F := fun x => x) measurable_id
  rw [this, integral_add (g1_ml2.integrable one_le_two) (integrable_const _), g1_lin]; simp

theorem locf_idi (hμ : 0 < μ) : Integrable (fun x => x * locf μ x) g1 := by
  by_contra h
  have := locf_id μ
  rw [integral_undef h] at this; exact hμ.ne this

theorem locf_split (μ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x z : ℝ) : locf μ (√s * x + √(1 - s) * z) = locf (μ * √s) x * locf (μ * √(1 - s)) z := by
  unfold locf
  rw [← Real.exp_add]; congr 1
  have a := Real.sq_sqrt hs.1
  have b := Real.sq_sqrt (sub_nonneg.mpr hs.2)
  linear_combination (-(μ ^ 2 / 2)) * (- a - b)

/-- Smoothing of the density. -/
theorem locf_sm (μ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : sm (U1 (locf μ)) s = U1 (locf (μ * √s)) := by
  funext m x
  change ∫ z, locf μ (√s * x + √(1 - s) * z) ∂g1 = locf (μ * √s) x
  simp_rw [locf_split μ hs]
  rw [integral_const_mul, locf_one, mul_one]

/-- `E[G | B] = √p B + (1 - p) μ`. -/
theorem locf_Rc (hμ : 0 < μ) (h0 : 0 < s) (h1 : s < 1) (b : ℝ) : Rc (U1 (locf μ)) s () b = √s * b + (1 - s) * μ := by
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have q0 : 0 < √(1 - s) := Real.sqrt_pos.mpr (by linarith)
  have a : sm (m1f (U1 (locf μ))) s () b = locf (μ * √s) b * (√s * b + (1 - s) * μ) := by
    change ∫ z, (√s * b + √(1 - s) * z) * locf μ (√s * b + √(1 - s) * z) ∂g1 = _
    have e (z : ℝ) : (√s * b + √(1 - s) * z) * locf μ (√s * b + √(1 - s) * z) = locf (μ * √s) b * (√s * b * locf (μ * √(1 - s)) z + √(1 - s) * (z * locf (μ * √(1 - s)) z)) := by rw [locf_split μ hs]; ring
    simp_rw [e]
    rw [integral_const_mul, integral_add ((locf_ml _).const_mul _) ((locf_idi (mul_pos hμ q0)).const_mul _), integral_const_mul, integral_const_mul, locf_one, locf_id]
    have := Real.sq_sqrt (sub_nonneg.mpr h1.le)
    linear_combination locf (μ * √s) b * μ * this
  have e0 : locf (μ * √s) b ≠ 0 := (Real.exp_pos _).ne'
  rw [Rc, a, locf_sm μ hs]
  exact mul_div_cancel_left₀ _ e0

/-- **The law of `(ζ, F)`**: `ζ` is a standard normal variable shifted by `μ/√p` and `F = √p μ` is constant. -/
theorem locf_zfl (hμ : 0 < μ) (h0 : 0 < p) (h1 : p < 1) : zfl dU (U1 (locf μ)) p = g1.map fun x => (x + μ / √p, √p * μ) := by
  have C := locf_cls hμ
  have sp := Real.sqrt_pos.mpr h0
  have hs : p ∈ Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have C' := locf_cls (mul_pos hμ sp)
  have m1 : Measurable (Vt (U1 (locf μ)) p) := Vt_meas C.marg.chan.meas p
  have e1 : lw dU (U1 (locf μ)) p = markLaw dU (U1 (locf (μ * √p))) := by rw [← locf_sm μ hs]; rfl
  have e2 : (Prod.snd ∘ Vt (U1 (locf μ)) p : Unit × ℝ → ℝ × ℝ) = (fun b => (b + (1 - p) * μ / √p, √p * μ)) ∘ Prod.snd := by
    funext q
    have q1 : 1 - p ≠ 0 := by linarith
    have ss := Real.sq_sqrt h0.le
    simp only [Function.comp, Vt]
    rw [show q.1 = () from rfl, locf_Rc hμ h0 h1]
    refine Prod.ext ?_ ?_
    · simp only; field_simp
    · simp only; field_simp; linear_combination (-(μ * (1 - p))) * ss
  have e3 : g1.map (fun x => x + μ * √p) = gaussianReal (μ * √p) 1 := by rw [g1, gaussianReal_map_add_const, zero_add]
  rw [zfl, trip_eq C.marg.chan h0.le h1.le, nv, Measure.map_map measurable_snd m1, e2, e1, ← Measure.map_map (by fun_prop) measurable_snd, C'.mark_mlw, locf_mlw, ← e3, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x
  simp only [Function.comp]
  refine Prod.ext ?_ rfl
  have ss := Real.sq_sqrt h0.le
  simp only; field_simp; linear_combination μ * ss

/-- `Ψ(q) = q μ²/2`. -/
theorem locf_Psi (hμ : 0 < μ) (hq : q ∈ Icc (0:ℝ) 1) : Psi dU (U1 (locf μ)) q = q * μ ^ 2 / 2 := by
  have e0 : Psi dU (U1 (locf μ)) q = ∫ b, klFun (sm (U1 (locf μ)) q () b) ∂g1 := by
    unfold Psi dU; rw [integral_dirac]; rfl
  rw [e0, locf_sm μ hq]
  change ∫ b, klFun (locf (μ * √q) b) ∂g1 = _
  rcases hq.1.eq_or_lt with h | h
  · rw [← h]; simp [locf, klFun]
  · set a := μ * √q with ha
    have a0 : 0 < a := mul_pos hμ (Real.sqrt_pos.mpr h)
    have e (b : ℝ) : klFun (locf a b) = a * (b * locf a b) + (-(a ^ 2 / 2) - 1) * locf a b + 1 := by
      unfold klFun; rw [locf, Real.log_exp]; ring
    simp_rw [e]
    have i1 := (locf_idi a0).const_mul a
    have i2 := (locf_ml a).const_mul (-(a ^ 2 / 2) - 1)
    have i3 : Integrable (fun b => a * (b * locf a b) + (-(a ^ 2 / 2) - 1) * locf a b) g1 := i1.add i2
    rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, locf_id, locf_one]
    have ss := Real.sq_sqrt h.le
    have : a ^ 2 = q * μ ^ 2 := by rw [ha, mul_pow, ss]; ring
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linear_combination this / 2

/-- `m₀ = √(μ² + u²)`. -/
def m0 (μ u : ℝ) : ℝ := √(μ ^ 2 + u ^ 2)
/-- `p = μ²/m₀²`. -/
def pg (μ u : ℝ) : ℝ := μ ^ 2 / (μ ^ 2 + u ^ 2)

theorem m0_pos (hμ : 0 < μ) (u : ℝ) : 0 < m0 μ u := Real.sqrt_pos.mpr (by positivity)
theorem m0_sq (μ u : ℝ) : m0 μ u ^ 2 = μ ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
theorem pg_mem (hμ : 0 < μ) (hu : 0 < u) : 0 < pg μ u ∧ pg μ u < 1 := ⟨by unfold pg; positivity, (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hu])⟩
theorem pg_sqrt (hμ : 0 < μ) (u : ℝ) : √(pg μ u) = μ / m0 μ u := by rw [pg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hμ.le]; rfl

/-- **The overlap** of two Gaussian classes is `p = μ²/(μ² + u²)`. -/
theorem locf_max (hμ : 0 < μ) (hu : 0 < u) : Pmax (locf μ) u (pg μ u) := by
  obtain ⟨p0, p1⟩ := pg_mem hμ hu
  refine ⟨⟨p0.le, p1⟩, fun q hq hne => ?_⟩
  rw [locf_Psi hμ ⟨hq.1, hq.2.le⟩, locf_Psi hμ ⟨p0.le, p1.le⟩]
  set p := pg μ u with hp
  have a0 : 0 < 1 - q := by linarith [hq.2]
  have b0 : 0 < 1 - p := by linarith
  have e : u ^ 2 = (μ ^ 2 + u ^ 2) * (1 - p) := by rw [hp, pg]; field_simp; ring
  have k : Real.log ((1 - q) / (1 - p)) < (1 - q) / (1 - p) - 1 := Real.log_lt_sub_one_of_pos (div_pos a0 b0) fun h => hne (by rw [div_eq_one_iff_eq b0.ne'] at h; linarith)
  rw [Real.log_div a0.ne' b0.ne'] at k
  have k2 := mul_lt_mul_of_pos_left k (show 0 < u ^ 2 / 2 by positivity)
  have k3 : u ^ 2 / 2 * ((1 - q) / (1 - p) - 1) = (μ ^ 2 + u ^ 2) * (p - q) / 2 := by
    nth_rewrite 1 [e]; field_simp; ring
  rw [k3] at k2
  linarith

/-- **Test error** for two Gaussian classes. -/
theorem locf_risk (hc : c ∈ Icc (-1:ℝ) 1) : risk (locf μ) c = pP (-(c * μ)) := by
  have e3 : g1.map (fun x => x + μ) = gaussianReal μ 1 := by rw [g1, gaussianReal_map_add_const, zero_add]
  have mS : MeasurableSet {q : ℝ × ℝ | c * q.1 + √(1 - c ^ 2) * q.2 ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  have e : (g1.map (fun x => x + μ)).prod g1 = (g1.prod g1).map fun q => (q.1 + μ, q.2) := by
    have := Measure.map_prod_map g1 g1 (f := fun x => x + μ) (g := id) (by fun_prop) measurable_id
    rw [Measure.map_id] at this; exact this
  have c1 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have s1 : √(c ^ 2 + √(1 - c ^ 2) ^ 2) = 1 := by rw [Real.sq_sqrt c1]; simp
  have a := g1_add c √(1 - c ^ 2)
  rw [s1] at a
  simp only [one_mul, Measure.map_id'] at a
  have k : pP (-(c * μ)) = (g1.prod g1).real ((fun q => c * q.1 + √(1 - c ^ 2) * q.2) ⁻¹' Iic (-(c * μ))) := by
    rw [pP, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, a]
  rw [risk, locf_mlw, ← e3, e, map_measureReal_apply (by fun_prop) mS, k]
  refine congrArg _ (Set.ext fun q => ?_)
  change c * (q.1 + μ) + √(1 - c ^ 2) * q.2 ≤ 0 ↔ c * q.1 + √(1 - c ^ 2) * q.2 ≤ -(c * μ)
  constructor <;> intro h <;> linarith
end Full
