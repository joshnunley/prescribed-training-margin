import Full.Mo2
/-! **The scalar conditions for monotone density ratios.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p s l : ℝ}

namespace Cls
variable (C : Cls f)
include C

theorem mark_ex {F : ℝ → ℝ} (mF : Measurable F) : ∫ q, F q.2 ∂(markLaw dU (U1 f)) = ∫ x, F x * f x ∂g1 := by
  have := C.meas
  rw [mark_int C.marg.chan]
  refine (u_int (F := fun q : Unit × ℝ => U1 f q.1 q.2 * F q.2) (by unfold U1; fun_prop)).trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [U1]; ring

theorem G_ml : MemLp (fun ω : (Unit × ℝ) × ℝ => ω.1.2) 2 (scl dU (U1 f)) := by
  have := mark_prob C.marg.chan
  have a : Integrable (fun q : Unit × ℝ => q.2 ^ 2) (markLaw dU (U1 f)) := (mark_intble C.marg.chan).mpr (C.marg.chan.m2_int.congr (Eventually.of_forall fun q => mul_comm _ _))
  exact ((memLp_two_iff_integrable_sq (by fun_prop)).mpr a).comp_fst g1

theorem N_ml : MemLp (fun ω : (Unit × ℝ) × ℝ => ω.2) 2 (scl dU (U1 f)) := by
  have := mark_prob C.marg.chan
  exact g1_ml2.comp_snd (markLaw dU (U1 f))

theorem G_sq : ∫ ω, ω.1.2 ^ 2 ∂(scl dU (U1 f)) = ∫ x, x ^ 2 * f x ∂g1 := by
  have := mark_prob C.marg.chan
  have a := integral_fun_fst (μ := markLaw dU (U1 f)) (ν := g1) (fun q : Unit × ℝ => q.2 ^ 2)
  rw [scl, a, C.mark_ex (F := fun x => x ^ 2) (by fun_prop)]; simp

theorem N_sq : ∫ ω, ω.2 ^ 2 ∂(scl dU (U1 f)) = 1 := by
  have := mark_prob C.marg.chan
  have a := integral_fun_snd (μ := markLaw dU (U1 f)) (ν := g1) (fun x : ℝ => x ^ 2)
  rw [scl, a, g1_sq]; simp

theorem G_N : ∫ ω, ω.1.2 * ω.2 ∂(scl dU (U1 f)) = 0 := by
  have := mark_prob C.marg.chan
  rw [scl, integral_prod_mul (fun q : Unit × ℝ => q.2) (fun x : ℝ => x)]
  have : ∫ z : ℝ, z ∂g1 = 0 := by rw [g1]; exact integral_id_gaussianReal
  rw [this, mul_zero]

/-- Moments of the score, the coordinate and the fitted value. -/
theorem zet_ml : MemLp (zet dU (U1 f) p) 2 (scl dU (U1 f)) := (C.G_ml.condExp one_le_two).mul_const _

theorem B_ml : MemLp (fun ω : (Unit × ℝ) × ℝ => √p * ω.1.2 + √(1 - p) * ω.2) 2 (scl dU (U1 f)) := (C.G_ml.const_mul _).add (C.N_ml.const_mul _)

theorem B_G : ∫ ω, (√p * ω.1.2 + √(1 - p) * ω.2) * ω.1.2 ∂(scl dU (U1 f)) = √p * ∫ x, x ^ 2 * f x ∂g1 := by
  have e (ω : (Unit × ℝ) × ℝ) : (√p * ω.1.2 + √(1 - p) * ω.2) * ω.1.2 = √p * ω.1.2 ^ 2 + √(1 - p) * (ω.1.2 * ω.2) := by ring
  simp only [e]
  rw [integral_add ((ml_sq C.G_ml).const_mul _) ((ml_mul C.G_ml C.N_ml).const_mul _), integral_const_mul, integral_const_mul, C.G_N, C.G_sq, mul_zero, add_zero]

theorem B_sq (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∫ ω, (√p * ω.1.2 + √(1 - p) * ω.2) ^ 2 ∂(scl dU (U1 f)) = p * (∫ x, x ^ 2 * f x ∂g1) + (1 - p) := by
  have e (ω : (Unit × ℝ) × ℝ) : (√p * ω.1.2 + √(1 - p) * ω.2) ^ 2 = p * ω.1.2 ^ 2 + 2 * √p * √(1 - p) * (ω.1.2 * ω.2) + (1 - p) * ω.2 ^ 2 := by
    have a := Real.sq_sqrt h0
    have b := Real.sq_sqrt (sub_nonneg.mpr h1)
    linear_combination ω.1.2 ^ 2 * a + ω.2 ^ 2 * b
  have i1 := (ml_sq C.G_ml).const_mul p
  have i2 := (ml_mul C.G_ml C.N_ml).const_mul (2 * √p * √(1 - p))
  have i3 := (ml_sq C.N_ml).const_mul (1 - p)
  have i12 : Integrable (fun ω : (Unit × ℝ) × ℝ => p * ω.1.2 ^ 2 + 2 * √p * √(1 - p) * (ω.1.2 * ω.2)) (scl dU (U1 f)) := i1.add i2
  simp only [e]
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, C.G_N, C.G_sq, C.N_sq]; ring

theorem B_z (hp : 0 < p) : ∫ ω, (√p * ω.1.2 + √(1 - p) * ω.2) * zet dU (U1 f) p ω ∂(scl dU (U1 f)) = ∫ x, x ^ 2 * f x ∂g1 := by
  have ps := scl_prob C.marg.chan
  have sp := Real.sqrt_pos.mpr hp
  have hm : MeasurableSpace.comap (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ) inferInstance ≤ (inferInstance : MeasurableSpace ((Unit × ℝ) × ℝ)) := (mbo_meas p).comap_le
  have sB : StronglyMeasurable[MeasurableSpace.comap (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ) inferInstance] (fun ω : (Unit × ℝ) × ℝ => √p * ω.1.2 + √(1 - p) * ω.2) :=
    (measurable_snd.comp (comap_measurable (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ))).stronglyMeasurable
  have c := condExp_mul_of_stronglyMeasurable_left (μ := scl dU (U1 f)) (g := fun ω : (Unit × ℝ) × ℝ => ω.1.2) sB (ml_mul C.B_ml C.G_ml) (scl_G C.marg.chan)
  have e1 := integral_condExp (μ := scl dU (U1 f)) hm (f := (fun ω : (Unit × ℝ) × ℝ => √p * ω.1.2 + √(1 - p) * ω.2) * fun ω => ω.1.2)
  rw [integral_congr_ae c] at e1
  have e2 (ω : (Unit × ℝ) × ℝ) : (√p * ω.1.2 + √(1 - p) * ω.2) * zet dU (U1 f) p ω =
      (√p)⁻¹ * ((√p * ω.1.2 + √(1 - p) * ω.2) * ((scl dU (U1 f))[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance]) ω) := by unfold zet; ring
  simp only [e2]
  rw [integral_const_mul]
  have e3 : ∫ ω, (√p * ω.1.2 + √(1 - p) * ω.2) * ((scl dU (U1 f))[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance]) ω ∂(scl dU (U1 f)) = √p * ∫ x, x ^ 2 * f x ∂g1 := by
    rw [← C.B_G]; exact e1
  rw [e3, inv_mul_cancel_left₀ sp.ne']

theorem zet_meas : Measurable (zet dU (U1 f) p) := by
  have hm : MeasurableSpace.comap (mbo p : (Unit × ℝ) × ℝ → Unit × ℝ) inferInstance ≤ (inferInstance : MeasurableSpace ((Unit × ℝ) × ℝ)) := (mbo_meas p).comap_le
  exact ((stronglyMeasurable_condExp.mono hm).measurable).div_const _

/-- Map from the scalar variables to `(ζ, F)`. -/
theorem zf_mp : MeasurePreserving (fun ω : (Unit × ℝ) × ℝ => (zet dU (U1 f) p ω, p / (1 - p) * (zet dU (U1 f) p ω - (√p * ω.1.2 + √(1 - p) * ω.2)))) (scl dU (U1 f)) (zfl dU (U1 f) p) := by
  have m1 := C.zet_meas (p := p)
  refine ⟨by fun_prop, ?_⟩
  rw [zfl, trip, Measure.map_map measurable_snd (by fun_prop)]; rfl

theorem F_ml : MemLp (fun ω : (Unit × ℝ) × ℝ => p / (1 - p) * (zet dU (U1 f) p ω - (√p * ω.1.2 + √(1 - p) * ω.2))) 2 (scl dU (U1 f)) := (C.zet_ml.sub C.B_ml).const_mul _

/-- **The law of `(ζ, F)` satisfies all scalar conditions.** -/
theorem sc (hp : 0 < p) (h1 : p < 1) : Sc (zfl dU (U1 f) p) := by
  have ps := scl_prob C.marg.chan
  have mp := C.zf_mp (p := p)
  have pz : IsProbabilityMeasure (zfl dU (U1 f) p) := by rw [← mp.map_eq]; exact Measure.isProbabilityMeasure_map mp.measurable.aemeasurable
  have z2 : MemLp (fun q : ℝ × ℝ => q.1) 2 (zfl dU (U1 f) p) := by
    rw [← mp.map_eq, memLp_map_measure_iff (by fun_prop) mp.measurable.aemeasurable]; exact C.zet_ml
  have f2 : MemLp (fun q : ℝ × ℝ => q.2) 2 (zfl dU (U1 f) p) := by
    rw [← mp.map_eq, memLp_map_measure_iff (by fun_prop) mp.measurable.aemeasurable]; exact C.F_ml
  refine ⟨pz, z2, f2, C.f_pos hp h1, ?_, fun κ hκ => C.low hp h1 hκ, C.zz hp h1⟩
  have q0 : 0 < 1 - p := by linarith
  have a2 : 0 < ∫ q, q.2 ^ 2 ∂(zfl dU (U1 f) p) := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (ml_sq f2)).mp h0.symm
    have : ∀ᵐ q ∂(zfl dU (U1 f) p), False := by
      filter_upwards [this, C.f_pos hp h1] with q x y
      have x : q.2 ^ 2 = 0 := x
      exact y.ne' (pow_eq_zero_iff two_ne_zero |>.mp x)
    exact (ae_iff.mp this |> fun h => by simp at h)
  have ef (φ : ℝ × ℝ → ℝ) (mφ : Measurable φ) : ∫ q, φ q ∂(zfl dU (U1 f) p) = ∫ ω, φ (zet dU (U1 f) p ω, p / (1 - p) * (zet dU (U1 f) p ω - (√p * ω.1.2 + √(1 - p) * ω.2))) ∂(scl dU (U1 f)) := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mφ.aestronglyMeasurable]
  rw [ef (fun q => q.2 ^ 2) (by fun_prop)] at a2
  rw [ef (fun q => q.2 * q.1) (by fun_prop)]
  have e (ω : (Unit × ℝ) × ℝ) : p / (1 - p) * (zet dU (U1 f) p ω - (√p * ω.1.2 + √(1 - p) * ω.2)) * zet dU (U1 f) p ω =
      p / (1 - p) * ((√p * ω.1.2 + √(1 - p) * ω.2) * zet dU (U1 f) p ω) - p / (1 - p) * (√p * ω.1.2 + √(1 - p) * ω.2) ^ 2 +
        (1 - p) / p * (p / (1 - p) * (zet dU (U1 f) p ω - (√p * ω.1.2 + √(1 - p) * ω.2))) ^ 2 := by field_simp; ring
  have i1 := (ml_mul (C.B_ml (p := p)) (C.zet_ml (p := p))).const_mul (p / (1 - p))
  have i2 := (ml_sq (C.B_ml (p := p))).const_mul (p / (1 - p))
  have i12 : Integrable (fun ω : (Unit × ℝ) × ℝ => p / (1 - p) * ((√p * ω.1.2 + √(1 - p) * ω.2) * zet dU (U1 f) p ω) - p / (1 - p) * (√p * ω.1.2 + √(1 - p) * ω.2) ^ 2) (scl dU (U1 f)) := i1.sub i2
  have i3 := (ml_sq (C.F_ml (p := p))).const_mul ((1 - p) / p)
  simp only [e]
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, C.B_z hp, C.B_sq hp.le h1.le]
  have b1 : p / (1 - p) * (∫ x, x ^ 2 * f x ∂g1) - p / (1 - p) * (p * (∫ x, x ^ 2 * f x ∂g1) + (1 - p)) = p * ((∫ x, x ^ 2 * f x ∂g1) - 1) := by field_simp; ring
  rw [b1]
  have := mul_nonneg hp.le (sub_nonneg.mpr C.sq)
  have := mul_pos (div_pos q0 hp) a2
  exact add_pos_of_nonneg_of_pos ‹_› this

theorem not_symm : ¬ Symm (U1 f) := by
  intro hS
  have := hS ()
  have m := C.meas
  have mo : Measurable fun x => ENNReal.ofReal (f x) := m.ennreal_ofReal
  have e (F : ℝ → ℝ) : ∫ x, F x ∂(g1.withDensity fun x => ENNReal.ofReal (f x)) = ∫ x, F x * f x ∂g1 := by
    rw [integral_withDensity_eq_integral_toReal_smul mo (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (C.nn _)]; ring)
  have h1 := congrArg (fun μ : Measure ℝ => ∫ x, x ∂μ) this
  simp only [U1] at h1
  rw [integral_map (by fun_prop) (by fun_prop), e, e] at h1
  simp only [neg_mul] at h1
  rw [integral_neg] at h1
  linarith [C.mean_pos]

/-- Lower bound for the entropy function in terms of the mean. -/
theorem psi_mean {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : q * (∫ x, x * f x ∂g1) ^ 2 / 2 ≤ Psi dU (U1 f) q := by
  have ch := C.marg.chan
  have ps := scl_prob ch
  set μ := ∫ x, x * f x ∂g1
  set θ := √q * μ with hθ
  have mS := (sm_meas' ch.meas q).ennreal_ofReal
  have lwi (F : Unit × ℝ → ℝ) : ∫ y, F y ∂(lw dU (U1 f) q) = ∫ y, sm (U1 f) q y.1 y.2 * F y ∂(dU.prod g1) := by
    rw [lw, integral_withDensity_eq_integral_toReal_smul mS (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (sm_nn ch.nn _ _ _)])
  have lwb (F : Unit × ℝ → ℝ) : Integrable F (lw dU (U1 f) q) ↔ Integrable (fun y => sm (U1 f) q y.1 y.2 * F y) (dU.prod g1) := by
    rw [lw, integrable_withDensity_iff_integrable_smul' mS (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integrable_congr (Eventually.of_forall fun y => by simp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal (sm_nn ch.nn _ _ _)])
  have pl := lw_prob ch h0 h1
  have iB : Integrable (fun y : Unit × ℝ => y.2) (lw dU (U1 f) q) := by
    rw [← mbo_law ch h0 h1, integrable_map_measure (by fun_prop) (mbo_meas q).aemeasurable]
    exact C.B_ml.integrable one_le_two
  have eB : ∫ y, y.2 ∂(lw dU (U1 f) q) = √q * μ := by
    rw [← mbo_law ch h0 h1, integral_map (mbo_meas q).aemeasurable (by fun_prop)]
    simp only [mbo]
    have := mark_prob ch
    have g := (C.G_ml.integrable one_le_two)
    have n := (C.N_ml.integrable one_le_two)
    rw [integral_add (g.const_mul _) (n.const_mul _), integral_const_mul, integral_const_mul]
    have e1 := integral_fun_fst (μ := markLaw dU (U1 f)) (ν := g1) (fun q : Unit × ℝ => q.2)
    have e2 := integral_fun_snd (μ := markLaw dU (U1 f)) (ν := g1) (fun x : ℝ => x)
    have e3 : ∫ z : ℝ, z ∂g1 = 0 := by rw [g1]; exact integral_id_gaussianReal
    rw [scl, e1, e2, e3, C.mark_ex (F := fun x => x) (by fun_prop)]; simp [μ]
  have i1 : Integrable (fun y : Unit × ℝ => θ * y.2 - θ ^ 2 / 2) (lw dU (U1 f) q) := (iB.const_mul θ).sub (integrable_const _)
  have e1 : ∫ y, (θ * y.2 - θ ^ 2 / 2) ∂(lw dU (U1 f) q) = θ ^ 2 / 2 := by
    rw [integral_sub (iB.const_mul θ) (integrable_const _), integral_const_mul, eB, ← hθ]; simp; ring
  have i2 : Integrable (fun x : ℝ => Real.exp (θ * x - θ ^ 2 / 2)) g1 := by
    simp only [Real.exp_sub]; exact (g1_exp_int θ).div_const _
  have e2 : ∫ x : ℝ, Real.exp (θ * x - θ ^ 2 / 2) ∂g1 = 1 := by
    simp only [Real.exp_sub]; rw [integral_div, g1_exp, div_self (Real.exp_pos _).ne']
  have i2' : Integrable (fun y : Unit × ℝ => Real.exp (θ * y.2 - θ ^ 2 / 2)) (dU.prod g1) := i2.comp_snd dU
  have e2' : ∫ y : Unit × ℝ, Real.exp (θ * y.2 - θ ^ 2 / 2) ∂(dU.prod g1) = 1 := by rw [u_int (F := fun y : Unit × ℝ => Real.exp (θ * y.2 - θ ^ 2 / 2)) (by fun_prop)]; exact e2
  have i1' := (lwb _).mp i1
  have e : q * μ ^ 2 / 2 = ∫ y : Unit × ℝ, (sm (U1 f) q y.1 y.2 * (θ * y.2 - θ ^ 2 / 2) + 1 - Real.exp (θ * y.2 - θ ^ 2 / 2)) ∂(dU.prod g1) := by
    have a : Integrable (fun y : Unit × ℝ => sm (U1 f) q y.1 y.2 * (θ * y.2 - θ ^ 2 / 2) + 1) (dU.prod g1) := i1'.add (integrable_const _)
    rw [integral_sub a i2', integral_add i1' (integrable_const _), ← lwi, e1, e2', hθ, mul_pow, Real.sq_sqrt h0]; simp
  rw [e, ch.psi_eq h0 h1]
  refine integral_mono ((i1'.add (integrable_const _)).sub i2') (ch.psi_int h0 h1) fun y => ?_
  exact kl_ge (sm_nn ch.nn q y.1 y.2) _

theorem psi_zero : Psi dU (U1 f) 0 = 0 := by
  rw [C.marg.chan.psi_eq le_rfl zero_le_one]
  have : ∀ y : Unit × ℝ, klFun (gm (U1 f y.1) 0 (√0 * y.2)) = 0 := fun y => by
    have : gm (U1 f y.1) 0 (√0 * y.2) = 1 := by rw [← C.one]; unfold gm U1; simp
    rw [this, klFun_one]
  rw [integral_congr_ae (Eventually.of_forall this), integral_zero]

/-- **The maximizer is positive.** -/
theorem p_pos (hl : 0 < l) (hu : Uni (Psi dU (U1 f)) l p) : 0 < p := by
  refine lt_of_le_of_ne hu.mem.1 fun h0 => ?_
  have m := C.mean_pos
  set μ := ∫ x, x * f x ∂g1
  set q := min (1 / 2) (μ ^ 2 / (4 * l)) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 / 2 := min_le_left _ _
  have q2 : l * q ≤ μ ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (μ ^ 2 / (4 * l))) hl.le
    have e : l * (μ ^ 2 / (4 * l)) = μ ^ 2 / 4 := by field_simp
    linarith
  have a := hu.lt q ⟨q0.le, by linarith⟩ (by rw [← h0]; exact q0.ne')
  rw [← h0] at a
  unfold Jp at a
  rw [C.psi_zero] at a
  have b := C.psi_mean q0.le (by linarith)
  have c := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - q by linarith)
  have d : -(2 * q ^ 2) ≤ q + (1 - (1 - q)⁻¹) := by
    have : q + (1 - (1 - q)⁻¹) = -(q ^ 2 / (1 - q)) := by
      have : 1 - q ≠ 0 := by linarith
      field_simp; ring
    rw [this, neg_le_neg_iff, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg q]
  simp only [sub_zero, Real.log_one, add_zero, mul_zero, zero_mul] at a
  have : l / 2 * -(2 * q ^ 2) ≤ l / 2 * (q + Real.log (1 - q)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : q * (l * q) ≤ q * (μ ^ 2 / 4) := mul_le_mul_of_nonneg_left q2 q0.le
  nlinarith [mul_pos q0 (pow_pos m 2)]

/-- **All assumptions of the transfer** hold for a classification problem. -/
theorem mx (hl : 0 < l) (hu : Uni (Psi dU (U1 f)) l p) : Mx dU (U1 f) l p := ⟨C.marg, hl, hu, C.p_pos hl hu, C.not_symm⟩
end Cls
end Full
