import Full.Fi2
/-! **The example where the scalar iteration stalls**: comparison of the entropy at `3/4` with `J_b(1/2)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {δ b s t x : ℝ}

/-- Smoothing of the normal density. -/
theorem gph_smo (u τ : ℝ) : ∫ z, gph (u + τ * z) ∂g1 = (√(1 + τ ^ 2))⁻¹ * gph ((√(1 + τ ^ 2))⁻¹ * u) := by
  have p : 0 < 1 + τ ^ 2 := by positivity
  have e (z : ℝ) : gph (u + τ * z) = Real.exp (-(u ^ 2 / 2)) / √(2 * Real.pi) * Real.exp (-(τ ^ 2 / 2 * z ^ 2) + -(u * τ) * z) := by
    rw [gph_exp, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, g1_qdx (by linarith), show 1 + 2 * (τ ^ 2 / 2) = 1 + τ ^ 2 by ring, gph_exp, mul_pow, inv_pow, Real.sq_sqrt p.le]
  have : Real.exp (-((1 + τ ^ 2)⁻¹ * u ^ 2 / 2)) = Real.exp (-(u ^ 2 / 2)) * Real.exp ((-(u * τ)) ^ 2 / (2 * (1 + τ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [this]; ring

/-- The derivative at a smaller level is a Gaussian average of the derivative at a larger one. -/
theorem stl1_smo (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) (x : ℝ) : stl1 δ b (t * s) x = √t * ∫ z, stl1 δ b s (√t * x + √(1 - t) * z) ∂g1 := by
  have m2 : 0 < 2 - s := by linarith
  set r := (√(2 - s))⁻¹ with hr
  set τ := r * √s * √(1 - t) with hτ
  have r2 : r ^ 2 = (2 - s)⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt m2.le]
  have τ2 : 1 + τ ^ 2 = (2 - t * s) / (2 - s) := by
    rw [hτ, mul_pow, mul_pow, r2, Real.sq_sqrt s0, Real.sq_sqrt (by linarith)]; field_simp; ring
  have hR : (√(1 + τ ^ 2))⁻¹ * r = (√(2 - t * s))⁻¹ := by
    rw [hr, ← mul_inv, ← Real.sqrt_mul (by positivity), τ2, div_mul_cancel₀ _ m2.ne']
  have e (c z : ℝ) : r * (√s * (√t * x + √(1 - t) * z) + c) = r * (√(t * s) * x + c) + τ * z := by
    rw [Real.sqrt_mul t0, hτ]; ring
  have i (u : ℝ) : Integrable (fun z => gph (u + τ * z)) g1 := ln_ib gph_cont.measurable (B := 1) (fun x => by rw [abs_of_pos (gph_pos x)]; exact gph_le x) _ _
  have f (z : ℝ) : stl1 δ b s (√t * x + √(1 - t) * z) = δ * (r * √s) * (gph (r * (√(t * s) * x + -b) + τ * z) + gph (r * (√(t * s) * x + b) + τ * z)) := by
    rw [← e, ← e]; rfl
  rw [integral_congr_ae (Eventually.of_forall f), integral_const_mul, integral_add (i _) (i _), gph_smo, gph_smo, ← mul_assoc _ r (√(t * s) * x + -b), ← mul_assoc _ r (√(t * s) * x + b), hR]
  have g : stl1 δ b (t * s) x = δ * ((√(2 - t * s))⁻¹ * √(t * s)) * (gph ((√(2 - t * s))⁻¹ * (√(t * s) * x + -b)) + gph ((√(2 - t * s))⁻¹ * (√(t * s) * x + b))) := rfl
  rw [g]
  generalize gph ((√(2 - t * s))⁻¹ * (√(t * s) * x + -b)) = A
  generalize gph ((√(2 - t * s))⁻¹ * (√(t * s) * x + b)) = B
  rw [← hR, Real.sqrt_mul t0]; ring

/-- A first coefficient is bounded by the second moment. -/
theorem g1_cs {G : ℝ → ℝ} (h : MemLp G 2 g1) : (∫ z, z * G z ∂g1) ^ 2 ≤ ∫ z, G z ^ 2 ∂g1 := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, z * G z ∂g1 := ⟨_, rfl⟩
  rw [← hc]
  have i1 := h.integrable_sq
  have i2 : Integrable (fun z => z * G z) g1 := g1_ml2.integrable_mul h
  have i3 : Integrable (fun z : ℝ => z ^ 2) g1 := g1_ml2.integrable_sq
  have k : 0 ≤ ∫ z, (G z - c * z) ^ 2 ∂g1 := integral_nonneg fun _ => sq_nonneg _
  have i12 : Integrable (fun z => G z ^ 2 - 2 * c * (z * G z)) g1 := i1.sub (i2.const_mul _)
  have e : ∫ z, (G z - c * z) ^ 2 ∂g1 = ∫ z, G z ^ 2 ∂g1 - 2 * c * c + c ^ 2 * ∫ z, z ^ 2 ∂g1 := by
    nth_rewrite 3 [hc]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _), ← integral_add i12 (i3.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  have m : ∫ z : ℝ, z ^ 2 ∂g1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] using this
  rw [e, m] at k; nlinarith

/-- **The derivative at the level `t s` is controlled by the variance at the level `s`.** -/
theorem stl_var (h0 : 0 < δ) (t0 : 0 < t) (t1 : t < 1) (s0 : 0 < s) (s1 : s ≤ 1) :
    (1 - t) / t * ∫ x, stl1 δ b (t * s) x ^ 2 ∂g1 ≤ ∫ x, (hsd (stl δ b) s x - 1) ^ 2 ∂g1 := by
  have R := stl_rng (b := b) h0 s1
  have q0 := Real.sqrt_pos.mpr t0
  have q1 := Real.sqrt_pos.mpr (show 0 < 1 - t by linarith)
  have mh : Measurable (hsd (stl δ b) s) := (continuous_iff_continuousAt.mpr fun x => (stl_der s1 x).continuousAt).measurable
  have bd (x : ℝ) : |hsd (stl δ b) s x - 1| ≤ δ := abs_le.mpr ⟨by linarith [(R x).1], by linarith [(R x).2]⟩
  have bd2 (x : ℝ) : |(hsd (stl δ b) s x - 1) ^ 2| ≤ δ ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
  have pt (x : ℝ) : (1 - t) / t * stl1 δ b (t * s) x ^ 2 ≤ ∫ z, (hsd (stl δ b) s (√t * x + √(1 - t) * z) - 1) ^ 2 ∂g1 := by
    have l2 : MemLp (fun z => hsd (stl δ b) s (√t * x + √(1 - t) * z) - 1) 2 g1 := MemLp.of_bound ((mh.comp (by fun_prop)).sub_const 1).aestronglyMeasurable δ (Eventually.of_forall fun z => bd _)
    have d (z : ℝ) : HasDerivAt (fun z => hsd (stl δ b) s (√t * x + √(1 - t) * z) - 1) (√(1 - t) * stl1 δ b s (√t * x + √(1 - t) * z)) z := by
      have := ((stl_der (δ := δ) (b := b) s1 (√t * x + √(1 - t) * z)).comp z (((hasDerivAt_id' z).const_mul √(1 - t)).const_add (√t * x))).sub_const 1
      convert! this using 1; ring
    have i' : Integrable (fun z => stl1 δ b s (√t * x + √(1 - t) * z)) g1 := ln_ib stl1_meas (stl1_bd h0) _ _
    have st := stein d (l2.integrable one_le_two) (i'.const_mul _) (g1_ml2.integrable_mul l2)
    have c := g1_cs l2
    rw [st, integral_const_mul] at c
    refine le_trans (le_of_eq ?_) c
    rw [stl1_smo t0.le t1.le s0.le s1, mul_pow, mul_pow, Real.sq_sqrt t0.le, Real.sq_sqrt (by linarith)]
    field_simp
  have mf : Measurable fun x => (hsd (stl δ b) s x - 1) ^ 2 := (mh.sub_const 1).pow_const 2
  have e := g1_sum (a := √t) (b := √(1 - t)) (c := 1) (by rw [Real.sq_sqrt t0.le, Real.sq_sqrt (by linarith)]; ring) mf bd2
  simp only [one_mul] at e
  rw [e, ← integral_const_mul]
  have i1 : Integrable (fun x => stl1 δ b (t * s) x ^ 2) g1 := Integrable.of_bound (stl1_meas.pow_const 2).aestronglyMeasurable ((δ * ((√(2 - t * s))⁻¹ * √(t * s)) * 2) ^ 2) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (stl1_bd h0 x) 2)
  have i2 : Integrable (fun p : ℝ × ℝ => (hsd (stl δ b) s (√t * p.1 + √(1 - t) * p.2) - 1) ^ 2) (g1.prod g1) :=
    Integrable.of_bound (mf.comp (by fun_prop : Measurable fun p : ℝ × ℝ => √t * p.1 + √(1 - t) * p.2)).aestronglyMeasurable (δ ^ 2) (Eventually.of_forall fun p => bd2 _)
  exact integral_mono (i1.const_mul _) i2.integral_prod_left pt

/-- Quadratic lower bound for `x log x + 1 - x`. -/
theorem kl_quad {M : ℝ} (hx : 0 < x) (h : x ≤ M) (hM : 1 ≤ M) : (x - 1) ^ 2 / (2 * M) ≤ klFun x := by
  rw [klFun_apply]
  rcases le_total 1 x with h1 | h1
  · have l := Real.le_log_one_add_of_nonneg (show 0 ≤ x - 1 by linarith)
    rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring] at l
    have k := mul_le_mul_of_nonneg_left l hx.le
    have e : x * (2 * (x - 1) / (x + 1)) + 1 - x = (x - 1) ^ 2 / (x + 1) := by field_simp; ring
    have : (x - 1) ^ 2 / (2 * M) ≤ (x - 1) ^ 2 / (x + 1) := div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith
  · have l := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_inv₀ hx).mpr h1))
    rw [Real.sinh_log (inv_pos.mpr hx), Real.log_inv, inv_inv] at l
    have k := mul_le_mul_of_nonneg_left l hx.le
    have e : x * ((x⁻¹ - x) / 2) = (1 - x ^ 2) / 2 := by field_simp
    have : (x - 1) ^ 2 / (2 * M) ≤ (x - 1) ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    nlinarith

/-- **The entropy at `3/4` is at least `J_b(1/2) / (8 (1 + δ))`.** -/
theorem stl_psi (h0 : 0 < δ) (h1 : δ < 1) : Jst δ b (1 / 2) / (8 * (1 + δ)) ≤ Psi dU (U1 (stl δ b)) (3 / 4) := by
  have R := stl_rng (b := b) h0 (show (3:ℝ) / 4 ≤ 1 by norm_num)
  have mh : Measurable (hsd (stl δ b) (3 / 4)) := (continuous_iff_continuousAt.mpr fun x => (stl_der (by norm_num) x).continuousAt).measurable
  have v := stl_var (b := b) h0 (t := 2 / 3) (s := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ) / 3 * (3 / 4) = 1 / 2 by norm_num, stl_sq (by norm_num) (by norm_num)] at v
  have e : Psi dU (U1 (stl δ b)) (3 / 4) = ∫ x, klFun (hsd (stl δ b) (3 / 4) x) ∂g1 := by
    unfold Psi dU; rw [integral_dirac]; rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 1 - δ) (b := 1 + δ)).exists_bound_of_continuousOn continuous_klFun.continuousOn
  have i : Integrable (fun x => klFun (hsd (stl δ b) (3 / 4) x)) g1 := Integrable.of_bound (measurable_klFun.comp mh).aestronglyMeasurable B (Eventually.of_forall fun x => hB _ (R x))
  have j : Integrable (fun x => (hsd (stl δ b) (3 / 4) x - 1) ^ 2) g1 := Integrable.of_bound ((mh.sub_const 1).pow_const 2).aestronglyMeasurable (δ ^ 2) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(R x).1], by linarith [(R x).2]⟩) 2)
  have m := integral_mono (j.div_const (2 * (1 + δ))) i fun x => kl_quad (by linarith [(R x).1]) (R x).2 (by linarith)
  rw [integral_div] at m
  rw [e]
  refine le_trans ?_ m
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `J_b(1/2)` dominates `J_b(1/4)` for large `b`. -/
theorem stl_gap (h0 : 0 < δ) (K : ℝ) : ∀ᶠ b in atTop, K * Jst δ b (1 / 4) ≤ Jst δ b (1 / 2) := by
  have lim : Tendsto (fun b : ℝ => Real.exp (2 / 45 * b ^ 2)) atTop atTop := Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
  filter_upwards [lim.eventually_ge_atTop (4 * |K|)] with b hb
  have pi := Real.pi_pos
  set E := Real.exp (-(4 / 9 * b ^ 2)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have a1 : Jst δ b (1 / 4) ≤ δ ^ 2 / Real.pi * (2 * E) := by
    have x1 : Real.exp (-(b ^ 2 / (2 + 1 / 4))) = E := by rw [hE]; congr 1; ring
    have x2 : Real.exp (-(b ^ 2 / (2 - 1 / 4))) ≤ E := Real.exp_le_exp.mpr (by rw [show b ^ 2 / (2 - 1 / 4) = 4 / 7 * b ^ 2 by ring]; nlinarith [sq_nonneg b])
    have r : 1 ≤ √(4 - (1 / 4 : ℝ) ^ 2) := Real.one_le_sqrt.mpr (by norm_num)
    have : δ ^ 2 / (Real.pi * √(4 - (1 / 4 : ℝ) ^ 2)) ≤ δ ^ 2 / Real.pi := div_le_div_of_nonneg_left (sq_nonneg _) pi (by nlinarith)
    unfold Jst
    exact mul_le_mul this (by linarith) (by positivity) (by positivity)
  have a2 : δ ^ 2 / Real.pi * (1 / 2 * (Real.exp (2 / 45 * b ^ 2) * E)) ≤ Jst δ b (1 / 2) := by
    have x1 : Real.exp (-(b ^ 2 / (2 + 1 / 2))) = Real.exp (2 / 45 * b ^ 2) * E := by rw [hE, ← Real.exp_add]; congr 1; ring
    have r : √(4 - (1 / 2 : ℝ) ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have r0 : 0 < √(4 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have : δ ^ 2 / Real.pi * (1 / 2) ≤ δ ^ 2 / (Real.pi * √(4 - (1 / 2 : ℝ) ^ 2)) := by
      rw [div_mul_div_comm, mul_one]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    unfold Jst
    rw [← mul_assoc, x1]
    exact mul_le_mul this (by linarith [Real.exp_pos (-(b ^ 2 / (2 - 1 / 2)))]) (by positivity) (by positivity)
  have J0 : 0 ≤ Jst δ b (1 / 4) := by unfold Jst; positivity
  have c0 : 0 ≤ δ ^ 2 / Real.pi := by positivity
  calc K * Jst δ b (1 / 4) ≤ |K| * Jst δ b (1 / 4) := mul_le_mul_of_nonneg_right (le_abs_self K) J0
    _ ≤ |K| * (δ ^ 2 / Real.pi * (2 * E)) := mul_le_mul_of_nonneg_left a1 (abs_nonneg K)
    _ = δ ^ 2 / Real.pi * (1 / 2 * (4 * |K| * E)) := by ring
    _ ≤ δ ^ 2 / Real.pi * (1 / 2 * (Real.exp (2 / 45 * b ^ 2) * E)) := by gcongr
    _ ≤ _ := a2
end Full
