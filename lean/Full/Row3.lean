import Full.Row2
/-! Fresh rows tested with functions of quadratic growth. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ}

/-- Locally Lipschitz functions of quadratic growth. -/
structure Qd (ψ : S → ℝ → ℝ) (K L : ℝ) : Prop where
  K0 : 0 ≤ K
  L0 : 0 ≤ L
  z : ∀ m, |ψ m 0| ≤ K
  lip : ∀ m u w, |ψ m u - ψ m w| ≤ L * (1 + |u| + |w|) * |u - w|
  meas : Measurable (Function.uncurry ψ)

theorem clip_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ |x| := by
  have h := clip_lip R x 0
  have h0 : clip R 0 = 0 := by unfold clip; rw [min_eq_right hR, max_eq_right (by linarith)]
  rwa [h0, sub_zero, sub_zero] at h

theorem clip_id {R x : ℝ} (h : |x| ≤ R) : clip R x = x := by
  have := abs_le.mp h
  unfold clip; rw [min_eq_right this.2, max_eq_right this.1]

variable {ψ : S → ℝ → ℝ} {K L : ℝ}

theorem Qd.bd (q : Qd ψ K L) (m : S) (u : ℝ) : |ψ m u| ≤ K + 2 * L * (1 + u ^ 2) := by
  have h1 := q.lip m u 0
  have h2 := q.z m
  have h3 : |ψ m u| ≤ |ψ m u - ψ m 0| + |ψ m 0| := by have := abs_add_le (ψ m u - ψ m 0) (ψ m 0); rwa [sub_add_cancel] at this
  rw [abs_zero, add_zero, sub_zero] at h1
  have h4 : (1 + |u|) * |u| ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_abs u, sq_nonneg (|u| - 1), abs_nonneg u]
  have := mul_le_mul_of_nonneg_left h4 q.L0
  linarith

theorem Qd.bl (q : Qd ψ K L) {R : ℝ} (hR : 0 ≤ R) (m : S) : BL (fun u => ψ m (clip R u)) (K + 2 * L * (1 + R ^ 2)) (L * (1 + 2 * R)) := by
  have L0 := q.L0
  refine ⟨fun u => (q.bd m _).trans ?_, fun u w => (q.lip m _ _).trans ?_⟩
  · have := pow_le_pow_left₀ (abs_nonneg _) (clip_bd hR u) 2
    rw [sq_abs] at this
    have := mul_le_mul_of_nonneg_left this L0
    linarith
  · refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ L0) (clip_lip R u w) (abs_nonneg _) (by positivity)
    have := clip_bd hR u; have := clip_bd hR w; linarith

theorem Qd.err (q : Qd ψ K L) {R : ℝ} (hR : 1 ≤ R) (m : S) (u : ℝ) : |ψ m u - ψ m (clip R u)| ≤ 6 * L / R ^ 2 * u ^ 4 := by
  have R0 : 0 < R := by linarith
  have L0 := q.L0
  rcases le_total |u| R with h | h
  · rw [clip_id h, sub_self, abs_zero]; positivity
  · refine (q.lip m _ _).trans ?_
    have a1 := clip_abs R0.le u
    have a2 : |u - clip R u| ≤ 2 * |u| := (abs_sub _ _).trans (by linarith)
    have a3 : 1 + |u| + |clip R u| ≤ 3 * |u| := by linarith
    have a4 : L * (1 + |u| + |clip R u|) * |u - clip R u| ≤ L * (3 * |u|) * (2 * |u|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a3 L0) a2 (abs_nonneg _) (by positivity)
    refine a4.trans ?_
    have a5 : R ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ R0.le h 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e : L * (3 * |u|) * (2 * |u|) = 6 * L * u ^ 2 := by rw [← sq_abs u]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ 6 * L * u ^ 2)
    linarith

theorem lm_int (T : Tam h c C Λ) [IsProbabilityMeasure π] (mh : Measurable (Function.uncurry h)) {B : ℝ} (mψ : Measurable (Function.uncurry ψ)) (hψ : ∀ m u, |ψ m u| ≤ B * (1 + u ^ 4)) (hp : p ≤ 1) :
    Integrable (fun q : S × ℝ => gm (h q.1) p (√p * q.2) * ψ q.1 (√p * q.2)) (π.prod g1) ∧ |lm π h p ψ| ≤ C * |B| * (1 + m4) := by
  obtain ⟨m₀⟩ := mark_nonempty π
  have hC := (T.bl m₀).nn
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr hp
  have mF : Measurable fun q : S × ℝ => gm (h q.1) p (√p * q.2) * ψ q.1 (√p * q.2) :=
    ((gmm_meas mh p).mul mψ).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))
  have j : Integrable (fun q : S × ℝ => C * (|B| * (1 + q.2 ^ 4))) (π.prod g1) := (((integrable_const 1).fun_add (m4_int.comp_snd π)).const_mul _).const_mul _
  have pt (q : S × ℝ) : ‖gm (h q.1) p (√p * q.2) * ψ q.1 (√p * q.2)‖ ≤ C * (|B| * (1 + q.2 ^ 4)) := by
    rw [norm_mul]
    refine mul_le_mul (avg_bd fun v => (T.bl q.1).bd _) ((hψ _ _).trans ?_) (norm_nonneg _) hC
    have a1 : (√p * q.2) ^ 4 ≤ q.2 ^ 4 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (Real.sqrt_nonneg _) s1)
    have a2 : 0 ≤ 1 + (√p * q.2) ^ 4 := by positivity
    exact (mul_le_mul_of_nonneg_right (le_abs_self B) a2).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  refine ⟨j.mono' mF.aestronglyMeasurable (Eventually.of_forall pt), ?_⟩
  have := norm_integral_le_of_norm_le j (Eventually.of_forall pt)
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) (m4_int.comp_snd π)]
  have : ∫ q : S × ℝ, q.2 ^ 4 ∂(π.prod g1) = m4 := by rw [integral_prod _ (m4_int.comp_snd π)]; simp [m4]
  rw [this]; simp; ring

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fourth moment of the posterior mean along a fresh row. -/
theorem Tam.row_four (T : Tam h c C Λ) (ch : Chan π h) {σ : Measure E} (hσ : Sph σ) :
    Integrable (fun y : S × E => (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4) (rw1 E ch).P ∧
      ∫ y : S × E, (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 ∂(rw1 E ch).P ≤ C * m4 := by
  have := ch.prob
  have := hσ.prob
  obtain ⟨f1, f2, f3⟩ := four_law (π := π) hσ
  have mw : Measurable fun y : S × E => ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := measurable_snd.inner ((rw1 E ch).po_mn_meas σ)
  have me : Measurable fun y : S × E => (rw1 E ch).ev σ y := (rw1 E ch).ev_meas σ
  have pt : ∀ᵐ y : S × E ∂(π.prod (stdGaussian E)), (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 ≤ C * ∫ v, ⟪y.2, v⟫ ^ 4 ∂σ :=
    f3.mono fun y hy => T.po_mean_four ch hσ hy
  have nn (y : S × E) : 0 ≤ (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 := mul_nonneg ((rw1 E ch).ev_nn _ _) (by positivity)
  have i : Integrable (fun y : S × E => (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4) (π.prod (stdGaussian E)) :=
    (f1.const_mul C).mono' (me.mul (mw.pow_const 4)).aestronglyMeasurable (pt.mono fun y hy => by rw [Real.norm_of_nonneg (nn y)]; exact hy)
  refine ⟨i, (integral_mono_ae i (f1.const_mul C) pt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, f2]

end

theorem tri3 {a b l d x1 x2 r s : ℝ} (h1 : |a - b| ≤ x1) (h2 : |b - l| ≤ r) (h3 : |d| ≤ x2) (h : x1 + x2 + r ≤ s) : |a - (d + l)| ≤ s := by
  have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

/-- Values of the scalar conditional mean. -/
theorem Smo.rg_abs (T : Smo h h1 h2 c C Λ) (h0 : 0 ≤ p) (hp : p ≤ 1) : ∃ B, 0 ≤ B ∧ ∀ m u, |rg h h1 p m u| ≤ |u| + B := by
  obtain ⟨Kr, Kr0, hKr⟩ := T.sc_bl
  refine ⟨Kr, Kr0, fun m u => (abs_add_le _ _).trans (add_le_add le_rfl ?_)⟩
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ((hKr p m).1.bd _)

/-- **Quadratic tests of the mark and the posterior mean along a fresh row.** -/
theorem Smo.row_quad (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) (q : Qd ψ K L) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (σ : Measure E), Sph σ →
      |∫ y, (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ∂(rw1 E ch).P - lm π h p fun m u => ψ m (rg h h1 p m u)| ≤ ε + A * dv σ p := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have hC := (T.bl m₀).nn
  have L0 := q.L0
  have n4 := m4_nn
  obtain ⟨B, B0, hB⟩ := T.rg_abs h0 hp
  set B' := 8 * (1 + B ^ 4) with hB'
  have B0' : 0 ≤ B' := by positivity
  have rg4 (m : S) (u : ℝ) : rg h h1 p m u ^ 4 ≤ B' * (1 + u ^ 4) := by
    have a1 : rg h h1 p m u ^ 4 = |rg h h1 p m u| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    have a2 := pow_le_pow_left₀ (abs_nonneg _) (hB m u) 4
    have a3 := four_add |u| B
    have a4 : |u| ^ 4 = u ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [a4] at a3
    rw [a1, hB']
    nlinarith [mul_nonneg (by positivity : 0 ≤ B ^ 4) (by positivity : 0 ≤ u ^ 4)]
  set W := 6 * L * (C * m4 + C * B' * (1 + m4)) with hW
  have W0 : 0 ≤ W := by positivity
  set R := max 1 √((W + 1) / (ε / 2)) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  have R2 : W / R ^ 2 ≤ ε / 2 := by
    have : (W + 1) / (ε / 2) ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ (W + 1) / (ε / 2))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rw [div_le_iff₀ (by positivity)] at this ⊢
    linarith
  have mψR : Measurable (Function.uncurry fun m u => ψ m (clip R u)) := q.meas.comp (measurable_fst.prodMk ((clip_bl R0.le).meas.comp measurable_snd))
  obtain ⟨A, hA, H⟩ := T.row_test ch h0 hp (ψ := fun m u => ψ m (clip R u)) (fun m => q.bl R0.le m) mψR (half_pos hε)
  refine ⟨A, hA, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  obtain ⟨i4, b4⟩ := T.row_four ch hσ
  have mw : Measurable fun y : S × E => ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := measurable_snd.inner ((rw1 E ch).po_mn_meas σ)
  have me : Measurable fun y : S × E => (rw1 E ch).ev σ y := (rw1 E ch).ev_meas σ
  have en (y : S × E) : 0 ≤ (rw1 E ch).ev σ y := (rw1 E ch).ev_nn _ _
  have m1 : Measurable fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ := me.mul (q.meas.comp (measurable_fst.prodMk mw))
  have m2 : Measurable fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 (clip R ⟪y.2, mn ((rw1 E ch).po σ y)⟫) := me.mul (mψR.comp (measurable_fst.prodMk mw))
  have pt (y : S × E) : ‖(rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ - (rw1 E ch).ev σ y * ψ y.1 (clip R ⟪y.2, mn ((rw1 E ch).po σ y)⟫)‖ ≤
      6 * L / R ^ 2 * ((rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4) := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (en y)]
    exact (mul_le_mul_of_nonneg_left (q.err R1 y.1 _) (en y)).trans (le_of_eq (by ring))
  have i2 : Integrable (fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 (clip R ⟪y.2, mn ((rw1 E ch).po σ y)⟫)) (rw1 E ch).P :=
    (((rw1 E ch).ev_int hσ).mul_const (K + 2 * L * (1 + R ^ 2))).mono' m2.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [norm_mul, Real.norm_of_nonneg (en y)]; exact mul_le_mul_of_nonneg_left ((q.bl R0.le y.1).bd _) (en y))
  have idf : Integrable (fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫ - (rw1 E ch).ev σ y * ψ y.1 (clip R ⟪y.2, mn ((rw1 E ch).po σ y)⟫)) (rw1 E ch).P :=
    (i4.const_mul _).mono' (m1.sub m2).aestronglyMeasurable (Eventually.of_forall pt)
  have i1 : Integrable (fun y : S × E => (rw1 E ch).ev σ y * ψ y.1 ⟪y.2, mn ((rw1 E ch).po σ y)⟫) (rw1 E ch).P :=
    (idf.fun_add i2).congr (Eventually.of_forall fun y => by simp only; ring)
  have s1 := norm_integral_le_of_norm_le (i4.const_mul (6 * L / R ^ 2)) (Eventually.of_forall pt)
  have c4 : ∫ y : S × E, 6 * L / R ^ 2 * ((rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4) ∂(rw1 E ch).P =
      6 * L / R ^ 2 * ∫ y : S × E, (rw1 E ch).ev σ y * ⟪y.2, mn ((rw1 E ch).po σ y)⟫ ^ 4 ∂(rw1 E ch).P := integral_const_mul _ _
  rw [integral_sub i1 i2, Real.norm_eq_abs] at s1
  have s1' := (s1.trans (le_of_eq c4)).trans (mul_le_mul_of_nonneg_left b4 (by positivity))
  have s2 := H E σ hσ
  -- the scalar law
  have mr := T.rg_meas p
  have mD : Measurable (Function.uncurry fun m u => ψ m (rg h h1 p m u) - ψ m (clip R (rg h h1 p m u))) :=
    (q.meas.comp (measurable_fst.prodMk mr)).sub (mψR.comp (measurable_fst.prodMk mr))
  have bD (m : S) (u : ℝ) : |ψ m (rg h h1 p m u) - ψ m (clip R (rg h h1 p m u))| ≤ 6 * L / R ^ 2 * B' * (1 + u ^ 4) := by
    refine (q.err R1 m _).trans ?_
    rw [mul_assoc _ B']
    exact mul_le_mul_of_nonneg_left (rg4 m u) (by positivity)
  have bC (m : S) (u : ℝ) : |ψ m (clip R (rg h h1 p m u))| ≤ (K + 2 * L * (1 + R ^ 2)) * (1 + u ^ 4) := by
    have u4 : 0 ≤ u ^ 4 := by positivity
    exact ((q.bl R0.le m).bd _).trans (le_mul_of_one_le_right (q.bl R0.le m).nn (by linarith))
  have mr' : Measurable fun q : S × ℝ => (q.1, rg h h1 p q.1 q.2) := measurable_fst.prodMk mr
  obtain ⟨j1, j2⟩ := lm_int (π := π) T.toTam T.m0 mD bD hp
  obtain ⟨j3, -⟩ := lm_int (π := π) T.toTam T.m0 (ψ := fun m u => ψ m (clip R (rg h h1 p m u))) (mψR.comp mr') bC hp
  have e1 : lm π h p (fun m u => ψ m (rg h h1 p m u)) = lm π h p (fun m u => ψ m (rg h h1 p m u) - ψ m (clip R (rg h h1 p m u))) + lm π h p fun m u => ψ m (clip R (rg h h1 p m u)) := by
    unfold lm
    rw [← integral_add j1 j3]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)
  rw [abs_of_nonneg (by positivity : 0 ≤ 6 * L / R ^ 2 * B')] at j2
  have e2 : 6 * L / R ^ 2 * (C * m4) + C * (6 * L / R ^ 2 * B') * (1 + m4) = W / R ^ 2 := by rw [hW]; ring
  rw [e1]
  exact tri3 s1' s2 j2 (by linarith)

end Full
