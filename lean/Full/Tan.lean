import Full.Op
/-! Rotation invariance of the prior and an identity for the gradient of the log likelihood. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Generator of the rotation in the plane of `a` and `b`. -/
def jg (a b v : E) : E := ⟪v, a⟫ • b - ⟪v, b⟫ • a
/-- Rotation in the plane of `a` and `b`. -/
def rv (a b : E) (θ : ℝ) (v : E) : E := v + ((Real.cos θ - 1) • (⟪v, a⟫ • a + ⟪v, b⟫ • b) + Real.sin θ • jg a b v)

theorem rv_norm {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (θ : ℝ) (v : E) : ‖rv a b θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have h1 := Real.sin_sq_add_cos_sq θ
  simp only [rv, jg, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hba, real_inner_comm v a, real_inner_comm v b]
  linear_combination (⟪v, a⟫ ^ 2 + ⟪v, b⟫ ^ 2) * h1

/-- The rotation as an isometry. -/
def ri' {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (θ : ℝ) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometry.toLinearIsometryEquiv (F := E)
    { toFun := rv a b θ
      map_add' := fun v w => by simp only [rv, jg, inner_add_left, add_smul, smul_add, smul_sub]; abel
      map_smul' := fun c v => by
        simp only [rv, jg, real_inner_smul_left, smul_add, smul_sub, smul_smul, RingHom.id_apply]
        congr 1; congr 1
        · congr 1 <;> (congr 1; ring)
        · congr 1 <;> (congr 1; ring)
      norm_map' := rv_norm ha hb hab θ } rfl

theorem ri'_apply {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (θ : ℝ) (v : E) : ri' ha hb hab θ v = rv a b θ v := rfl

theorem rv_deriv (a b : E) (θ : ℝ) (v : E) : HasDerivAt (fun θ => rv a b θ v) ((-Real.sin θ) • (⟪v, a⟫ • a + ⟪v, b⟫ • b) + Real.cos θ • jg a b v) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).sub_const 1).smul_const (⟪v, a⟫ • a + ⟪v, b⟫ • b)
  have h2 := (Real.hasDerivAt_sin θ).smul_const (jg a b v)
  exact (h1.add h2).const_add v

/-- Data of a smooth log likelihood. -/
structure Gr (W : E → ℝ) (G : E → E) (B : ℝ) : Prop where
  d : ∀ v, HasFDerivAt W (innerSL ℝ (G v)) v
  mG : Measurable G
  bW : ∀ v, ‖v‖ = 1 → |W v| ≤ B
  bG : ∀ v, ‖v‖ = 1 → ‖G v‖ ≤ B

variable {W : E → ℝ} {G : E → E} {B : ℝ}

theorem Gr.cont (g : Gr W G B) : Continuous W := continuous_iff_continuousAt.mpr fun v => (g.d v).continuousAt

theorem Gr.rot (g : Gr W G B) (hρ : Sph ρ) (hr : Ex.Rot ρ) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ∫ v, Real.exp (W v) * ⟪G v, jg a b v⟫ ∂ρ = 0 := by
  have := hρ.prob
  set F : ℝ → E → ℝ := fun θ v => Real.exp (W (rv a b θ v)) with hF
  set F' : ℝ → E → ℝ := fun θ v => Real.exp (W (rv a b θ v)) * ⟪G (rv a b θ v), (-Real.sin θ) • (⟪v, a⟫ • a + ⟪v, b⟫ • b) + Real.cos θ • jg a b v⟫ with hF'
  have mr (θ : ℝ) : Measurable (rv a b θ) := by unfold rv jg; fun_prop
  have mF (θ : ℝ) : Measurable (F θ) := Real.measurable_exp.comp (g.cont.measurable.comp (mr θ))
  have mF' (θ : ℝ) : Measurable (F' θ) := (mF θ).mul ((g.mG.comp (mr θ)).inner (by unfold jg; fun_prop))
  have B0 : 0 ≤ B := (abs_nonneg _).trans (g.bW a ha)
  have hv1 (v : E) (hv : ‖v‖ = 1) (θ : ℝ) : ‖(-Real.sin θ) • (⟪v, a⟫ • a + ⟪v, b⟫ • b) + Real.cos θ • jg a b v‖ ≤ 4 := by
    have n1 : ‖⟪v, a⟫ • a‖ ≤ 1 := by rw [norm_smul, ha, mul_one]; exact (abs_real_inner_le_norm _ _).trans (by rw [hv, ha]; norm_num)
    have n2 : ‖⟪v, b⟫ • b‖ ≤ 1 := by rw [norm_smul, hb, mul_one]; exact (abs_real_inner_le_norm _ _).trans (by rw [hv, hb]; norm_num)
    have n3 : ‖⟪v, a⟫ • b‖ ≤ 1 := by rw [norm_smul, hb, mul_one]; exact (abs_real_inner_le_norm _ _).trans (by rw [hv, ha]; norm_num)
    have n4 : ‖⟪v, b⟫ • a‖ ≤ 1 := by rw [norm_smul, ha, mul_one]; exact (abs_real_inner_le_norm _ _).trans (by rw [hv, hb]; norm_num)
    have s1 : ‖(-Real.sin θ) • (⟪v, a⟫ • a + ⟪v, b⟫ • b)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)).trans ((norm_add_le _ _).trans (by linarith))
    have s2 : ‖Real.cos θ • jg a b v‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans ((norm_sub_le _ _).trans (by linarith))
    exact (norm_add_le _ _).trans (by linarith)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (F := F) (F' := F') (x₀ := 0) (s := univ) (bound := fun _ => Real.exp B * (B * 4)) univ_mem
    (Eventually.of_forall fun θ => (mF θ).aestronglyMeasurable)
    (Integrable.of_bound (mF 0).aestronglyMeasurable (Real.exp B) (hρ.nm.mono fun v hv => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (g.bW _ (by rw [rv_norm ha hb hab, hv])))))
    (mF' 0).aestronglyMeasurable
    (hρ.nm.mono fun v hv θ _ => by
      have h1 : ‖rv a b θ v‖ = 1 := by rw [rv_norm ha hb hab, hv]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (g.bW _ h1))) ?_ (norm_nonneg _) (Real.exp_pos _).le
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (g.bG _ h1) (hv1 v hv θ) (norm_nonneg _) B0))
    (integrable_const _)
    (Eventually.of_forall fun v θ _ => by
      have h1 := (g.d (rv a b θ v)).comp_hasDerivAt θ (rv_deriv a b θ v)
      exact h1.exp)).2
  have hc (θ : ℝ) : ∫ v, F θ v ∂ρ = ∫ v, Real.exp (W v) ∂ρ := by
    have h1 := hr (ri' ha hb hab θ)
    have h2 : ∫ v, Real.exp (W v) ∂(ρ.map (ri' ha hb hab θ)) = ∫ v, F θ v ∂ρ :=
      integral_map (ri' ha hb hab θ).continuous.measurable.aemeasurable (Real.measurable_exp.comp g.cont.measurable).aestronglyMeasurable
    rw [← h2, h1]
  have h0 : ∫ v, F' 0 v ∂ρ = 0 := hd.unique (by simp_rw [hc]; exact hasDerivAt_const _ _)
  rw [← h0]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hF', rv, Real.cos_zero, Real.sin_zero, sub_self, zero_smul, add_zero, neg_zero, zero_add, one_smul]

/-- **Balance of the gradient.** -/
theorem Gr.bal (g : Gr W G B) (hρ : Sph ρ) (hr : Ex.Rot ρ) (a : E) :
    Integrable (fun v => Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v)) ρ ∧ ∫ v, Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v) ∂ρ = 0 := by
  have := hρ.prob
  have mW : Measurable fun v => Real.exp (W v) := Real.measurable_exp.comp g.cont.measurable
  have i (a : E) : Integrable (fun v => Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v)) ρ := by
    have m1 : Measurable fun v => ⟪G v, a⟫ := g.mG.inner measurable_const
    have mm : Measurable (fun v => Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v)) :=
      mW.smul (((by fun_prop : Measurable fun v : E => ⟪v, a⟫).smul g.mG).sub (m1.smul measurable_id))
    refine Integrable.of_bound mm.aestronglyMeasurable (Real.exp B * (‖a‖ * B + B * ‖a‖)) (hρ.nm.mono fun v hv => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (g.bW _ hv))) ?_ (norm_nonneg _) (Real.exp_pos _).le
    have gb := g.bG v hv
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul])) gb (norm_nonneg _) (norm_nonneg _)
    · rw [norm_smul, hv, mul_one]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right gb (norm_nonneg _))
  refine ⟨i a, ?_⟩
  -- unit vectors first
  have unit (a : E) (ha : ‖a‖ = 1) : ∫ v, Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v) ∂ρ = 0 := by
    refine ext_inner_right ℝ fun b => ?_
    rw [inner_zero_left, real_inner_comm, ← integral_inner (i a)]
    simp_rw [real_inner_comm _ b]
    have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    set b' := b - ⟪b, a⟫ • a with hb'
    have e1 (v : E) : ⟪Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v), b⟫ = Real.exp (W v) * ⟪G v, jg a b' v⟫ := by
      simp only [jg, hb', real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
      ring
    simp_rw [e1]
    by_cases h0 : b' = 0
    · rw [h0]
      have : ∀ v : E, jg a 0 v = 0 := fun v => by simp [jg]
      simp [this]
    · have n0 : ‖b'‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      have ho : ⟪a, b'⟫ = 0 := by
        simp only [hb', inner_sub_right, real_inner_smul_right, haa, mul_one, real_inner_comm b a, sub_self]
      have h1 := g.rot hρ hr ha (b := ‖b'‖⁻¹ • b') (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]) (by rw [real_inner_smul_right, ho, mul_zero])
      have e2 (v : E) : Real.exp (W v) * ⟪G v, jg a b' v⟫ = ‖b'‖ * (Real.exp (W v) * ⟪G v, jg a (‖b'‖⁻¹ • b') v⟫) := by
        simp only [jg, real_inner_smul_right, inner_sub_right]
        field_simp
      simp_rw [e2]
      rw [integral_const_mul, h1, mul_zero]
  by_cases h0 : a = 0
  · subst h0; simp
  · have n0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have h1 := unit (‖a‖⁻¹ • a) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
    have e2 (v : E) : Real.exp (W v) • (⟪v, a⟫ • G v - ⟪G v, a⟫ • v) = ‖a‖ • (Real.exp (W v) • (⟪v, ‖a‖⁻¹ • a⟫ • G v - ⟪G v, ‖a‖⁻¹ • a⟫ • v)) := by
      simp only [real_inner_smul_right, smul_sub, smul_smul]
      congr 2 <;> field_simp
    simp_rw [e2]
    rw [integral_smul, h1, smul_zero]

end Full
