import Full.Gi1
import Full.Fb3
/-! **Weighted averages of one fresh row**, for integrable functions, and continuity of Gaussian averages in the variance. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {C Λ ε η q r : ℝ}

theorem mix_mp (h0 : 0 ≤ q) (h1 : q ≤ 1) : MeasurePreserving (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (g1.prod g1) g1 := ⟨by fun_prop, g1_mix h0 h1⟩

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : Measure E} {w : E → ℝ}

/-- The product of a standard normal vector with a random unit vector is standard normal. -/
theorem in_mp (hσ : Sph σ) : MeasurePreserving (fun p : E × E => ⟪p.1, p.2⟫) ((stdGaussian E).prod σ) g1 := by
  have := hσ.prob
  have m0 : Measurable fun p : E × E => ⟪p.1, p.2⟫ := by fun_prop
  refine ⟨m0, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  rw [lintegral_map mF m0]
  refine (lintegral_prod_symm (fun p : E × E => F ⟪p.1, p.2⟫) (mF.comp m0).aemeasurable).trans ?_
  have e : ∀ᵐ v ∂σ, ∫⁻ x, F ⟪x, v⟫ ∂(stdGaussian E) = ∫⁻ b, F b ∂g1 := hσ.nm.mono fun v hv => by
    rw [show (g1 : Measure ℝ) = gaussianReal 0 1 from rfl, ← inner_law hv, lintegral_map mF (by fun_prop)]
  rw [lintegral_congr_ae e]; simp

theorem in_law' (m : E) : (stdGaussian E).map (fun x => ⟪x, m⟫) = g1.map fun b => ‖m‖ * b := by
  have m0 : Measurable fun x : E => ⟪x, m⟫ := by fun_prop
  have m1 : Measurable fun b : ℝ => ‖m‖ * b := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := stdGaussian E) m0.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := g1) m1.aemeasurable
  refine Measure.ext fun s hs => ?_
  have mi : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  rw [← measureReal_eq_measureReal_iff, ← integral_indicator_one hs, ← integral_indicator_one hs, integral_map m0.aemeasurable mi.aestronglyMeasurable,
    integral_map m1.aemeasurable mi.aestronglyMeasurable]
  exact inner_any m mi

theorem mv_mp {m : E} (hm : ‖m‖ ≤ 1) : MeasurePreserving (fun p : E × ℝ => ⟪p.1, m⟫ + √(1 - ‖m‖ ^ 2) * p.2) ((stdGaussian E).prod g1) g1 := by
  have m0 : Measurable fun x : E => ⟪x, m⟫ := by fun_prop
  have m1 : Measurable fun b : ℝ => ‖m‖ * b := by fun_prop
  have a := in_law' m
  have c := Measure.map_prod_map (stdGaussian E) g1 (f := fun x => ⟪x, m⟫) (g := id) m0 measurable_id
  have c' := Measure.map_prod_map g1 g1 (f := fun b => ‖m‖ * b) (g := id) m1 measurable_id
  rw [a, c'] at c
  have m2 : Measurable fun p : ℝ × ℝ => p.1 + √(1 - ‖m‖ ^ 2) * p.2 := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  have d := congrArg (Measure.map fun p : ℝ × ℝ => p.1 + √(1 - ‖m‖ ^ 2) * p.2) c
  rw [Measure.map_map m2 (m1.prodMap measurable_id), Measure.map_map m2 (m0.prodMap measurable_id)] at d
  have g := g1_mix (sq_nonneg ‖m‖) (pow_le_one₀ (norm_nonneg m) hm)
  rw [Real.sqrt_sq (norm_nonneg m)] at g
  exact d.symm.trans g

end

/-- **Weighted averages**, in mean, for integrable functions. -/
theorem wgap1 (mf : Measurable f) (hf : Integrable f g1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (σ : Measure E), Sph σ → ∀ w : E → ℝ, Measurable w → (∀ v, |w v| ≤ 1) →
      Integrable (fun x => ∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) (stdGaussian E) ∧
      ∫ x, |∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫| ∂(stdGaussian E) ≤ η + A * dv σ (‖mn σ‖ ^ 2) := by
  obtain ⟨g, C, Λ, hg, near⟩ := bl_near hf (show 0 < η / 4 by positivity)
  have B0 : 0 ≤ C * Λ := mul_nonneg hg.nn hg.nn'
  set ε := η ^ 2 / (36 * (C * Λ + 1)) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨9 * (C * Λ) / (4 * ε) / η, by positivity, fun E _ _ _ _ _ σ hσ w mw bw => ?_⟩
  have := hσ.prob
  have mg := hg.meas
  have ig : Integrable g g1 := Integrable.of_bound mg.aestronglyMeasurable C (Eventually.of_forall hg.bd)
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hσ.ball
  have id' : Integrable (fun x => |f x - g x|) g1 := (int_sub hf ig).abs
  have md : Measurable fun x => |f x - g x| := (mf.sub mg).abs
  have a1 := in_mp hσ
  have a2 := mv_mp m1
  have k1 : Integrable (fun p : E × E => f ⟪p.1, p.2⟫) ((stdGaussian E).prod σ) := a1.integrable_comp_of_integrable hf
  have k2 : Integrable (fun p : E × ℝ => f (⟪p.1, m⟫ + √(1 - ‖m‖ ^ 2) * p.2)) ((stdGaussian E).prod g1) := a2.integrable_comp_of_integrable hf
  have k3 : Integrable (fun p : E × E => |f ⟪p.1, p.2⟫ - g ⟪p.1, p.2⟫|) ((stdGaussian E).prod σ) := a1.integrable_comp_of_integrable id'
  have k4 : Integrable (fun p : E × ℝ => |f (⟪p.1, m⟫ + √(1 - ‖m‖ ^ 2) * p.2) - g (⟪p.1, m⟫ + √(1 - ‖m‖ ^ 2) * p.2)|) ((stdGaussian E).prod g1) := a2.integrable_comp_of_integrable id'
  have c3 : ∫ x, ∫ v, |f ⟪x, v⟫ - g ⟪x, v⟫| ∂σ ∂(stdGaussian E) ≤ η / 4 := by
    rw [← integral_prod _ k3]; exact ((mpint a1 md).2).le.trans near
  have c4 : ∫ x, ∫ z, |f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z) - g (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)| ∂g1 ∂(stdGaussian E) ≤ η / 4 := by
    rw [← integral_prod _ k4]; exact ((mpint a2 md).2).le.trans near
  have iw : Integrable w σ := Integrable.of_bound mw.aestronglyMeasurable 1 (Eventually.of_forall bw)
  have w1 : |∫ v, w v ∂σ| ≤ 1 := avg_bd bw
  set U : (ℝ → ℝ) → E → ℝ := fun f x => ∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * gm f (‖m‖ ^ 2) ⟪x, m⟫ with hU
  have mU {f : ℝ → ℝ} (mf : Measurable f) : Measurable (U f) := by
    have s1 : StronglyMeasurable fun p : E × E => w p.2 * f ⟪p.1, p.2⟫ := (by fun_prop : Measurable fun p : E × E => w p.2 * f ⟪p.1, p.2⟫).stronglyMeasurable
    exact s1.integral_prod_right'.measurable.sub (measurable_const.mul ((gm_meas' mf _).comp (by fun_prop)))
  have bU (x : E) : |U g x| ≤ C + C := by
    refine (abs_sub _ _).trans (add_le_add (avg_bd fun v => ?_) ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (bw v)).trans (hg.bd _)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans (avg_bd fun v => hg.bd _)
  have iU : Integrable (U g) (stdGaussian E) := Integrable.of_bound (mU mg).aestronglyMeasurable (C + C) (Eventually.of_forall bU)
  have iU2 : Integrable (fun x => U g x ^ 2) (stdGaussian E) := Integrable.of_bound ((mU mg).pow_const 2).aestronglyMeasurable ((C + C) ^ 2) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bU x) 2)
  have G := wgap hg hσ mw bw ε0
  have L1 : ∫ x, |U g x| ∂(stdGaussian E) ≤ η / 2 + 9 * (C * Λ) / (4 * ε) / η * dv σ (‖m‖ ^ 2) := by
    have b := integral_mono iU.abs ((integrable_const (η / 4)).fun_add (iU2.div_const (4 * (η / 4)))) fun x => lin_abs (x := U g x) (show 0 < η / 4 by positivity)
    have ie : ∫ x, U g x ^ 2 / (4 * (η / 4)) ∂(stdGaussian E) = (∫ x, U g x ^ 2 ∂(stdGaussian E)) / (4 * (η / 4)) := integral_div _ _
    rw [integral_add (integrable_const _) (iU2.div_const _), ie, integral_const, probReal_univ, one_smul] at b
    refine b.trans ?_
    have h1 : ∫ x, U g x ^ 2 ∂(stdGaussian E) ≤ 9 * (C * Λ) * ε + 9 * (C * Λ) / (4 * ε) * dv σ (‖m‖ ^ 2) := G.trans (le_of_eq (by ring))
    have h2 : 9 * (C * Λ) * ε ≤ η ^ 2 / 4 := by
      rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg η]
    have h3 : (∫ x, U g x ^ 2 ∂(stdGaussian E)) / (4 * (η / 4)) ≤ (η ^ 2 / 4 + 9 * (C * Λ) / (4 * ε) * dv σ (‖m‖ ^ 2)) / (4 * (η / 4)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (add_le_add le_rfl h3).trans (le_of_eq ?_)
    field_simp; ring
  have P : ∀ᵐ x ∂(stdGaussian E), |U f x| ≤ |U g x| + (∫ v, |f ⟪x, v⟫ - g ⟪x, v⟫| ∂σ + ∫ z, |f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z) - g (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)| ∂g1) := by
    filter_upwards [k1.prod_right_ae, k2.prod_right_ae, k3.prod_right_ae, k4.prod_right_ae] with x h1 h2 h3 h4
    have g1' : Integrable (fun v => g ⟪x, v⟫) σ := Integrable.of_bound (mg.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun v => hg.bd _)
    have g2' : Integrable (fun z => g (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)) g1 := Integrable.of_bound (mg.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun v => hg.bd _)
    have f1 : Integrable (fun v => w v * f ⟪x, v⟫) σ := h1.bdd_mul mw.aestronglyMeasurable (Eventually.of_forall bw)
    have f1' : Integrable (fun v => w v * g ⟪x, v⟫) σ := g1'.bdd_mul mw.aestronglyMeasurable (Eventually.of_forall bw)
    have e : U f x = U g x + (∫ v, w v * (f ⟪x, v⟫ - g ⟪x, v⟫) ∂σ - (∫ v, w v ∂σ) * ∫ z, (f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z) - g (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)) ∂g1) := by
      have e1 : ∫ v, w v * (f ⟪x, v⟫ - g ⟪x, v⟫) ∂σ = ∫ v, w v * f ⟪x, v⟫ ∂σ - ∫ v, w v * g ⟪x, v⟫ ∂σ := by
        rw [← integral_sub f1 f1']; exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [e1, integral_sub h2 g2']
      simp only [hU, gm]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans (add_le_add ?_ ?_)))
    · refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) h3 (Eventually.of_forall fun v => ?_))
      simp only
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (bw v)
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans abs_integral_le_integral_abs
  have iR : Integrable (fun x => |U g x| + (∫ v, |f ⟪x, v⟫ - g ⟪x, v⟫| ∂σ + ∫ z, |f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z) - g (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)| ∂g1)) (stdGaussian E) :=
    iU.abs.fun_add (k3.integral_prod_left.fun_add k4.integral_prod_left)
  have I : Integrable (U f) (stdGaussian E) := iR.mono' (mU mf).aestronglyMeasurable P
  refine ⟨I, ?_⟩
  have b := integral_mono_ae I.abs iR P
  rw [integral_add iU.abs (k3.integral_prod_left.fun_add k4.integral_prod_left), integral_add k3.integral_prod_left k4.integral_prod_left] at b
  change ∫ x, |U f x| ∂(stdGaussian E) ≤ _
  linarith

theorem gmq_int (hf : Integrable f g1) (h0 : 0 ≤ q) (h1 : q ≤ 1) : Integrable (fun b => gm f q (√q * b)) g1 :=
  ((mix_mp h0 h1).integrable_comp_of_integrable hf).integral_prod_left

/-- **Continuity in the variance**, in mean. -/
theorem gmq (mf : Measurable f) (hf : Integrable f g1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧ ∀ q r : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
    ∫ b, |gm f q (√q * b) - gm f r (√r * b)| ∂g1 ≤ η + A * |q - r| := by
  obtain ⟨g, C, Λ, hg, near⟩ := bl_near hf (show 0 < η / 4 by positivity)
  have mg := hg.meas
  have Λ0 := hg.nn'
  have ig : Integrable g g1 := Integrable.of_bound mg.aestronglyMeasurable C (Eventually.of_forall hg.bd)
  set ε := η / (4 * (Λ + 1)) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨2 * Λ / (4 * ε), by positivity, fun q r q0 q1 r0 r1 => ?_⟩
  have id' : Integrable (fun x => |f x - g x|) g1 := (int_sub hf ig).abs
  have md : Measurable fun x => |f x - g x| := (mf.sub mg).abs
  have D {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : Integrable (fun b => |gm f q (√q * b) - gm g q (√q * b)|) g1 ∧ ∫ b, |gm f q (√q * b) - gm g q (√q * b)| ∂g1 ≤ η / 4 := by
    have a := mix_mp q0 q1
    have k1 : Integrable (fun p : ℝ × ℝ => f (√q * p.1 + √(1 - q) * p.2)) (g1.prod g1) := a.integrable_comp_of_integrable hf
    have k3 : Integrable (fun p : ℝ × ℝ => |f (√q * p.1 + √(1 - q) * p.2) - g (√q * p.1 + √(1 - q) * p.2)|) (g1.prod g1) := a.integrable_comp_of_integrable id'
    have i := (int_sub (gmq_int hf q0 q1) (gmq_int ig q0 q1)).abs
    refine ⟨i, ?_⟩
    have c3 : ∫ x, ∫ z, |f (√q * x + √(1 - q) * z) - g (√q * x + √(1 - q) * z)| ∂g1 ∂g1 ≤ η / 4 := by
      rw [← integral_prod _ k3]; exact ((mpint a md).2).le.trans near
    refine (integral_mono_ae i k3.integral_prod_left ?_).trans c3
    filter_upwards [k1.prod_right_ae] with x h1
    have g2' : Integrable (fun z => g (√q * x + √(1 - q) * z)) g1 := Integrable.of_bound (mg.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun v => hg.bd _)
    have e : gm f q (√q * x) - gm g q (√q * x) = ∫ z, (f (√q * x + √(1 - q) * z) - g (√q * x + √(1 - q) * z)) ∂g1 := by
      rw [integral_sub h1 g2']; rfl
    rw [e]; exact abs_integral_le_integral_abs
  obtain ⟨i1, b1⟩ := D q0 q1
  obtain ⟨i2, b2⟩ := D r0 r1
  have i3 := (int_sub (gmq_int ig q0 q1) (gmq_int ig r0 r1)).abs
  have b3 : ∫ b, |gm g q (√q * b) - gm g r (√r * b)| ∂g1 ≤ 2 * Λ * √|q - r| := by
    have p (b : ℝ) : |gm g q (√q * b) - gm g r (√r * b)| ≤ Λ * √|q - r| * (1 + |b|) := by
      have a1 := gm_q hg r1 q1 (√q * b)
      have a2 := gm_lip hg r (√q * b) (√r * b)
      have a3 : |√q * b - √r * b| ≤ √|q - r| * |b| := by rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (sqrt_diff q0 r0) (abs_nonneg _)
      have a4 := mul_le_mul_of_nonneg_left a3 Λ0
      have := abs_sub_le (gm g q (√q * b)) (gm g r (√q * b)) (gm g r (√r * b))
      nlinarith
    have c := integral_mono i3 (((integrable_const 1).fun_add abs_g1_int).const_mul (Λ * √|q - r|)) p
    rw [integral_const_mul, integral_add (integrable_const _) abs_g1_int, integral_const, probReal_univ, one_smul] at c
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) abs_g1) (show 0 ≤ Λ * √|q - r| by positivity)
    linarith
  have s := lin_sqrt (abs_nonneg (q - r)) ε0
  have e1 : 2 * Λ * ε ≤ η / 2 := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have tri (b : ℝ) : |gm f q (√q * b) - gm f r (√r * b)| ≤ |gm f q (√q * b) - gm g q (√q * b)| + |gm g q (√q * b) - gm g r (√r * b)| + |gm f r (√r * b) - gm g r (√r * b)| := by
    rw [abs_sub_comm (gm f r (√r * b))]
    exact (abs_sub_le _ (gm g r (√r * b)) _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  have t := integral_mono (int_sub (gmq_int hf q0 q1) (gmq_int hf r0 r1)).abs ((i1.fun_add i3).fun_add i2) tri
  rw [integral_add (i1.fun_add i3) i2, integral_add i1 i3] at t
  have := mul_le_mul_of_nonneg_left s (show 0 ≤ 2 * Λ by positivity)
  have e2 : 2 * Λ * (ε + |q - r| / (4 * ε)) = 2 * Λ * ε + 2 * Λ / (4 * ε) * |q - r| := by ring
  linarith
end Full
