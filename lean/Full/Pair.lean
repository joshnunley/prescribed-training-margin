import Full.Rows
/-! Correlated Gaussian pairs and the average of a function over a law on the sphere. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The standard Gaussian law on the line. -/
abbrev g1 : Measure ℝ := gaussianReal 0 1

/-- Correlation function of `f`. -/
def cf (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ p : ℝ × ℝ, f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2) ∂(g1.prod g1)

theorem cf_g1 (s : ℝ) : ∫ x, Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) ∂g1 = Complex.exp (-(s ^ 2 : ℝ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) (t := s)
  rw [charFun_apply] at h
  have e (x : ℝ) : ⟪x, s⟫ = s * x := by simp
  simp_rw [e] at h
  rw [h]; congr 1; push_cast; simp; ring

theorem two_cf (s t : ℝ) : ∫ p : ℝ × ℝ, Complex.exp (((s * p.1 + t * p.2 : ℝ) : ℂ) * Complex.I) ∂(g1.prod g1) =
    Complex.exp (-(s ^ 2 + t ^ 2 : ℝ) / 2) := by
  have e (p : ℝ × ℝ) : Complex.exp (((s * p.1 + t * p.2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((s * p.1 : ℝ) : ℂ) * Complex.I) * Complex.exp (((t * p.2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)),
    cf_g1, cf_g1, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- A pair with the characteristic function of a correlated standard Gaussian pair has its law. -/
theorem pair_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {r : ℝ} (hr : r ^ 2 ≤ 1)
    (h : ∀ s t : ℝ, ∫ ω, Complex.exp (((s * X ω + t * Y ω : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp (-(s ^ 2 + 2 * r * s * t + t ^ 2 : ℝ) / 2)) :
    μ.map (fun ω => (X ω, Y ω)) = (g1.prod g1).map fun p => (p.1, r * p.1 + √(1 - r ^ 2) * p.2) := by
  have m1 : Measurable fun ω => (X ω, Y ω) := hX.prodMk hY
  have m2 : Measurable fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2) := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := μ) m1.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := g1.prod g1) m2.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨a, b, hL⟩ : ∃ a b : ℝ, ∀ x y : ℝ, L (x, y) = a * x + b * y := by
    refine ⟨L (1, 0), L (0, 1), fun x y => ?_⟩
    have : (x, y) = x • ((1:ℝ), (0:ℝ)) + y • ((0:ℝ), (1:ℝ)) :=
      Prod.ext (by change x = x * 1 + y * 0; ring) (by change y = x * 0 + y * 1; ring)
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_apply, charFunDual_apply, integral_map m1.aemeasurable (by fun_prop), integral_map m2.aemeasurable (by fun_prop)]
  simp_rw [hL]
  rw [h]
  have e (p : ℝ × ℝ) : a * p.1 + b * (r * p.1 + √(1 - r ^ 2) * p.2) =
      (a + b * r) * p.1 + (b * √(1 - r ^ 2)) * p.2 := by ring
  simp_rw [e]
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ 1 - r ^ 2)
  have e2 : (a + b * r) ^ 2 + (b * √(1 - r ^ 2)) ^ 2 = a ^ 2 + 2 * r * a * b + b ^ 2 := by linear_combination b ^ 2 * h3
  rw [two_cf, e2]

/-- A pair with the characteristic function of a correlated standard Gaussian pair. -/
theorem pair_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {r : ℝ} (hr : r ^ 2 ≤ 1)
    (h : ∀ s t : ℝ, ∫ ω, Complex.exp (((s * X ω + t * Y ω : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp (-(s ^ 2 + 2 * r * s * t + t ^ 2 : ℝ) / 2)) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X ω) * f (Y ω) ∂μ = cf f r := by
  have key := pair_map hX hY hr h
  have hF : Measurable fun p : ℝ × ℝ => f p.1 * f p.2 := by fun_prop
  have e1 := integral_map (μ := μ) (hX.prodMk hY).aemeasurable (f := fun p : ℝ × ℝ => f p.1 * f p.2) hF.aestronglyMeasurable
  have e2 := integral_map (μ := g1.prod g1) (φ := fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2))
    (by fun_prop) (f := fun p : ℝ × ℝ => f p.1 * f p.2) hF.aestronglyMeasurable
  rw [cf, ← e2, ← key, e1]

/-- Bounded Lipschitz functions. -/
structure BL (f : ℝ → ℝ) (C Λ : ℝ) : Prop where
  bd : ∀ x, |f x| ≤ C
  lip : ∀ x y, |f x - f y| ≤ Λ * |x - y|

theorem BL.nn {f : ℝ → ℝ} {C Λ : ℝ} (h : BL f C Λ) : 0 ≤ C := (abs_nonneg _).trans (h.bd 0)
theorem BL.nn' {f : ℝ → ℝ} {C Λ : ℝ} (h : BL f C Λ) : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (h.lip 1 0)
theorem BL.meas {f : ℝ → ℝ} {C Λ : ℝ} (h : BL f C Λ) : Measurable f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Λ, h.nn'⟩) fun x y => h.lip x y).continuous.measurable

theorem abs_g1_int : Integrable (fun x : ℝ => |x|) g1 := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  exact this.abs

theorem abs_g1 : ∫ x : ℝ, |x| ∂g1 ≤ 1 := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) g1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h3 : ∫ x : ℝ, x ^ 2 ∂g1 = 1 := by
    have := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at this
    simp at this
    linarith
  have h4 : ∫ x : ℝ, |x| ∂g1 ≤ ∫ x : ℝ, (1 / 2 + x ^ 2 / 2) ∂g1 :=
    integral_mono abs_g1_int ((integrable_const _).fun_add (h2.div_const 2)) fun x => by
      simp only; nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  rw [integral_add (integrable_const _) (h2.div_const 2), integral_div _ (fun x : ℝ => x ^ 2), h3] at h4
  simp at h4; linarith

theorem sqrt_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |√a - √b| ≤ √|a - b| := by
  have key {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : √b ≤ √a + √(b - a) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (sub_nonneg.mpr h), mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (b - a))]
  rcases le_total a b with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [key ha h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [key hb h]

/-- Integral of a bound by two independent absolute values. -/
theorem two_abs {F : ℝ × ℝ → ℝ} {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p, |F p| ≤ K * (a * |p.1| + b * |p.2|)) : |∫ p, F p ∂(g1.prod g1)| ≤ K * (a + b) := by
  have i1 : Integrable (fun p : ℝ × ℝ => a * |p.1|) (g1.prod g1) := (abs_g1_int.comp_fst g1).const_mul a
  have i2 : Integrable (fun p : ℝ × ℝ => b * |p.2|) (g1.prod g1) := (abs_g1_int.comp_snd g1).const_mul b
  have h1 := norm_integral_le_of_norm_le (f := F) ((i1.fun_add i2).const_mul K) (Eventually.of_forall h)
  rw [Real.norm_eq_abs, integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun x : ℝ => |x|), integral_fun_snd (fun x : ℝ => |x|)] at h1
  simp only [probReal_univ, one_smul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact add_le_add (mul_le_of_le_one_right ha abs_g1) (mul_le_of_le_one_right hb abs_g1)

theorem BL.cf_int {f : ℝ → ℝ} {C Λ : ℝ} (h : BL f C Λ) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => f p.1 * f (r * p.1 + √(1 - r ^ 2) * p.2)) (g1.prod g1) := by
  have := h.meas
  refine Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => ?_)
  rw [norm_mul]; exact mul_le_mul (h.bd _) (h.bd _) (norm_nonneg _) h.nn

theorem BL.cf_diff {f : ℝ → ℝ} {C Λ : ℝ} (h : BL f C Λ) {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    |cf f r - cf f s| ≤ 3 * (C * Λ) * √|r - s| := by
  have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hr
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs
  have h2 : |r - s| ≤ 2 := (abs_sub _ _).trans (by linarith)
  rw [cf, cf, ← integral_sub (h.cf_int r) (h.cf_int s)]
  refine (two_abs (K := C * Λ) (a := |r - s|) (b := |√(1 - r ^ 2) - √(1 - s ^ 2)|) (mul_nonneg h.nn h.nn') (abs_nonneg _) (abs_nonneg _)
    fun p => ?_).trans ?_
  · rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul (h.bd _) ((h.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ h.nn')) (abs_nonneg _) h.nn
    rw [← abs_mul, ← abs_mul]
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  · set u := √|r - s| with hu
    have u0 : 0 ≤ u := Real.sqrt_nonneg _
    have uu : u ^ 2 = |r - s| := Real.sq_sqrt (abs_nonneg _)
    have s2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have b1 : u ≤ √2 := Real.sqrt_le_sqrt h2
    have b2 : |√(1 - r ^ 2) - √(1 - s ^ 2)| ≤ √2 * u := by
      refine (sqrt_diff (by linarith) (by linarith)).trans ?_
      rw [hu, ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [show 1 - r ^ 2 - (1 - s ^ 2) = -((r + s) * (r - s)) by ring, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    have b3 : |r - s| + |√(1 - r ^ 2) - √(1 - s ^ 2)| ≤ 3 * u := by nlinarith
    calc _ ≤ C * Λ * (3 * u) := mul_le_mul_of_nonneg_left b3 (mul_nonneg h.nn h.nn')
      _ = _ := by ring

/-- Product of two averages as an iterated integral. -/
theorem cross {Ω V W : Type} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure V} {ν' : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {f : Ω → V → ℝ} {g : Ω → W → ℝ} {C : ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) (hC : 0 ≤ C) (bf : ∀ ω v, |f ω v| ≤ C) (bg : ∀ ω v, |g ω v| ≤ C) :
    ∫ ω, (∫ v, f ω v ∂ν) * ∫ w, g ω w ∂ν' ∂μ = ∫ v, ∫ w, ∫ ω, f ω v * g ω w ∂μ ∂ν' ∂ν := by
  have e (ω : Ω) : (∫ v, f ω v ∂ν) * ∫ w, g ω w ∂ν' = ∫ q : V × W, f ω q.1 * g ω q.2 ∂(ν.prod ν') := (integral_prod_mul _ _).symm
  simp_rw [e]
  have m0 : Measurable fun p : Ω × (V × W) => f p.1 p.2.1 * g p.1 p.2.2 :=
    (hf.comp (by fun_prop : Measurable fun p : Ω × (V × W) => (p.1, p.2.1))).mul (hg.comp (by fun_prop : Measurable fun p : Ω × (V × W) => (p.1, p.2.2)))
  have i0 : Integrable (Function.uncurry fun (ω : Ω) (q : V × W) => f ω q.1 * g ω q.2) (μ.prod (ν.prod ν')) := by
    refine Integrable.of_bound m0.aestronglyMeasurable (C * C) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [norm_mul]; exact mul_le_mul (bf _ _) (bg _ _) (norm_nonneg _) hC
  rw [integral_integral_swap i0]
  exact integral_prod _ i0.integral_prod_right

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {σ : Measure E}

theorem three_cf (a b : ℝ) (u : E) : ∫ p : (ℝ × ℝ) × E, Complex.exp (((a * p.1.1 + b * p.1.2 + ⟪p.2, u⟫ : ℝ) : ℂ) * Complex.I)
    ∂((g1.prod g1).prod (stdGaussian E)) = Complex.exp (-(a ^ 2 + b ^ 2 + ‖u‖ ^ 2 : ℝ) / 2) := by
  have e (p : (ℝ × ℝ) × E) : Complex.exp (((a * p.1.1 + b * p.1.2 + ⟪p.2, u⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((a * p.1.1 + b * p.1.2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪p.2, u⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  have h := charFun_stdGaussian (E := E) u
  rw [charFun_apply] at h
  rw [integral_prod_mul (fun x : ℝ × ℝ => Complex.exp (((a * x.1 + b * x.2 : ℝ) : ℂ) * Complex.I)) (fun x : E => Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * Complex.I)),
    two_cf, h, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Gaussian average with the variance missing in `m`. -/
def gm (f : ℝ → ℝ) (q u : ℝ) : ℝ := ∫ z, f (u + √(1 - q) * z) ∂g1

theorem corr_vv (v v' : E) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f ⟪x, v⟫ * f ⟪x, v'⟫ ∂(stdGaussian E) = cf f ⟪v, v'⟫ := by
  refine pair_law (by fun_prop) (by fun_prop) ?_ (fun s t => ?_) hf
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (inner_le_one hv.le hv'.le)
  · have h := charFun_stdGaussian (E := E) (s • v + t • v')
    rw [charFun_apply] at h
    simp_rw [inner_add_right, real_inner_smul_right] at h
    rw [h, ← Complex.ofReal_pow, @norm_add_sq_real, norm_smul, norm_smul, hv, hv', real_inner_smul_left, real_inner_smul_right]
    congr 4
    simp only [Real.norm_eq_abs, mul_one, sq_abs]; ring

theorem corr_vm (v m : E) (hv : ‖v‖ = 1) (hm : ‖m‖ ≤ 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ p : (ℝ × ℝ) × E, f ⟪p.2, v⟫ * f (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.1) ∂((g1.prod g1).prod (stdGaussian E)) = cf f ⟪v, m⟫ := by
  refine pair_law (by fun_prop) (by fun_prop) ?_ (fun s t => ?_) hf
  · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (inner_le_one hv.le hm)
  · have h := three_cf (t * √(1 - ‖m‖ ^ 2)) 0 (s • v + t • m)
    have e (p : (ℝ × ℝ) × E) : s * ⟪p.2, v⟫ + t * (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.1) =
        t * √(1 - ‖m‖ ^ 2) * p.1.1 + 0 * p.1.2 + ⟪p.2, s • v + t • m⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    simp_rw [e]
    rw [h, @norm_add_sq_real, norm_smul, norm_smul, hv, real_inner_smul_left, real_inner_smul_right, mul_pow t,
      Real.sq_sqrt (by linarith [pow_le_one₀ (norm_nonneg m) hm (n := 2)])]
    congr 4
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_pow]; ring

theorem corr_mm (m : E) (hm : ‖m‖ ≤ 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ p : (ℝ × ℝ) × E, f (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.1) * f (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.2) ∂((g1.prod g1).prod (stdGaussian E)) =
      cf f (‖m‖ ^ 2) := by
  have h1 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg m) hm
  refine pair_law (by fun_prop) (by fun_prop) (pow_le_one₀ (by positivity) h1) (fun s t => ?_) hf
  have h := three_cf (s * √(1 - ‖m‖ ^ 2)) (t * √(1 - ‖m‖ ^ 2)) ((s + t) • m)
  have e (p : (ℝ × ℝ) × E) : s * (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.1) + t * (⟪p.2, m⟫ + √(1 - ‖m‖ ^ 2) * p.1.2) =
      s * √(1 - ‖m‖ ^ 2) * p.1.1 + t * √(1 - ‖m‖ ^ 2) * p.1.2 + ⟪p.2, (s + t) • m⟫ := by
    rw [real_inner_smul_right]; ring
  simp_rw [e]
  rw [h, norm_smul, mul_pow s, mul_pow t, Real.sq_sqrt (by linarith)]
  congr 4
  simp only [Real.norm_eq_abs, sq_abs, mul_pow]; ring

end Full
