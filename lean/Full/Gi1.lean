import Full.Ovz
import Full.Cav
/-! **Weighted averages of one fresh row** under a law on the sphere with a nearly constant inner product: for a bounded weight `w` of the direction and any integrable `f`,
`∫ w(v) f(x · v) dσ(v)` is close to `(∫ w dσ) E f(x · m + √(1 - |m|²) N)`, in mean over a standard normal `x`, where `m` is the mean of `σ`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {C Λ ε η : ℝ}

/-- Integrable functions are close to bounded Lipschitz ones in mean. -/
theorem bl_near (hf : Integrable f g1) (hε : 0 < ε) : ∃ g C Λ, BL g C Λ ∧ ∫ x, |f x - g x| ∂g1 ≤ ε := by
  obtain ⟨φ, h1, h2⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have bφ (x : ℝ) : |φ x| ≤ ‖φ‖ := by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x
  have mφ : Measurable φ := φ.continuous.measurable
  set s : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 1 + 1) with hs
  have s0 (n : ℕ) : 0 ≤ s n := by
    have : 1 / ((n:ℝ) + 1 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [hs]; linarith
  have s1 (n : ℕ) : s n < 1 := by
    have : 0 < 1 / ((n:ℝ) + 1 + 1) := by positivity
    simp only [hs]; linarith
  have st : Tendsto s atTop (𝓝 1) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := h1.const_sub 1
    simp only [sub_zero] at h2
    refine h2.congr fun n => ?_
    simp only [hs]; push_cast; rfl
  obtain ⟨n, hn⟩ := ((smooth_lim mφ bφ s0 (fun n => (s1 n).le) st).eventually (gt_mem_nhds (half_pos hε))).exists
  have mu : Measurable (Function.uncurry fun (_ : Unit) => (φ : ℝ → ℝ)) := mφ.comp measurable_snd
  have sb (x : ℝ) : |sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) () x| ≤ ‖φ‖ := avg_bd fun z => bφ _
  have ms : Measurable (sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) ()) := by
    have := (sm_meas mu (s n)).comp (measurable_prodMk_left (x := ()))
    exact this
  refine ⟨sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) (), ‖φ‖, 2 * ‖φ‖ * (√(s n) / √(1 - s n)), ⟨sb, sm_lip mu (fun _ => bφ) (s1 n) ()⟩, ?_⟩
  have i1 : Integrable (fun x => |f x - φ x|) g1 := (int_sub hf h2).abs
  have im : Integrable (fun p : ℝ × ℝ => |φ (√(s n) * p.1 + √(1 - s n) * p.2) - φ p.1|) (g1.prod g1) := by
    have : Continuous fun p : ℝ × ℝ => |φ (√(s n) * p.1 + √(1 - s n) * p.2) - φ p.1| := by fun_prop
    exact Integrable.of_bound this.aestronglyMeasurable (‖φ‖ + ‖φ‖) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (bφ _) (bφ _)))
  have i2 : Integrable (fun x => |φ x - sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) () x|) g1 := (int_sub h2 (Integrable.of_bound ms.aestronglyMeasurable ‖φ‖ (Eventually.of_forall sb))).abs
  have a : ∫ x, |φ x - sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) () x| ∂g1 ≤ ε / 2 := by
    refine le_trans ?_ hn.le
    rw [integral_prod _ im]
    refine integral_mono i2 im.integral_prod_left fun x => ?_
    have iz : Integrable (fun z => φ (√(s n) * x + √(1 - s n) * z)) g1 := Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable ‖φ‖ (Eventually.of_forall fun z => bφ _)
    have e : φ x - sm (fun _ : Unit => (φ : ℝ → ℝ)) (s n) () x = ∫ z, φ x - φ (√(s n) * x + √(1 - s n) * z) ∂g1 := by
      rw [integral_sub (integrable_const _) iz]; simp [sm]
    simp only
    rw [e]
    exact abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => abs_sub_comm _ _)))
  have b := integral_mono (int_sub hf (Integrable.of_bound ms.aestronglyMeasurable ‖φ‖ (Eventually.of_forall sb))).abs (i1.fun_add i2) fun x => abs_sub_le (f x) (φ x) _
  rw [integral_add i1 i2] at b
  simp only [Real.norm_eq_abs] at h1
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : Measure E} {w : E → ℝ}

theorem gm_cv (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) {v m : E} (hv : ‖v‖ = 1) (hm : ‖m‖ ≤ 1) : ∫ x, f ⟪x, v⟫ * gm f (‖m‖ ^ 2) ⟪x, m⟫ ∂(stdGaussian E) = cf f ⟪v, m⟫ := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0)
  rw [← corr_vm v m hv hm hf, integral_prod_symm]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 := integral_fun_fst (μ := g1) (ν := g1) fun z : ℝ => f ⟪x, v⟫ * f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)
    rw [probReal_univ, one_smul] at h1
    exact (integral_const_mul _ _).symm.trans h1.symm
  · exact Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C0)

theorem gm_cc (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) {m : E} (hm : ‖m‖ ≤ 1) : ∫ x, gm f (‖m‖ ^ 2) ⟪x, m⟫ * gm f (‖m‖ ^ 2) ⟪x, m⟫ ∂(stdGaussian E) = cf f (‖m‖ ^ 2) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0)
  rw [← corr_mm m hm hf, integral_prod_symm]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (integral_prod_mul (μ := g1) (ν := g1) (fun z : ℝ => f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)) fun z : ℝ => f (⟪x, m⟫ + √(1 - ‖m‖ ^ 2) * z)).symm
  · exact Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C0)

/-- **Weighted averages**, bounded Lipschitz case, in mean square. -/
theorem wgap (h : BL f C Λ) (hσ : Sph σ) (mw : Measurable w) (bw : ∀ v, |w v| ≤ 1) (hε : 0 < ε) :
    ∫ x, (∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * gm f (‖mn σ‖ ^ 2) ⟪x, mn σ⟫) ^ 2 ∂(stdGaussian E) ≤ 9 * (C * Λ) * (ε + dv σ (‖mn σ‖ ^ 2) / (4 * ε)) := by
  have := hσ.prob
  have hf := h.meas
  have hc := cf_meas hf
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hσ.ball
  have q1 : |‖m‖ ^ 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (norm_nonneg _) m1
  set g : E → ℝ := fun x => gm f (‖m‖ ^ 2) ⟪x, m⟫ with hg
  have mg : Measurable g := (gm_meas' hf _).comp (by fun_prop)
  have gb (x : E) : |g x| ≤ C := avg_bd fun v => h.bd _
  have C0 := h.nn
  have iv (x : E) : Integrable (fun v => w v * f ⟪x, v⟫) σ := Integrable.of_bound (by fun_prop) (1 * C) (Eventually.of_forall fun v => by
    rw [norm_mul]; exact mul_le_mul (bw _) (h.bd _) (norm_nonneg _) zero_le_one)
  have iw : Integrable w σ := Integrable.of_bound mw.aestronglyMeasurable 1 (Eventually.of_forall bw)
  have e (x : E) : (∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * g x) ^ 2 = (∫ v, w v * (f ⟪x, v⟫ - g x) ∂σ) * ∫ v, w v * (f ⟪x, v⟫ - g x) ∂σ := by
    have : ∫ v, w v * (f ⟪x, v⟫ - g x) ∂σ = ∫ v, w v * f ⟪x, v⟫ ∂σ - (∫ v, w v ∂σ) * g x := by
      rw [← integral_mul_const, ← integral_sub (iv x) (iw.mul_const _)]
      exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [this, sq]
  have mF : Measurable (Function.uncurry fun x v : E => w v * (f ⟪x, v⟫ - g x)) := by unfold Function.uncurry; fun_prop
  have bF (x v : E) : |w v * (f ⟪x, v⟫ - g x)| ≤ C + C := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (bw v)).trans ((abs_sub _ _).trans (add_le_add (h.bd _) (gb x)))
  rw [integral_congr_ae (Eventually.of_forall e), cross mF mF (by linarith) bF bF]
  have pb {a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) : ‖a * b‖ ≤ C * C := by
    rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) C0
  -- the kernel
  have K (v v' : E) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) : ∫ x, w v * (f ⟪x, v⟫ - g x) * (w v' * (f ⟪x, v'⟫ - g x)) ∂(stdGaussian E) =
      w v * w v' * ((cf f ⟪v, v'⟫ - cf f (‖m‖ ^ 2)) - (cf f ⟪v, m⟫ - cf f (‖m‖ ^ 2)) - (cf f ⟪v', m⟫ - cf f (‖m‖ ^ 2))) := by
    have i1 : Integrable (fun x : E => f ⟪x, v⟫ * f ⟪x, v'⟫) (stdGaussian E) := Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (h.bd _) (h.bd _))
    have i2 (v : E) : Integrable (fun x : E => f ⟪x, v⟫ * g x) (stdGaussian E) := Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (h.bd _) (gb _))
    have i3 : Integrable (fun x : E => g x * g x) (stdGaussian E) := Integrable.of_bound (by fun_prop) (C * C) (Eventually.of_forall fun x => pb (gb _) (gb _))
    have i12 : Integrable (fun x : E => f ⟪x, v⟫ * f ⟪x, v'⟫ - f ⟪x, v⟫ * g x) (stdGaussian E) := i1.sub (i2 v)
    have i123 : Integrable (fun x : E => f ⟪x, v⟫ * f ⟪x, v'⟫ - f ⟪x, v⟫ * g x - f ⟪x, v'⟫ * g x) (stdGaussian E) := i12.sub (i2 v')
    have e1 : ∫ x, w v * (f ⟪x, v⟫ - g x) * (w v' * (f ⟪x, v'⟫ - g x)) ∂(stdGaussian E) = w v * w v' * ∫ x, (f ⟪x, v⟫ * f ⟪x, v'⟫ - f ⟪x, v⟫ * g x - f ⟪x, v'⟫ * g x + g x * g x) ∂(stdGaussian E) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e1, integral_add i123 i3, integral_sub i12 (i2 v'), integral_sub i1 (i2 v), corr_vv v v' hv hv' hf, gm_cv hf h.bd hv m1, gm_cv hf h.bd hv' m1, gm_cc hf h.bd m1]
    ring
  have B0 : 0 ≤ 3 * (C * Λ) := by have := mul_nonneg h.nn h.nn'; positivity
  have key {r : ℝ} (hr : |r| ≤ 1) : |cf f r - cf f (‖m‖ ^ 2)| ≤ 3 * (C * Λ) * (ε + |r - ‖m‖ ^ 2| / (4 * ε)) :=
    (h.cf_diff hr q1).trans (mul_le_mul_of_nonneg_left (lin_sqrt (abs_nonneg _) hε) B0)
  set q := ‖m‖ ^ 2 with hq
  have d1 := hσ.ball.dv_int q
  have d2 : Integrable (fun v => |⟪v, m⟫ - q|) σ := ((hσ.ball.id_int.inner_const _).sub (integrable_const _)).abs
  have mk : Measurable fun p : (E × E) × E => w p.1.1 * (f ⟪p.2, p.1.1⟫ - g p.2) * (w p.1.2 * (f ⟪p.2, p.1.2⟫ - g p.2)) := by fun_prop
  have ik : Integrable (fun p : E × E => ∫ x, w p.1 * (f ⟪x, p.1⟫ - g x) * (w p.2 * (f ⟪x, p.2⟫ - g x)) ∂(stdGaussian E)) (σ.prod σ) :=
    (Integrable.of_bound mk.aestronglyMeasurable ((C + C) * (C + C)) (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (bF _ _) (bF _ _) (norm_nonneg _) (by linarith)) : Integrable _ ((σ.prod σ).prod (stdGaussian E))).integral_prod_left
  rw [← integral_prod (f := fun p : E × E => ∫ x, w p.1 * (f ⟪x, p.1⟫ - g x) * (w p.2 * (f ⟪x, p.2⟫ - g x)) ∂(stdGaussian E)) ik]
  have j1 : Integrable (fun p : E × E => 3 * (C * Λ) * (3 * ε + (|⟪p.1, p.2⟫ - q| + |⟪p.1, m⟫ - q| + |⟪p.2, m⟫ - q|) / (4 * ε))) (σ.prod σ) :=
    ((integrable_const (3 * ε)).add (((d1.add (d2.comp_fst σ)).add (d2.comp_snd σ)).div_const (4 * ε))).const_mul _
  have two : ∀ᵐ p ∂(σ.prod σ), ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 := (Measure.quasiMeasurePreserving_fst.ae hσ.nm).and (Measure.quasiMeasurePreserving_snd.ae hσ.nm)
  have b := norm_integral_le_of_norm_le (f := fun p : E × E => ∫ x, w p.1 * (f ⟪x, p.1⟫ - g x) * (w p.2 * (f ⟪x, p.2⟫ - g x)) ∂(stdGaussian E)) j1 (two.mono fun p hp => by
    rw [K p.1 p.2 hp.1 hp.2, norm_mul, norm_mul]
    have w1 : ‖w p.1‖ * ‖w p.2‖ ≤ 1 := mul_le_one₀ (bw _) (norm_nonneg _) (bw _)
    refine (mul_le_of_le_one_left (norm_nonneg _) w1).trans ?_
    have a1 := key (inner_le_one hp.1.le hp.2.le)
    have a2 := key (inner_le_one hp.1.le m1)
    have a3 := key (inner_le_one hp.2.le m1)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3).trans (le_of_eq ?_))
    field_simp; ring)
  have s1 : ∫ p : E × E, |⟪p.1, m⟫ - q| ∂(σ.prod σ) ≤ dv σ q := by
    rw [integral_fun_fst (fun v : E => |⟪v, m⟫ - q|), probReal_univ, one_smul]; exact hσ.ball.mn_dv_avg q
  have s2 : ∫ p : E × E, |⟪p.2, m⟫ - q| ∂(σ.prod σ) ≤ dv σ q := by
    rw [integral_fun_snd (fun v : E => |⟪v, m⟫ - q|), probReal_univ, one_smul]; exact hσ.ball.mn_dv_avg q
  have dd : Integrable (fun p : E × E => |⟪p.1, p.2⟫ - q| + |⟪p.1, m⟫ - q|) (σ.prod σ) := d1.add (d2.comp_fst σ)
  have ddd : Integrable (fun p : E × E => |⟪p.1, p.2⟫ - q| + |⟪p.1, m⟫ - q| + |⟪p.2, m⟫ - q|) (σ.prod σ) := dd.add (d2.comp_snd σ)
  rw [integral_const_mul, integral_add (integrable_const _) (ddd.div_const _), integral_div, integral_add dd (d2.comp_snd σ), integral_add d1 (d2.comp_fst σ), integral_const, probReal_univ, one_smul] at b
  refine (le_abs_self _).trans (b.trans ?_)
  have e9 : 9 * (C * Λ) * (ε + dv σ q / (4 * ε)) = 3 * (C * Λ) * (3 * ε + (dv σ q + dv σ q + dv σ q) / (4 * ε)) := by ring
  rw [e9]
  have : ∫ p : E × E, |⟪p.1, p.2⟫ - q| ∂(σ.prod σ) = dv σ q := rfl
  rw [this]
  gcongr
end Full
