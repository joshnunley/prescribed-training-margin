import Full.Fresh
/-! Entropies of averages of a density depend continuously on the density, uniformly over all ways of averaging. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Upper part of the entropy function, beyond level `M`. -/
def Tt (M x : ℝ) : ℝ := klFun (max x M) - klFun M - Real.log M * (max x M - M)
/-- Lower part, with linear growth. -/
def Kt (M x : ℝ) : ℝ := klFun (min x M) + Real.log M * (max x M - M)

theorem kt_tt (M x : ℝ) : klFun x = Kt M x + Tt M x := by
  unfold Kt Tt
  rcases le_total x M with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

theorem tt_low {M x : ℝ} (h : x ≤ M) : Tt M x = 0 := by unfold Tt; rw [max_eq_right h]; ring

theorem kl_slope {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.log x * (y - x) ≤ klFun y - klFun x := by
  have := kl_ge (hx.le.trans h) (Real.log x)
  rw [Real.exp_log hx] at this
  have e : klFun x = x * Real.log x + 1 - x := rfl
  rw [e]; linarith

theorem tt_mono {M : ℝ} (hM : 1 ≤ M) : Monotone (Tt M) := fun x y h => by
  have h1 : M ≤ max x M := le_max_right _ _
  have h2 : max x M ≤ max y M := max_le_max_right M h
  have h3 := kl_slope (by linarith : 0 < max x M) h2
  have h4 := mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) h1) (sub_nonneg.mpr h2)
  unfold Tt; linarith

theorem tt_nn {M : ℝ} (hM : 1 ≤ M) (x : ℝ) : 0 ≤ Tt M x := by
  rcases le_total x M with h | h
  · rw [tt_low h]
  · rw [← tt_low (le_refl M)]; exact tt_mono hM h

theorem tt_le {M x : ℝ} (hM : 1 ≤ M) (hx : 0 ≤ x) : Tt M x ≤ klFun x := by
  rcases le_total x M with h | h
  · rw [tt_low h]; exact klFun_nonneg hx
  · unfold Tt
    rw [max_eq_left h]
    have := klFun_nonneg (by linarith : 0 ≤ M)
    have := mul_nonneg (Real.log_nonneg hM) (sub_nonneg.mpr h)
    linarith

theorem tt_convex {M : ℝ} (hM : 1 ≤ M) : ConvexOn ℝ (Ici 0) (Tt M) := by
  have h1 : ConvexOn ℝ (Ici (0:ℝ)) fun x : ℝ => max x M := (convexOn_id (convex_Ici 0)).sup (convexOn_const M (convex_Ici 0))
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h2 : max (a * x + b * y) M ≤ a * max x M + b * max y M := h1.2 hx hy ha hb hab
  have p1 : M ≤ max x M := le_max_right _ _
  have p2 : M ≤ max y M := le_max_right _ _
  have p3 : M ≤ max (a * x + b * y) M := le_max_right _ _
  have h3 := kl_slope (by linarith) h2
  have h4 := mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) p3) (sub_nonneg.mpr h2)
  have h5 := convexOn_klFun.2 (show max x M ∈ Ici 0 from (by linarith : (0:ℝ) ≤ max x M)) (show max y M ∈ Ici 0 from (by linarith : (0:ℝ) ≤ max y M)) ha hb hab
  simp only [smul_eq_mul] at h5
  have e : a = 1 - b := by linarith
  subst e
  unfold Tt; linarith

theorem tt_meas (M : ℝ) : Measurable (Tt M) := by unfold Tt; fun_prop
theorem tt_cont (M : ℝ) : Continuous (Tt M) := by unfold Tt; fun_prop

theorem kt_mod {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ x y, 0 ≤ x → 0 ≤ y → |Kt M x - Kt M y| ≤ ε + C * |x - y| := by
  have hc : ContinuousOn klFun (Icc 0 M) := continuous_klFun.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by linarith⟩)
  have l0 := Real.log_nonneg hM
  refine ⟨2 * B / δ + Real.log M, by positivity, fun x y hx hy => ?_⟩
  have mx : min x M ∈ Icc 0 M := ⟨le_min hx (by linarith), min_le_right _ _⟩
  have my : min y M ∈ Icc 0 M := ⟨le_min hy (by linarith), min_le_right _ _⟩
  have d1 : |min x M - min y M| ≤ |x - y| := by simpa using abs_min_sub_min_le_max x M y M
  have d2 : |max x M - max y M| ≤ |x - y| := by simpa using abs_max_sub_max_le_max x M y M
  have h1 : |klFun (min x M) - klFun (min y M)| ≤ ε + 2 * B / δ * |x - y| := by
    rcases lt_or_ge |min x M - min y M| δ with h | h
    · have := hu _ mx _ my h
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * B / δ * |x - y| := by positivity
      linarith
    · have h2 := (abs_sub _ _).trans (add_le_add (hB _ mx) (hB _ my))
      have h3 : 2 * B / δ * δ ≤ 2 * B / δ * |x - y| := mul_le_mul_of_nonneg_left (h.trans d1) (by positivity)
      rw [div_mul_cancel₀ _ hδ.ne'] at h3
      linarith
  have e : Kt M x - Kt M y = (klFun (min x M) - klFun (min y M)) + Real.log M * (max x M - max y M) := by unfold Kt; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg l0]
  have := mul_le_mul_of_nonneg_left d2 l0
  linarith

section
variable {Y V Z : Type} [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSpace Z] {τ : Measure Y} {σ : Measure V} {ν : Measure Z}
  [IsProbabilityMeasure τ] [IsProbabilityMeasure σ] {W : Y × V → Z} {f f' : Z → ℝ}

theorem mix_int (hW : Measurable W) (hν : (τ.prod σ).map W = ν) (hf : Integrable f ν) : Integrable (fun p => f (W p)) (τ.prod σ) := by
  rw [← hν] at hf; exact hf.comp_measurable hW

theorem mix_eq (hW : Measurable W) (hν : (τ.prod σ).map W = ν) (hf : Integrable f ν) :
    ∫ y, ∫ v, f (W (y, v)) ∂σ ∂τ = ∫ z, f z ∂ν := by
  rw [← integral_prod _ (mix_int hW hν hf), ← hν, integral_map hW.aemeasurable (by rw [hν]; exact hf.aestronglyMeasurable)]

theorem mix_kl (hW : Measurable W) (hν : (τ.prod σ).map W = ν) (mf : Measurable f) (nf : ∀ z, 0 ≤ f z) (hf : Integrable f ν)
    (kf : Integrable (fun z => klFun (f z)) ν) : Integrable (fun y => klFun (∫ v, f (W (y, v)) ∂σ)) τ := by
  have m : Measurable fun y => ∫ v, f (W (y, v)) ∂σ := (mf.comp hW).stronglyMeasurable.integral_prod_right'.measurable
  refine (mix_int hW hν kf).integral_prod_left.mono' (measurable_klFun.comp m).aestronglyMeasurable ?_
  filter_upwards [(mix_int hW hν hf).prod_right_ae, (mix_int hW hν kf).prod_right_ae] with y h1 h2
  rw [Real.norm_of_nonneg (klFun_nonneg (integral_nonneg fun _ => nf _))]
  exact convexOn_klFun.map_integral_le continuous_klFun.continuousOn isClosed_Ici (Eventually.of_forall fun v => nf _) h1 h2

/-- Entropies of averages are close when the densities are. -/
theorem mix_close (hW : Measurable W) (hν : (τ.prod σ).map W = ν) (mf : Measurable f) (nf : ∀ z, 0 ≤ f z) (hf : Integrable f ν)
    (kf : Integrable (fun z => klFun (f z)) ν) (mf' : Measurable f') (nf' : ∀ z, 0 ≤ f' z) (hf' : Integrable f' ν)
    (kf' : Integrable (fun z => klFun (f' z)) ν) {M ε C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → |Kt M x - Kt M y| ≤ ε + C * |x - y|) :
    |∫ y, klFun (∫ v, f (W (y, v)) ∂σ) ∂τ - ∫ y, klFun (∫ v, f' (W (y, v)) ∂σ) ∂τ| ≤
      ε + C * ∫ z, |f z - f' z| ∂ν + ∫ z, Tt M (f z) ∂ν + ∫ z, Tt M (f' z) ∂ν := by
  have tI {f : Z → ℝ} (mf : Measurable f) (nf : ∀ z, 0 ≤ f z) (kf : Integrable (fun z => klFun (f z)) ν) : Integrable (fun z => Tt M (f z)) ν :=
    kf.mono' ((tt_meas M).comp mf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (tt_nn hM _)]; exact tt_le hM (nf z))
  have i1 := (int_sub hf hf').abs
  have i2 := tI mf nf kf
  have i3 := tI mf' nf' kf'
  have a1 := mix_int hW hν i1
  have a2 := mix_int hW hν i2
  have a3 := mix_int hW hν i3
  rw [← mix_eq hW hν i1, ← mix_eq hW hν i2, ← mix_eq hW hν i3,
    ← integral_sub (mix_kl hW hν mf nf hf kf) (mix_kl hW hν mf' nf' hf' kf')]
  refine abs_integral_le_integral_abs.trans ?_
  have b1 := (integrable_const (μ := τ) ε).fun_add (a1.integral_prod_left.const_mul C)
  have b2 := b1.fun_add a2.integral_prod_left
  have b3 := b2.fun_add a3.integral_prod_left
  have key := integral_mono_ae ((mix_kl hW hν mf nf hf kf).sub (mix_kl hW hν mf' nf' hf' kf')).abs b3 (by
    filter_upwards [(mix_int hW hν hf).prod_right_ae, (mix_int hW hν hf').prod_right_ae, a1.prod_right_ae, a2.prod_right_ae, a3.prod_right_ae]
      with y h1 h2 h3 h4 h5
    simp only [Pi.sub_apply]
    have j1 : Tt M (∫ v, f (W (y, v)) ∂σ) ≤ ∫ v, Tt M (f (W (y, v))) ∂σ :=
      (tt_convex hM).map_integral_le (tt_cont M).continuousOn isClosed_Ici (Eventually.of_forall fun v => nf _) h1 h4
    have j2 : Tt M (∫ v, f' (W (y, v)) ∂σ) ≤ ∫ v, Tt M (f' (W (y, v))) ∂σ :=
      (tt_convex hM).map_integral_le (tt_cont M).continuousOn isClosed_Ici (Eventually.of_forall fun v => nf' _) h2 h5
    have j3 := hK (∫ v, f (W (y, v)) ∂σ) (∫ v, f' (W (y, v)) ∂σ) (integral_nonneg fun v => nf (W (y, v))) (integral_nonneg fun v => nf' (W (y, v)))
    have j4 : |∫ v, f (W (y, v)) ∂σ - ∫ v, f' (W (y, v)) ∂σ| ≤ ∫ v, |f (W (y, v)) - f' (W (y, v))| ∂σ := by
      rw [← integral_sub h1 h2]; exact abs_integral_le_integral_abs
    have j5 := mul_le_mul_of_nonneg_left j4 hC
    have n1 := tt_nn hM (∫ v, f (W (y, v)) ∂σ)
    have n2 := tt_nn hM (∫ v, f' (W (y, v)) ∂σ)
    rw [kt_tt M (∫ v, f (W (y, v)) ∂σ), kt_tt M (∫ v, f' (W (y, v)) ∂σ)]
    set A := Kt M (∫ v, f (W (y, v)) ∂σ)
    set A' := Kt M (∫ v, f' (W (y, v)) ∂σ)
    obtain ⟨k1, k2⟩ := abs_le.mp j3
    rw [abs_le]
    constructor <;> linarith)
  refine key.trans (le_of_eq ?_)
  rw [integral_add b2 a3.integral_prod_left, integral_add b1 a2.integral_prod_left, integral_add (integrable_const _) (a1.integral_prod_left.const_mul C),
    integral_const_mul]
  simp
end

end Full
