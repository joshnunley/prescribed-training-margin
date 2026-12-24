import Full.Fc4
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Chebyshev
/-! **Approximation bounds for transforms**: rounding to the grid, a change of the variance, a change of the points, and sampling. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M : Measure ℝ} [IsProbabilityMeasure M] {q x : ℝ} {m n : ℕ}

theorem mft_L2 (M : Measure ℝ) [IsProbabilityMeasure M] (hq : 0 ≤ q) : MemLp (mft M q) 2 muh := MemLp.of_bound (mft_meas M q).aestronglyMeasurable 1 (Eventually.of_forall fun t => (mft_norm M q t).trans (gwt_le hq t))

theorem muh_sq : Integrable (fun t : ℝ => t ^ 2) muh := (memLp_id_gaussianReal (μ := 0) (v := 2⁻¹) 2).integrable_sq

/-- Index of the point `a` after rounding down to the grid and clipping. -/
def rdg (m : ℕ) (a : ℝ) : Fin (2 * m ^ 2 + 1) := ⟨min (⌊a * m⌋ + (m:ℤ) ^ 2).toNat (2 * m ^ 2), by omega⟩

theorem rdg_meas (m : ℕ) : Measurable (rdg m) := by
  have h : Measurable fun a : ℝ => ⌊a * m⌋ := Int.measurable_floor.comp (measurable_id.mul_const _)
  have h2 : Measurable fun z : ℤ => (⟨min (z + (m:ℤ) ^ 2).toNat (2 * m ^ 2), by omega⟩ : Fin (2 * m ^ 2 + 1)) := measurable_of_countable _
  exact h2.comp h

theorem rdg_near {a : ℝ} (hm : 0 < m) (h : |a| ≤ m) : |gpt m (rdg m a) - a| ≤ 1 / m := by
  have m0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have f1 := Int.floor_le (a * m)
  have f2 := Int.lt_floor_add_one (a * m)
  have g1 : -((m:ℤ) ^ 2) ≤ ⌊a * m⌋ := Int.le_floor.mpr (by push_cast; nlinarith)
  have g2 : ⌊a * m⌋ ≤ (m:ℤ) ^ 2 := Int.floor_le_iff.mpr (by push_cast; nlinarith)
  have e : (((rdg m a : Fin (2 * m ^ 2 + 1)) : ℕ) : ℤ) = ⌊a * m⌋ + (m:ℤ) ^ 2 := by
    change ((min (⌊a * m⌋ + (m:ℤ) ^ 2).toNat (2 * m ^ 2) : ℕ) : ℤ) = _
    have : (⌊a * m⌋ + (m:ℤ) ^ 2).toNat ≤ 2 * m ^ 2 := by rw [Int.toNat_le]; push_cast; linarith
    rw [min_eq_left this, Int.toNat_of_nonneg (by linarith)]
  have e' : ((rdg m a : Fin (2 * m ^ 2 + 1)) : ℝ) = ⌊a * m⌋ + (m:ℝ) ^ 2 := by exact_mod_cast e
  have e2 : gpt m (rdg m a) - a = (⌊a * m⌋ - a * m) / m := by rw [gpt, e']; field_simp; ring
  rw [e2, abs_div, abs_of_pos m0]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) m0.le

theorem eit_lip (a b t : ℝ) : ‖eit a t - eit b t‖ ≤ |t| * |a - b| := by
  have e : eit a t - eit b t = eit b t * (Complex.exp (Complex.I * (t * (a - b) : ℝ)) - 1) := by
    rw [mul_sub, mul_one, eit, eit, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, eit_norm, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Rounding to the grid** changes the transform little, for all variances at once. -/
theorem grid_app (M : Measure ℝ) [IsProbabilityMeasure M] : ∃ w : ∀ m : ℕ, Fin (2 * m ^ 2 + 1) → ℝ, ∃ e : ℕ → ℝ, (∀ m, (∀ k, 0 ≤ w m k) ∧ ∑ k, w m k = 1) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ m q, 0 ≤ q → ‖Lf (mft (mixw m (w m)) q) - Lf (mft M q)‖ ^ 2 ≤ e m := by
  set D : ℕ → ℝ → ℝ := fun m t => ‖∫ a, (eit (gpt m (rdg m a)) t - eit a t) ∂M‖ with hD
  have mE (m : ℕ) : Measurable fun p : ℝ × ℝ => eit (gpt m (rdg m p.2)) p.1 - eit p.2 p.1 := by
    have h1 : Measurable fun p : ℝ × ℝ => gpt m (rdg m p.2) := (measurable_of_countable (gpt m)).comp ((rdg_meas m).comp measurable_snd)
    exact (eit_cont.measurable.comp (h1.prodMk measurable_fst)).sub (eit_cont.measurable.comp (measurable_snd.prodMk measurable_fst))
  have mD (m : ℕ) : Measurable (D m) := by
    have : StronglyMeasurable fun t => ∫ a, (eit (gpt m (rdg m a)) t - eit a t) ∂M := (mE m).stronglyMeasurable.integral_prod_right'
    exact this.norm.measurable
  have b2 (m : ℕ) (a t : ℝ) : ‖eit (gpt m (rdg m a)) t - eit a t‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [eit_norm, eit_norm]; norm_num)
  have D2 (m : ℕ) (t : ℝ) : D m t ≤ 2 := (norm_integral_le_of_norm_le_const (Eventually.of_forall fun a => b2 m a t)).trans (by simp)
  have T (t : ℝ) : Tendsto (fun m => D m t) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => ∫ a, (eit (gpt m (rdg m a)) t - eit a t) ∂M) atTop (𝓝 (∫ _, (0:ℂ) ∂M)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun m => ((mE m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (integrable_const _) (fun m => Eventually.of_forall fun a => b2 m a t) (Eventually.of_forall fun a => ?_)
      have z : Tendsto (fun m : ℕ => |t| * (1 / (m:ℝ))) atTop (𝓝 0) := by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t|
      refine squeeze_zero_norm' ?_ z
      filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |a|] with m h1 h2
      exact (eit_lip _ _ _).trans (mul_le_mul_of_nonneg_left (rdg_near h1 h2) (abs_nonneg t))
    simpa using h.norm
  have mw (m : ℕ) := Measure.isProbabilityMeasure_map (μ := M) (rdg_meas m).aemeasurable
  refine ⟨fun m k => (M.map (rdg m)).real {k}, fun m => ∫ t, D m t ^ 2 ∂muh, fun m => ⟨fun k => measureReal_nonneg, ?_⟩, ?_, fun m q hq => ?_⟩
  · have := mw m
    simp
  · have h := tendsto_integral_of_dominated_convergence (μ := muh) (F := fun m t => D m t ^ 2) (f := fun _ => 0) (fun _ => 4) (fun m => ((mD m).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall fun t => by
        have p : 0 ≤ D m t := norm_nonneg _
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [D2 m t]) (Eventually.of_forall fun t => by simpa using (T t).pow 2)
    simpa using h
  · have := mw m
    have pw : IsProbabilityMeasure (mixw m fun k => (M.map (rdg m)).real {k}) := mixw_prob (fun k => measureReal_nonneg) (by
      simp)
    rw [Lf_dist (mft_L2 _ hq) (mft_L2 _ hq)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => sq_nonneg _) (Integrable.of_bound ((mD m).pow_const 2).aestronglyMeasurable 4 (Eventually.of_forall fun t => ?_)) (Eventually.of_forall fun t => ?_)
    · have p : 0 ≤ D m t := norm_nonneg _
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [D2 m t]
    · have e1 : ∫ a, eit a t ∂(mixw m fun k => (M.map (rdg m)).real {k}) = ∫ a, eit (gpt m (rdg m a)) t ∂M := by
        rw [mixw_int fun k => measureReal_nonneg, ← integral_fintype (f := fun k => eit (gpt m k) t) (Integrable.of_finite)]
        exact integral_map (rdg_meas m).aemeasurable (measurable_of_countable _).aestronglyMeasurable
      have i1 : Integrable (fun a => eit (gpt m (rdg m a)) t) M := by
        have h1 : Measurable fun a : ℝ => gpt m (rdg m a) := (measurable_of_countable (gpt m)).comp (rdg_meas m)
        exact Integrable.of_bound (eit_cont.measurable.comp (h1.prodMk measurable_const)).aestronglyMeasurable 1 (Eventually.of_forall fun a => (eit_norm _ _).le)
      beta_reduce
      rw [mft_eq, mft_eq, e1, ← smul_sub, ← integral_sub i1 (eit_int t), norm_smul, Real.norm_of_nonneg (gwt_pos q t).le]
      exact pow_le_pow_left₀ (mul_nonneg (gwt_pos q t).le (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (gwt_le hq t)) 2

/-- **Change of the variance.** -/
theorem gwt_diff {q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (t : ℝ) : (gwt q t - gwt q' t) ^ 2 ≤ |q - q'| * t ^ 2 := by
  wlog h : q ≤ q' generalizing q q'
  · have := this hq' hq (le_of_not_ge h); rwa [abs_sub_comm, ← neg_sub (gwt q t), neg_sq] at this
  have g1 := gwt_le hq t
  have g2 := gwt_pos q' t
  have e : gwt q' t = gwt q t * Real.exp (-((q' - q) * t ^ 2) / 2) := by rw [gwt, gwt, ← Real.exp_add]; congr 1; ring
  have h1 := Real.add_one_le_exp (-((q' - q) * t ^ 2) / 2)
  have h2 : gwt q' t ≤ gwt q t := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)])
  have h3 : gwt q t - gwt q' t ≤ (q' - q) * t ^ 2 / 2 := by
    rw [e]
    have p := gwt_pos q t
    have s : 0 ≤ (q' - q) * t ^ 2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_left h1 p.le, mul_le_mul_of_nonneg_right g1 s]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  have s : 0 ≤ (q' - q) * t ^ 2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)
  nlinarith

theorem mft_var (M : Measure ℝ) [IsProbabilityMeasure M] {q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') : ‖Lf (mft M q) - Lf (mft M q')‖ ^ 2 ≤ |q - q'| * ∫ t, t ^ 2 ∂muh := by
  rw [Lf_dist (mft_L2 _ hq) (mft_L2 _ hq'), ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => sq_nonneg _) (muh_sq.const_mul _) (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [mft_eq, mft_eq, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have : ‖∫ a, eit a t ∂M‖ ≤ 1 := (norm_integral_le_integral_norm _).trans (by simp [eit_norm])
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) this)).trans (gwt_diff hq hq' t)

/-- **Change of the points.** -/
theorem emt_near (y b : Fin n → ℝ) : ‖Lf (emt y) - Lf (emt b)‖ ^ 2 ≤ (∑ i, (y i - b i) ^ 2) / n * ∫ t, t ^ 2 ∂muh := by
  rw [Lf_dist (emt_L2 y) (emt_L2 b), ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => sq_nonneg _) (muh_sq.const_mul _) (Eventually.of_forall fun t => ?_)
  beta_reduce
  have n0 : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have e : emt y t - emt b t = (n:ℝ)⁻¹ • ∑ i, (ptf 0 (y i) t - ptf 0 (b i) t) := by
    rw [emt, emt, ← Finset.sum_sub_distrib, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
  have h1 : ‖∑ i, (ptf 0 (y i) t - ptf 0 (b i) t)‖ ≤ ∑ i, |t| * |y i - b i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ptf, ptf, ← smul_sub, norm_smul, Real.norm_of_nonneg (gwt_pos _ _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gwt_le le_rfl t)).trans (eit_lip _ _ _)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |t| * |y i - b i|)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ∑ i, (|t| * |y i - b i|) ^ 2 = t ^ 2 * ∑ i, (y i - b i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs, sq_abs]
  rw [h3] at h2
  rw [e, norm_smul, mul_pow, Real.norm_of_nonneg n0]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have np : (0:ℝ) < n := Nat.cast_pos.mpr h
    calc _ ≤ ((n:ℝ)⁻¹) ^ 2 * (n * (t ^ 2 * ∑ i, (y i - b i) ^ 2)) := mul_le_mul_of_nonneg_left (h4.trans h2) (sq_nonneg _)
      _ = _ := by field_simp
end Full
