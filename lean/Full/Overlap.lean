import Full.Thermal
/-! Inner products of two independent draws from a posterior law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Mean distance of the overlap of two independent draws from the number `q`. -/
def dv (ρ : Measure E) (q : ℝ) : ℝ := ∫ p, |⟪p.1, p.2⟫ - q| ∂(ρ.prod ρ)

theorem sp_nonneg (ρ : Measure E) : 0 ≤ sp ρ :=
  integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

theorem Ball.cv_le_sp (hρ : Ball ρ) {x : E} (hx : ‖x‖ ≤ 1) : ‖cv ρ x‖ ^ 2 ≤ sp ρ := by
  have := hρ.prob
  have cm := cv_meas ρ
  rw [← hρ.cv_gauss, ← inner_sq]
  have gs : Integrable (fun g : E => ‖cv ρ g‖ ^ 2) (stdGaussian E) :=
    ((norm_sq_int (E := E)).const_mul 16).mono' (by fun_prop : Measurable _).aestronglyMeasurable (Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hρ.cv_norm g) 2).trans (le_of_eq (by ring)))
  refine integral_mono (by simpa [sq] using inner_sq_int (cv ρ x) (cv ρ x)) gs fun g => ?_
  simp only
  rw [← hρ.cv_symm, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)) 2

theorem Ball.two_bd (hρ : Ball ρ) : ∀ᵐ p ∂(ρ.prod ρ), ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
  have := hρ.prob
  exact (Measure.quasiMeasurePreserving_fst.ae hρ.bd).and (Measure.quasiMeasurePreserving_snd.ae hρ.bd)

theorem Ball.dv_int (hρ : Ball ρ) (q : ℝ) : Integrable (fun p : E × E => |⟪p.1, p.2⟫ - q|) (ρ.prod ρ) := by
  have := hρ.prob
  refine Integrable.of_bound (by fun_prop) (1 + |q|) (hρ.two_bd.mono fun p hp => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add (inner_le_one hp.1 hp.2) le_rfl)

theorem dv_nonneg (ρ : Measure E) (q : ℝ) : 0 ≤ dv ρ q := integral_nonneg fun _ => abs_nonneg _

theorem Ball.dv_tri (hρ : Ball ρ) (q q' : ℝ) : dv ρ q ≤ dv ρ q' + |q' - q| := by
  have := hρ.prob
  have h : dv ρ q ≤ ∫ p, (|⟪p.1, p.2⟫ - q'| + |q' - q|) ∂(ρ.prod ρ) :=
    integral_mono (hρ.dv_int q) ((hρ.dv_int q').fun_add (integrable_const _)) fun p => abs_sub_le _ _ _
  rw [integral_add (hρ.dv_int q') (integrable_const _)] at h
  simpa [dv] using h

/-- Second moment of the overlap around the squared length of the mean. -/
theorem Ball.ov_sq (hρ : Ball ρ) : ∫ p, (⟪p.1, p.2⟫ - ‖mn ρ‖ ^ 2) ^ 2 ∂(ρ.prod ρ) = sp ρ + 2 * ⟪mn ρ, cv ρ (mn ρ)⟫ := by
  have := hρ.prob
  set m := mn ρ with hm
  have i0 : Integrable (fun p : E × E => (⟪p.1, p.2⟫ - ‖m‖ ^ 2) ^ 2) (ρ.prod ρ) := by
    refine Integrable.of_bound (by fun_prop) ((1 + 1) ^ 2) (hρ.two_bd.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (inner_le_one hp.1 hp.2) ?_)) 2
    rw [abs_of_nonneg (sq_nonneg _)]; exact hρ.mn_sq_le
  rw [integral_prod _ i0]
  have e (v : E) : ∫ v', (⟪v, v'⟫ - ‖m‖ ^ 2) ^ 2 ∂ρ = ⟪v - m, cv ρ (v - m)⟫ + 2 * ⟪m, cv ρ (v - m)⟫ + ⟪m, cv ρ m⟫ +
      ⟪v - m, m⟫ ^ 2 := by
    have e1 (v' : E) : (⟪v, v'⟫ - ‖m‖ ^ 2) ^ 2 = ⟪v' - m, v - m⟫ * ⟪v' - m, v - m⟫ + 2 * (⟪v' - m, v - m⟫ * ⟪v' - m, m⟫) +
        ⟪v' - m, m⟫ * ⟪v' - m, m⟫ + 2 * (⟪v - m, m⟫ * ⟪v' - m, v⟫) + ⟪v - m, m⟫ ^ 2 := by
      have a : ⟪v, v'⟫ - ‖m‖ ^ 2 = ⟪v' - m, v - m⟫ + ⟪v' - m, m⟫ + ⟪v - m, m⟫ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
        rw [real_inner_comm v v', real_inner_comm m v]; ring
      have b : ⟪v' - m, v⟫ = ⟪v' - m, v - m⟫ + ⟪v' - m, m⟫ := by rw [← inner_add_right]; congr 1; abel
      rw [a, b]; ring
    simp_rw [e1]
    have j1 := hρ.pr_int (v - m) (v - m)
    have j2 := (hρ.pr_int (v - m) m).const_mul 2
    have j3 := hρ.pr_int m m
    have j4 : Integrable (fun v' => 2 * (⟪v - m, m⟫ * ⟪v' - m, v⟫)) ρ :=
      (((hρ.id_int.sub (integrable_const m)).inner_const v).const_mul _).const_mul 2
    rw [← hm] at j1 j2 j3
    rw [integral_add (((j1.fun_add j2).fun_add j3).fun_add j4) (integrable_const _), integral_add ((j1.fun_add j2).fun_add j3) j4,
      integral_add (j1.fun_add j2) j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, hρ.mn_sub,
      ← hρ.cv_inner, ← hρ.cv_inner, ← hρ.cv_inner]
    simp [← hm]
  simp_rw [e]
  have cm := cv_meas ρ
  have b1 : Integrable (fun v => ⟪v - m, cv ρ (v - m)⟫) ρ := by
    refine Integrable.of_bound (by fun_prop : Measurable fun v => ⟪v - m, cv ρ (v - m)⟫).aestronglyMeasurable
      (2 * (4 * 2)) (hρ.ctr.mono fun v hv => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hv ((hρ.cv_norm _).trans (mul_le_mul_of_nonneg_left hv (by norm_num)))
      (norm_nonneg _) (by norm_num))
  have b2 : Integrable (fun v => 2 * ⟪m, cv ρ (v - m)⟫) ρ := by
    simp_rw [← hρ.cv_symm m]
    exact ((hρ.id_int.sub (integrable_const m)).const_inner _).const_mul 2
  have b3 := hρ.sq_int m
  rw [← hm] at b3
  rw [integral_add ((b1.fun_add b2).fun_add (integrable_const _)) b3, integral_add (b1.fun_add b2) (integrable_const _),
    integral_add b1 b2, integral_const_mul]
  have z : ∫ v, ⟪m, cv ρ (v - m)⟫ ∂ρ = 0 := by
    simp_rw [← hρ.cv_symm m, real_inner_comm (_ - m)]
    rw [hρ.mn_sub, ← hm, sub_self, inner_zero_left]
  have y : ∫ v, ⟪v - m, m⟫ ^ 2 ∂ρ = ⟪m, cv ρ m⟫ := by rw [hρ.cv_inner]; simp_rw [sq]; rfl
  rw [z, y, hρ.sp_eq]
  simp [← hm]; ring

theorem lin_sqrt {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : √x ≤ ε + x / (4 * ε) := by
  have h : √x ^ 2 = x := Real.sq_sqrt hx
  have : ε + x / (4 * ε) - √x = (2 * ε - √x) ^ 2 / (4 * ε) := by field_simp; rw [sub_sq, h]; ring
  have h2 : 0 ≤ (2 * ε - √x) ^ 2 / (4 * ε) := by positivity
  linarith

theorem lin_abs {x ε : ℝ} (hε : 0 < ε) : |x| ≤ ε + x ^ 2 / (4 * ε) := by
  rw [← Real.sqrt_sq_eq_abs]; exact lin_sqrt (sq_nonneg x) hε

/-- **Concentration of the overlap for a small spread.** -/
theorem Ball.dv_le (hρ : Ball ρ) {ε : ℝ} (hε : 0 < ε) :
    dv ρ (‖mn ρ‖ ^ 2) ≤ ε + (1 / ε + 1 / ε ^ 3) * sp ρ := by
  have := hρ.prob
  set m := mn ρ with hm
  have i0 : Integrable (fun p : E × E => (⟪p.1, p.2⟫ - ‖m‖ ^ 2) ^ 2) (ρ.prod ρ) := by
    refine Integrable.of_bound (by fun_prop) ((1 + 1) ^ 2) (hρ.two_bd.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (inner_le_one hp.1 hp.2) ?_)) 2
    rw [abs_of_nonneg (sq_nonneg _)]; exact hρ.mn_sq_le
  have h1 : dv ρ (‖m‖ ^ 2) ≤ ∫ p, (ε / 2 + (⟪p.1, p.2⟫ - ‖m‖ ^ 2) ^ 2 / (4 * (ε / 2))) ∂(ρ.prod ρ) :=
    integral_mono (hρ.dv_int _) ((integrable_const _).fun_add (i0.div_const _)) fun p => lin_abs (by positivity)
  rw [integral_add (integrable_const _) (i0.div_const _), integral_div _ (fun p : E × E => (⟪p.1, p.2⟫ - ‖m‖ ^ 2) ^ 2), hρ.ov_sq, ← hm] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h2 : ⟪m, cv ρ m⟫ ≤ √(sp ρ) := by
    have a := mn_norm hρ
    refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ((mul_le_of_le_one_left (norm_nonneg _) a).trans ?_)
    exact Real.le_sqrt_of_sq_le (hρ.cv_le_sp a)
  have h3 := lin_sqrt (ε := ε ^ 2 / 2) (sp_nonneg ρ) (by positivity)
  have h4 := (sp_nonneg ρ)
  have h5 : (sp ρ + 2 * ⟪m, cv ρ m⟫) / (4 * (ε / 2)) ≤ (sp ρ + 2 * (ε ^ 2 / 2 + sp ρ / (4 * (ε ^ 2 / 2)))) / (4 * (ε / 2)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity); linarith
  have h6 : (sp ρ + 2 * (ε ^ 2 / 2 + sp ρ / (4 * (ε ^ 2 / 2)))) / (4 * (ε / 2)) = ε / 2 + (1 / (2 * ε) + 1 / (2 * ε ^ 3)) * sp ρ := by
    field_simp; ring
  have h7 : (1 / (2 * ε) + 1 / (2 * ε ^ 3)) * sp ρ ≤ (1 / ε + 1 / ε ^ 3) * sp ρ := by
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) h4
    · exact one_div_le_one_div_of_le hε (by linarith)
    · exact one_div_le_one_div_of_le (by positivity) (by linarith [pow_pos hε 3])
  linarith

/-- The mean itself is close to `q` if the overlaps are. -/
theorem Ball.mn_dv (hρ : Ball ρ) (q : ℝ) : |‖mn ρ‖ ^ 2 - q| ≤ dv ρ q := by
  have := hρ.prob
  have i : Integrable (fun p : E × E => ⟪p.1, p.2⟫) (ρ.prod ρ) :=
    Integrable.of_bound (by fun_prop) 1 (hρ.two_bd.mono fun p hp => inner_le_one hp.1 hp.2)
  have e : ‖mn ρ‖ ^ 2 - q = ∫ p : E × E, (⟪p.1, p.2⟫ - q) ∂(ρ.prod ρ) := by
    rw [integral_sub i (integrable_const _), integral_prod _ i, hρ.mn_two]; simp
  rw [e]; exact abs_integral_le_integral_abs

theorem Ball.mn_dv_avg (hρ : Ball ρ) (q : ℝ) : ∫ v, |⟪v, mn ρ⟫ - q| ∂ρ ≤ dv ρ q := by
  have := hρ.prob
  rw [dv, integral_prod _ (hρ.dv_int q)]
  have i1 : Integrable (fun v => |⟪v, mn ρ⟫ - q|) ρ := ((hρ.id_int.inner_const _).sub (integrable_const _)).abs
  refine integral_mono i1 (hρ.dv_int q).integral_prod_left fun v => ?_
  simp only
  have e : ⟪v, mn ρ⟫ - q = ∫ v', (⟪v, v'⟫ - q) ∂ρ := by
    rw [integral_sub (hρ.id_int.const_inner v) (integrable_const _), mn_inner hρ]; simp
  rw [e]; exact abs_integral_le_integral_abs

end Full
