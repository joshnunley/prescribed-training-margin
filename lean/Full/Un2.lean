import Full.Un1
import Full.Thm1
/-! **One more observation**: averages of a row under a mixture of directions. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f s g : ℝ → ℝ} {v w : E}

theorem Bdd.pos (S : Bdd s) (x : ℝ) : 0 < s x := by
  obtain ⟨c, C, c0, h⟩ := S.bd
  exact c0.trans_le (h x).1

theorem Bdd.dns (S : Bdd s) : Dns s := by
  obtain ⟨c, C, c0, h⟩ := S.bd
  have C0 : 0 < C := c0.trans_le ((h 0).1.trans (h 0).2)
  have b (x : ℝ) : |s x| ≤ C := by rw [abs_of_pos (S.pos x)]; exact (h x).2
  have i := Integrable.of_bound (μ := g1) S.meas.aestronglyMeasurable C (Eventually.of_forall b)
  refine ⟨S.meas, fun x => (S.pos x).le, i, S.one, ?_, ?_⟩
  · refine Integrable.of_bound (measurable_klFun.comp S.meas).aestronglyMeasurable ((C + 1) ^ 2) (Eventually.of_forall fun x => ?_)
    have p := S.pos x
    rw [Real.norm_of_nonneg (klFun_nonneg p.le)]
    refine (kl_le_sq p.le).trans (sq_le_sq' ?_ ?_) <;> linarith [(h x).2]
  · refine (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).mul_const C).mono' (by have := S.meas; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left (b x) (sq_nonneg _)

/-- First and second moments of a density. -/
def m1d (g : ℝ → ℝ) : ℝ := ∫ x, x * g x ∂g1
def m2d (g : ℝ → ℝ) : ℝ := ∫ x, x ^ 2 * g x ∂g1

theorem Dns.i1 (D : Dns g) : Integrable (fun x => x * g x) g1 := by
  refine (D.int.add D.two).mono' (by have := D.meas; fun_prop) (Eventually.of_forall fun x => ?_)
  have := D.nn x
  rw [norm_mul, Real.norm_of_nonneg this, Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

theorem Dns.m2_nn (D : Dns g) : 0 ≤ m2d g := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (D.nn x)

/-- Coordinates of a Gaussian vector along `v` and off `v`. -/
theorem spl_mp (hv : ‖v‖ = 1) : MeasurePreserving (fun p : ℝ × E => p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) (g1.prod (stdGaussian E)) (stdGaussian E) := ⟨by fun_prop, split_dir hv⟩

theorem ip_mp (hv : ‖v‖ = 1) : MeasurePreserving (fun x : E => ⟪x, v⟫) (stdGaussian E) g1 := ⟨by fun_prop, inner_law hv⟩

theorem ip_mom (m : E) : Integrable (fun x : E => ⟪x, m⟫) (stdGaussian E) ∧ ∫ x, ⟪x, m⟫ ∂(stdGaussian E) = 0 ∧ Integrable (fun x : E => ⟪x, m⟫ ^ 2) (stdGaussian E) ∧ ∫ x, ⟪x, m⟫ ^ 2 ∂(stdGaussian E) = ‖m‖ ^ 2 := by
  have h2 : Integrable (fun x : ℝ => x ^ 2) g1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have x1 : ∫ x : ℝ, x ^ 2 ∂g1 = 1 := by
    have := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    simpa [variance_id_gaussianReal] using this.symm
  by_cases h0 : m = 0
  · subst h0; simp
  · have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hu : ‖‖m‖⁻¹ • m‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have M := ip_mp hu
    have e (x : E) : ⟪x, m⟫ = ‖m‖ * ⟪x, ‖m‖⁻¹ • m⟫ := by rw [real_inner_smul_right, mul_inv_cancel_left₀ hn]
    have i1 := M.integrable_comp_of_integrable (g1_id_int.const_mul ‖m‖)
    have i2 := M.integrable_comp_of_integrable (h2.const_mul (‖m‖ ^ 2))
    have a1 := integral_map (μ := stdGaussian E) (f := fun y : ℝ => ‖m‖ * y) M.measurable.aemeasurable (by fun_prop)
    have a2 := integral_map (μ := stdGaussian E) (f := fun y : ℝ => ‖m‖ ^ 2 * y ^ 2) M.measurable.aemeasurable (by fun_prop)
    rw [M.map_eq, integral_const_mul] at a1 a2
    have z : ∫ x : ℝ, x ∂g1 = 0 := by rw [g1]; exact integral_id_gaussianReal
    rw [z, mul_zero] at a1
    rw [x1, mul_one] at a2
    refine ⟨i1.congr (Eventually.of_forall fun x => (e x).symm), ?_, i2.congr (Eventually.of_forall fun x => ?_), ?_⟩
    · rw [a1]; exact integral_congr_ae (Eventually.of_forall e)
    · simp only [Function.comp]; rw [e x, mul_pow]
    · rw [a2]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [e x, mul_pow])

/-- **Moments of a row with direction `v`.** -/
theorem Dns.row (D : Dns g) (hv : ‖v‖ = 1) (w : E) : (Integrable (fun x : E => g ⟪x, v⟫) (stdGaussian E) ∧ ∫ x : E, g ⟪x, v⟫ ∂(stdGaussian E) = 1) ∧
    (Integrable (fun x : E => ⟪x, w⟫ * g ⟪x, v⟫) (stdGaussian E) ∧ ∫ x : E, ⟪x, w⟫ * g ⟪x, v⟫ ∂(stdGaussian E) = m1d g * ⟪v, w⟫) ∧
    (Integrable (fun x : E => ⟪x, w⟫ ^ 2 * g ⟪x, v⟫) (stdGaussian E) ∧ ∫ x : E, ⟪x, w⟫ ^ 2 * g ⟪x, v⟫ ∂(stdGaussian E) ≤ ‖w‖ ^ 2 * (1 + m2d g)) := by
  have mg := D.meas
  have M := ip_mp hv
  have T := spl_mp hv
  set w' := w - ⟪v, w⟫ • v with hw'
  have e1 (p : ℝ × E) : ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), v⟫ = p.1 := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
  have e2 (p : ℝ × E) : ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), w⟫ = p.1 * ⟪v, w⟫ + ⟪p.2, w'⟫ := by
    simp only [hw', inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring
  obtain ⟨a1, a2, a3, a4⟩ := ip_mom w'
  have nw : ⟪v, w⟫ ^ 2 + ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hw', norm_sub_sq_real, norm_smul, hv, mul_one, real_inner_smul_right, real_inner_comm, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨⟨M.integrable_comp_of_integrable D.int, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← D.one, ← M.map_eq, integral_map M.measurable.aemeasurable mg.aestronglyMeasurable]
  all_goals
    have j1 : Integrable (fun p : ℝ × E => (p.1 * g p.1) * ⟪v, w⟫) (g1.prod (stdGaussian E)) := (D.i1.mul_const _).comp_fst _
    have j2 : Integrable (fun p : ℝ × E => g p.1 * ⟪p.2, w'⟫) (g1.prod (stdGaussian E)) := D.int.mul_prod a1
    have k1 : Integrable (fun p : ℝ × E => (p.1 ^ 2 * g p.1) * ⟪v, w⟫ ^ 2) (g1.prod (stdGaussian E)) := (D.two.mul_const _).comp_fst _
    have k2 : Integrable (fun p : ℝ × E => (p.1 * g p.1) * ⟪p.2, w'⟫) (g1.prod (stdGaussian E)) := D.i1.mul_prod a1
    have k3 : Integrable (fun p : ℝ × E => g p.1 * ⟪p.2, w'⟫ ^ 2) (g1.prod (stdGaussian E)) := D.int.mul_prod a3
    have q0 (c : ℝ → ℝ) (r : ℝ) : ∫ p : ℝ × E, c p.1 * r ∂(g1.prod (stdGaussian E)) = (∫ x, c x ∂g1) * r := by
      rw [integral_mul_const, integral_fun_fst c]; simp
    have q1 (c : ℝ → ℝ) (k : E → ℝ) : ∫ p : ℝ × E, c p.1 * k p.2 ∂(g1.prod (stdGaussian E)) = (∫ x, c x ∂g1) * ∫ z, k z ∂(stdGaussian E) := integral_prod_mul c k
  · refine (T.integrable_comp (by fun_prop)).mp ((j1.add j2).congr (Eventually.of_forall fun p => ?_))
    simp only [Function.comp, e1, e2, Pi.add_apply]; ring
  · have := integral_map (μ := g1.prod (stdGaussian E)) (f := fun x : E => ⟪x, w⟫ * g ⟪x, v⟫) T.measurable.aemeasurable (by fun_prop)
    rw [T.map_eq] at this
    rw [this]
    have e (p : ℝ × E) : ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), w⟫ * g ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), v⟫ = (p.1 * g p.1) * ⟪v, w⟫ + g p.1 * ⟪p.2, w'⟫ := by rw [e1, e2]; ring
    simp only [e]
    rw [integral_add j1 j2, q0 (fun x => x * g x), q1 g fun z => ⟪z, w'⟫, a2, mul_zero, add_zero, m1d]
  · refine (T.integrable_comp (by fun_prop)).mp (((k1.add (k2.const_mul (2 * ⟪v, w⟫))).add k3).congr (Eventually.of_forall fun p => ?_))
    simp only [Function.comp, e1, e2, Pi.add_apply]; ring
  · have := integral_map (μ := g1.prod (stdGaussian E)) (f := fun x : E => ⟪x, w⟫ ^ 2 * g ⟪x, v⟫) T.measurable.aemeasurable (by fun_prop)
    rw [T.map_eq] at this
    rw [this]
    have e (p : ℝ × E) : ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), w⟫ ^ 2 * g ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), v⟫ = (p.1 ^ 2 * g p.1) * ⟪v, w⟫ ^ 2 + 2 * ⟪v, w⟫ * ((p.1 * g p.1) * ⟪p.2, w'⟫) + g p.1 * ⟪p.2, w'⟫ ^ 2 := by rw [e1, e2]; ring
    simp only [e]
    have k12 : Integrable (fun p : ℝ × E => (p.1 ^ 2 * g p.1) * ⟪v, w⟫ ^ 2 + 2 * ⟪v, w⟫ * ((p.1 * g p.1) * ⟪p.2, w'⟫)) (g1.prod (stdGaussian E)) := k1.add (k2.const_mul _)
    rw [integral_add k12 k3, integral_add k1 (k2.const_mul _), integral_const_mul, q1 (fun x => x * g x) fun z => ⟪z, w'⟫, q1 g fun z => ⟪z, w'⟫ ^ 2, a2, a4, D.one, q0 fun x => x ^ 2 * g x]
    have m := D.m2_nn
    simp only [mul_zero, add_zero, one_mul]
    change m2d g * _ + _ ≤ _
    nlinarith [sq_nonneg ⟪v, w⟫, sq_nonneg ‖w'‖]

/-- **Moments of a row under a mixture of directions** with weights `l`. -/
theorem Dns.mix (D : Dns g) {ρ : Measure E} (hρ : Sph ρ) {l : E → ℝ} (ml : Measurable l) (l0 : ∀ v, 0 ≤ l v) (il : Integrable l ρ) (w : E) :
    (Integrable (fun x : E => ∫ v, l v * g ⟪x, v⟫ ∂ρ) (stdGaussian E) ∧ ∫ x : E, ∫ v, l v * g ⟪x, v⟫ ∂ρ ∂(stdGaussian E) = ∫ v, l v ∂ρ) ∧
    (Integrable (fun x : E => ⟪x, w⟫ * ∫ v, l v * g ⟪x, v⟫ ∂ρ) (stdGaussian E) ∧ ∫ x : E, ⟪x, w⟫ * ∫ v, l v * g ⟪x, v⟫ ∂ρ ∂(stdGaussian E) = m1d g * ∫ v, l v * ⟪v, w⟫ ∂ρ) ∧
    (Integrable (fun x : E => ⟪x, w⟫ ^ 2 * ∫ v, l v * g ⟪x, v⟫ ∂ρ) (stdGaussian E) ∧ ∫ x : E, ⟪x, w⟫ ^ 2 * ∫ v, l v * g ⟪x, v⟫ ∂ρ ∂(stdGaussian E) ≤ ‖w‖ ^ 2 * (1 + m2d g) * ∫ v, l v ∂ρ) := by
  have := hρ.prob
  have mg := D.meas
  have key (φ : E → ℝ) (mφ : Measurable φ) (C : ℝ) (h : ∀ v : E, ‖v‖ = 1 → Integrable (fun x : E => φ x * g ⟪x, v⟫) (stdGaussian E) ∧ ∫ x : E, |φ x| * g ⟪x, v⟫ ∂(stdGaussian E) ≤ C) :
      Integrable (fun x : E => φ x * ∫ v, l v * g ⟪x, v⟫ ∂ρ) (stdGaussian E) ∧ ∫ x : E, φ x * ∫ v, l v * g ⟪x, v⟫ ∂ρ ∂(stdGaussian E) = ∫ v, l v * ∫ x : E, φ x * g ⟪x, v⟫ ∂(stdGaussian E) ∂ρ := by
    have m : Measurable fun q : E × E => l q.2 * (φ q.1 * g ⟪q.1, q.2⟫) := by fun_prop
    have J : Integrable (fun q : E × E => l q.2 * (φ q.1 * g ⟪q.1, q.2⟫)) ((stdGaussian E).prod ρ) := by
      rw [integrable_prod_iff' m.aestronglyMeasurable]
      refine ⟨hρ.nm.mono fun v hv => (h v hv).1.const_mul (l v), (il.mul_const C).mono' m.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (hρ.nm.mono fun v hv => ?_)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have e (x : E) : ‖l v * (φ x * g ⟪x, v⟫)‖ = l v * (|φ x| * g ⟪x, v⟫) := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (l0 v), Real.norm_of_nonneg (D.nn _), Real.norm_eq_abs]
      simp only [e]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h v hv).2 (l0 v)
    have e (x : E) : ∫ v, l v * (φ x * g ⟪x, v⟫) ∂ρ = φ x * ∫ v, l v * g ⟪x, v⟫ ∂ρ := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
    constructor
    · exact J.integral_prod_left.congr (Eventually.of_forall e)
    · have sw := integral_integral_swap (f := fun x v => l v * (φ x * g ⟪x, v⟫)) (μ := stdGaussian E) (ν := ρ) J
      simp only [e] at sw
      rw [sw]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only; rw [integral_const_mul])
  have r (v : E) (hv : ‖v‖ = 1) := D.row hv w
  refine ⟨?_, ?_, ?_⟩
  · have := key (fun _ => 1) measurable_const 1 fun v hv => ⟨by simpa using (r v hv).1.1, by simpa using (r v hv).1.2.le⟩
    simp only [one_mul] at this
    refine ⟨this.1, this.2.trans (integral_congr_ae (hρ.nm.mono fun v hv => ?_))⟩
    simp only; rw [(r v hv).1.2, mul_one]
  · have := key (fun x => ⟪x, w⟫) (by fun_prop) (1 + ‖w‖ ^ 2 * (1 + m2d g)) fun v hv => ⟨(r v hv).2.1.1, by
      have := integral_mono_of_nonneg (Eventually.of_forall fun x : E => mul_nonneg (abs_nonneg ⟪x, w⟫) (D.nn ⟪x, v⟫)) ((r v hv).1.1.add (r v hv).2.2.1) (Eventually.of_forall fun x => by
        have := D.nn ⟪x, v⟫
        simp only [Pi.add_apply]
        nlinarith [sq_abs ⟪x, w⟫, sq_nonneg (|⟪x, w⟫| - 1)])
      rw [integral_add' (r v hv).1.1 (r v hv).2.2.1, (r v hv).1.2] at this
      linarith [(r v hv).2.2.2]⟩
    refine ⟨this.1, this.2.trans ?_⟩
    rw [← integral_const_mul]
    refine integral_congr_ae (hρ.nm.mono fun v hv => ?_)
    simp only; rw [(r v hv).2.1.2]; ring
  · have := key (fun x => ⟪x, w⟫ ^ 2) (by fun_prop) (‖w‖ ^ 2 * (1 + m2d g)) fun v hv => ⟨(r v hv).2.2.1, (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => congrArg (· * g ⟪x, v⟫) (abs_of_nonneg (sq_nonneg ⟪x, w⟫))))).trans (r v hv).2.2.2⟩
    refine ⟨this.1, this.2.trans_le ?_⟩
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (l0 v) (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (D.nn _))) (il.const_mul _) (hρ.nm.mono fun v hv => ?_)
    simp only; rw [mul_comm (_ * _) (l v)]
    exact mul_le_mul_of_nonneg_left (r v hv).2.2.2 (l0 v)
end Full
