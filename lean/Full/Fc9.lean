import Full.Fc8
/-! **Averages of a fitted function** at perturbed points converge to those of the limit function. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r C : ℝ} {p : ℕ} {ψ : ℝ → ℝ}

/-- The part of `1 + b²` where `b` is large. -/
def tcz (K b : ℝ) : ℝ := if K / 2 < |b| then 1 + b ^ 2 else 0
theorem tcz_meas (K : ℝ) : Measurable (tcz K) := by unfold tcz; exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
theorem tcz_nn (K b : ℝ) : 0 ≤ tcz K b := by unfold tcz; split_ifs <;> positivity
theorem tcz_le (K b : ℝ) : tcz K b ≤ 1 + b ^ 2 := by unfold tcz; split_ifs <;> [exact le_rfl; positivity]

/-- **Pointwise comparison.** -/
theorem pt_cmp (p1 : p ≠ 0) (hp : ∀ a b : ℝ, |a - b| ^ p ≤ 2 * (|a| ^ p + |b| ^ p)) (cψ : Continuous ψ) (C0 : 0 < C) (gψ : ∀ x, |ψ x| ^ p ≤ C * (1 + x ^ 2)) {K η : ℝ} (hK : 1 ≤ K) (hη : 0 < η) :
    ∃ ε > 0, ∃ A > 0, ∀ ψh : ℝ → ℝ, (∀ x, |x| ≤ K → |ψh x - ψ x| ≤ ε) → (∀ x, |ψh x| ^ p ≤ C * (1 + x ^ 2)) → ∀ y b, |ψh y - ψ b| ^ p ≤ η + A * (y - b) ^ 2 + 6 * C * tcz K b := by
  set ε := min (η / 2) (1 / 2) with hε
  have e0 : 0 < ε := lt_min (half_pos hη) (by norm_num)
  have e1 : 2 * ε ≤ η := by linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
  have e2 : 2 * ε ≤ 1 := by linarith [min_le_right (η / 2) (1 / 2 : ℝ)]
  have e3 : (2 * ε) ^ p ≤ η := (pow_le_of_le_one (by positivity) e2 p1).trans e1
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-K) K) cψ.continuousOn) ε e0
  refine ⟨ε, e0, 34 * C + 4 * C * (1 + K ^ 2) / δ ^ 2, by positivity, fun ψh h1 h2 y b => ?_⟩
  have g : |ψh y - ψ b| ^ p ≤ 2 * C * (1 + y ^ 2) + 2 * C * (1 + b ^ 2) := (hp _ _).trans (by linarith [h2 y, gψ b])
  have g2 : |ψh y - ψ b| ^ p ≤ 4 * C * (y - b) ^ 2 + 6 * C * (1 + b ^ 2) := by
    refine g.trans ?_
    have : y ^ 2 ≤ 2 * (y - b) ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (y - 2 * b)]
    nlinarith
  have s0 := sq_nonneg (y - b)
  have q0 : 0 ≤ 4 * C * (1 + K ^ 2) / δ ^ 2 * (y - b) ^ 2 := by positivity
  have q1 : 0 ≤ C * (y - b) ^ 2 := by positivity
  rw [add_mul]
  by_cases hb : K / 2 < |b|
  · rw [tcz, if_pos hb]; linarith
  rw [tcz, if_neg hb, mul_zero, add_zero]
  push Not at hb
  have hb2 : b ^ 2 ≤ K ^ 2 / 4 := by rw [← sq_abs b]; nlinarith [abs_nonneg b]
  by_cases hy : |y| ≤ K
  · have yI : y ∈ Icc (-K) K := abs_le.mp hy
    have bI : b ∈ Icc (-K) K := abs_le.mp (hb.trans (by linarith))
    by_cases hd : dist y b < δ
    · have a := hδ y yI b bI hd
      rw [Real.dist_eq] at a
      have a2 : |ψh y - ψ b| ≤ 2 * ε := (abs_sub_le _ (ψ y) _).trans (by linarith [h1 y hy])
      linarith [(pow_le_pow_left₀ (abs_nonneg _) a2 p).trans e3]
    · push Not at hd
      rw [Real.dist_eq] at hd
      have d2 : δ ^ 2 ≤ (y - b) ^ 2 := by rw [← sq_abs (y - b)]; exact pow_le_pow_left₀ δ0.le hd 2
      have y2 : y ^ 2 ≤ K ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have a1 : 4 * C * (1 + K ^ 2) ≤ 4 * C * (1 + K ^ 2) / δ ^ 2 * (y - b) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left d2 (by positivity)
      have a2 : 2 * C * (1 + y ^ 2) + 2 * C * (1 + b ^ 2) ≤ 4 * C * (1 + K ^ 2) := by nlinarith [sq_nonneg K]
      linarith
  · push Not at hy
    have a1 : K / 2 ≤ |y - b| := by have := abs_sub_abs_le_abs_sub y b; linarith
    have a2 : K ^ 2 / 4 ≤ (y - b) ^ 2 := by rw [← sq_abs (y - b)]; nlinarith
    have a3 : 1 + b ^ 2 ≤ 5 * (y - b) ^ 2 := by nlinarith
    have a4 := mul_le_mul_of_nonneg_left a3 C0.le
    linarith

/-- The integral of the large part is small. -/
theorem tail_cz {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ] {B : T → ℝ} (mB : Measurable B) (iB : Integrable (fun x => B x ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 1 ≤ K ∧ Integrable (fun x => tcz K (B x)) μ ∧ ∫ x, tcz K (B x) ∂μ < ε := by
  have i1 : Integrable (fun x => 1 + B x ^ 2) μ := (integrable_const 1).add iB
  have bd (K : ℝ) (x : T) : ‖tcz K (B x)‖ ≤ 1 + B x ^ 2 := by rw [Real.norm_of_nonneg (tcz_nn _ _)]; exact tcz_le _ _
  have T : Tendsto (fun k : ℕ => ∫ x, tcz k (B x) ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => ((tcz_meas k).comp mB).aestronglyMeasurable) i1 (fun k => Eventually.of_forall fun x => bd k x) (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |B x|)] with k hk
    rw [tcz, if_neg (by linarith)]
  rw [integral_zero] at T
  obtain ⟨k, h1, h2⟩ := ((eventually_ge_atTop 1).and (T.eventually (gt_mem_nhds hε))).exists
  exact ⟨k, by exact_mod_cast h1, i1.mono' ((tcz_meas k).comp mB).aestronglyMeasurable (Eventually.of_forall fun x => bd k x), h2⟩

end Full
