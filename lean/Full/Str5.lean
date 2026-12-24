import Full.Str4
/-! **Strong signals** in two Gaussian classes: the errors before the peak. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {u b s c : ℝ} {y0 : ℝ → ℝ}

/-- From logarithms to ratios. -/
theorem rat_exp' {ι : Type} {F : Filter ι} {q E : ι → ℝ} (h : Tendsto (fun i => Real.log (q i) / E i) F (𝓝 1)) (hq : ∀ᶠ i in F, 0 < q i) (hE : ∀ᶠ i in F, 0 < E i) (hc : Tendsto E F (𝓝 c)) : Tendsto q F (𝓝 (Real.exp c)) := by
  have a := (Real.continuous_exp.tendsto _).comp (h.mul hc)
  rw [one_mul] at a
  refine a.congr' ?_
  filter_upwards [hE, hq] with i e hq
  simp only [Function.comp]
  rw [div_mul_cancel₀ _ e.ne', Real.exp_log hq]

theorem rat_top' {ι : Type} {F : Filter ι} {q E : ι → ℝ} (h : Tendsto (fun i => Real.log (q i) / E i) F (𝓝 1)) (hq : ∀ᶠ i in F, 0 < q i) (hE : Tendsto E F atTop) : Tendsto q F atTop := by
  have a := Real.tendsto_exp_atTop.comp (h.pos_mul_atTop one_pos hE)
  refine a.congr' ?_
  filter_upwards [hE.eventually_gt_atTop 0, hq] with i e hq
  simp only [Function.comp]
  rw [div_mul_cancel₀ _ e.ne', Real.exp_log hq]

/-- The peak as a function of the signal. -/
structure Pk (u : ℝ) (X : ℝ → ℝ) : Prop where
  dom : ∀ μ > 0, vK (X μ) < u ^ 2
  eq : ∀ μ > 0, m0 μ u * pK (X μ) = u ^ 2 * lx (u ^ 2) (X μ)
  km : ∀ μ > 0, kmax (locf μ) (pg μ u) u = max 0 (kx (m0 μ u) (u ^ 2) (X μ))
  opt : ∀ μ > 0, ∀ κ x, 0 ≤ κ → x < X μ → kx (m0 μ u) (u ^ 2) x = κ → bopt (locf μ) (pg μ u) (u ^ 2) κ = pP (-(μ ^ 2 * lx (u ^ 2) x / m0 μ u))
  ex : ∀ μ > 0, ∀ κ, 0 ≤ κ → κ < kmax (locf μ) (pg μ u) u → ∃ x, x < X μ ∧ kx (m0 μ u) (u ^ 2) x = κ
  tst : ∀ μ > 0, 0 < kmax (locf μ) (pg μ u) u → ∀ t, Dk (nuf (locf μ) (pg μ u)) (kmax (locf μ) (pg μ u) u) t ≤ ENNReal.ofReal (u ^ 2) → Rtt (locf μ) (pg μ u) t = pP (-(μ ^ 2 * lx (u ^ 2) (X μ) / m0 μ u))

theorem pk_ex (hu : 0 < u) : ∃ X, Pk u X := by
  have := fun μ : {μ : ℝ // 0 < μ} => normal_integral μ.2 hu
  choose X h using this
  obtain ⟨Y, e⟩ : ∃ Y : ℝ → ℝ, ∀ {μ : ℝ} (hμ : 0 < μ), Y μ = X ⟨μ, hμ⟩ := ⟨fun μ => if h : 0 < μ then X ⟨μ, h⟩ else 0, fun hμ => dif_pos hμ⟩
  refine ⟨Y, fun μ hμ => ?_, fun μ hμ => ?_, fun μ hμ => ?_, fun μ hμ κ x a b c => ?_, fun μ hμ κ a b => ?_, fun μ hμ a t b => ?_⟩
  · rw [e hμ]; exact (h ⟨μ, hμ⟩).1.1
  · rw [e hμ, (h ⟨μ, hμ⟩).1.2.1]; have := (m0_pos hμ u).ne'; field_simp
  · rw [e hμ]; exact (h ⟨μ, hμ⟩).2.2.1
  · rw [e hμ] at b; exact ((h ⟨μ, hμ⟩).2.2.2.2.1 κ x a b c).2
  · rw [e hμ]; exact ((h ⟨μ, hμ⟩).2.2.2.1 κ a b).exists
  · rw [e hμ]
    obtain ⟨T, -, T1, -, T3⟩ := (h ⟨μ, hμ⟩).2.2.2.2.2 a
    rw [(T1 t).mp b]; exact T3

namespace Pk
variable {X : ℝ → ℝ} (P : Pk u X) (hu : 0 < u)
include P hu

theorem hp : ∀ᶠ μ in atTop, m0 μ u * pK (-(-X μ)) = u ^ 2 * lx (u ^ 2) (-(-X μ)) := by
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  rw [neg_neg]; exact P.eq μ hμ

theorem ev : ∀ᶠ μ in atTop, 0 < kmax (locf μ) (pg μ u) u ∧ kmax (locf μ) (pg μ u) u = kx (m0 μ u) (u ^ 2) (X μ) := by
  have a := pk_rel (show 0 < u ^ 2 by positivity) (m0_top u) (P.hp hu)
  filter_upwards [a.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with μ h hμ
  rw [neg_neg] at h
  have : 0 < kx (m0 μ u) (u ^ 2) (X μ) := (div_pos_iff_of_pos_right (m0_pos hμ u)).mp h
  rw [P.km μ hμ, max_eq_right this.le]
  exact ⟨this, rfl⟩

/-- **Errors before the peak.** -/
theorem before (h0 : Tendsto y0 atTop atTop) (hC : ∀ᶠ μ in atTop, m0 μ u * gph (y0 μ) ≤ 1) (h1 : Tendsto (fun μ => y0 μ / m0 μ u) atTop (𝓝 0)) :
    (∀ᶠ μ in atTop, 0 ≤ m0 μ u - y0 μ ∧ m0 μ u - y0 μ < kmax (locf μ) (pg μ u) u) ∧
    Tendsto (fun μ => Real.log (bopt (locf μ) (pg μ u) (u ^ 2) (m0 μ u - y0 μ) / risk (locf μ) √(pg μ u)) / (m0 μ u ^ 2 * (gph (y0 μ) / (u ^ 2 * y0 μ ^ 3)))) atTop (𝓝 1) ∧
    Tendsto (fun μ => (m0 μ u - y0 μ) / kmax (locf μ) (pg μ u) u) atTop (𝓝 1) ∧
    Tendsto (fun μ => bopt (locf μ) (pg μ u) (u ^ 2) (m0 μ u - y0 μ)) atTop (𝓝 0) := by
  have r0 : 0 < u ^ 2 := by positivity
  obtain ⟨z, hz, z0⟩ := bel_ex r0 (m0_top u) (P.hp hu) h0 hC
  have pos : ∀ᶠ μ in atTop, 0 ≤ m0 μ u - y0 μ := by
    filter_upwards [h1.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with μ h hμ
    rw [div_lt_one (m0_pos hμ u)] at h; linarith
  have B : ∀ᶠ μ in atTop, bopt (locf μ) (pg μ u) (u ^ 2) (m0 μ u - y0 μ) = pP (-(μ ^ 2 / m0 μ u * lx (u ^ 2) (-z μ))) := by
    filter_upwards [hz, pos, eventually_gt_atTop 0] with μ a b hμ
    rw [P.opt μ hμ _ (-z μ) b (by simpa using a.2.1) a.2.2.2.1]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hz, pos, P.ev hu] with μ a b c
    refine ⟨b, ?_⟩
    rw [c.2]; simpa using a.2.2.2.2
  · have a := (bel_ratio r0 h0 z0 (A_top u)).mul (A_rat u)
    rw [one_mul] at a
    refine a.congr' ?_
    filter_upwards [B, eventually_gt_atTop 0, h0.eventually_gt_atTop 0] with μ b hμ yp
    rw [b, free_eq hμ]
    have := m0_pos hμ u
    have := gph_pos (y0 μ)
    field_simp
  · have a := (h1.const_sub 1).div (pk_rel r0 (m0_top u) (P.hp hu)) one_ne_zero
    rw [sub_zero, div_one] at a
    refine a.congr' ?_
    filter_upwards [P.ev hu, eventually_gt_atTop 0] with μ c hμ
    have := m0_pos hμ u
    have k := c.1
    rw [c.2] at k
    simp only [Pi.div_apply]
    rw [c.2, neg_neg]; field_simp
  · obtain ⟨zt, -, -⟩ := bel_near h0 z0
    have a := pP_lim.comp ((A_top u).atTop_mul_pos one_pos (lx_lim (u ^ 2) zt))
    exact a.congr' (B.mono fun μ h => h.symm)

/-- **The error of maximum margin.** -/
theorem at_max {T : ℝ → ℝ} (hT : ∀ᶠ μ in atTop, Dk (nuf (locf μ) (pg μ u)) (kmax (locf μ) (pg μ u) u) (T μ) ≤ ENNReal.ofReal (u ^ 2)) :
    Tendsto (fun μ => Real.log (Rtt (locf μ) (pg μ u) (T μ) / risk (locf μ) √(pg μ u)) / (μ / √(2 * Real.log μ))) atTop (𝓝 1) ∧ Tendsto (fun μ => Rtt (locf μ) (pg μ u) (T μ)) atTop (𝓝 0) := by
  have r0 : 0 < u ^ 2 := by positivity
  have hy := pk_top r0 (m0_top u) (P.hp hu)
  have B : ∀ᶠ μ in atTop, Rtt (locf μ) (pg μ u) (T μ) = pP (-(μ ^ 2 / m0 μ u * lx (u ^ 2) (-(-X μ)))) := by
    filter_upwards [hT, P.ev hu, eventually_gt_atTop 0] with μ a b hμ
    rw [P.tst μ hμ b.1 _ a, neg_neg]
    congr 1; ring
  constructor
  · have a := ratio_asy (A_top u) (lx_lim (u ^ 2) hy) (Eventually.of_forall fun μ => lx_lt r0 _)
    have b := ((pk_gap r0 (m0_top u) (P.hp hu)).div_const 2).mul (((m0_rat u).pow 3).mul ((pk_log r0 (m0_top u) (P.hp hu)).mul (log_rat u).sqrt))
    have e := a.mul b
    rw [div_self two_ne_zero, one_pow, Real.sqrt_one, one_mul, one_mul, one_mul, one_mul] at e
    refine e.congr' ?_
    filter_upwards [B, eventually_gt_atTop 1, (m0_top u).eventually_gt_atTop 1, hy.eventually_gt_atTop 0] with μ b hμ m1 yp
    have hμ0 : 0 < μ := by linarith
    have mp := m0_pos hμ0 u
    rw [b, free_eq hμ0]
    have L1 := Real.log_pos hμ
    have L2 := Real.log_pos m1
    have q1 : √(2 * Real.log (m0 μ u)) * √(Real.log μ / Real.log (m0 μ u)) = √(2 * Real.log μ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have q0 : 0 < √(2 * Real.log μ) := Real.sqrt_pos.mpr (by positivity)
    have l1 := lx_lt r0 (-(-X μ))
    have l0 := lx_nn (u ^ 2) (-(-X μ))
    have d : 0 < 1 - lx (u ^ 2) (-(-X μ)) ^ 2 := by nlinarith
    set L := Real.log (pP (-(μ ^ 2 / m0 μ u * lx (u ^ 2) (-(-X μ)))) / pP (-(μ ^ 2 / m0 μ u)))
    rw [show √(2 * Real.log (m0 μ u)) / -X μ * √(Real.log μ / Real.log (m0 μ u)) = √(2 * Real.log μ) / -X μ by rw [← q1]; ring]
    have yn : -X μ ≠ 0 := yp.ne'
    generalize -X μ = y at *
    generalize 1 - lx (u ^ 2) (-y) ^ 2 = D at *
    field_simp
  · have a := pP_lim.comp ((A_top u).atTop_mul_pos one_pos (lx_lim (u ^ 2) hy))
    exact a.congr' (B.mono fun μ h => h.symm)
end Pk
end Full
