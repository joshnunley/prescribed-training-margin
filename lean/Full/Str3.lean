import Full.Str2
/-! **Strong signals**: points of the curve before the peak. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ι : Type} {F : Filter ι} {y y0 z l A m x : ι → ℝ} {r C : ℝ}

/-- The part of `m₀ - κ_x` beyond `-x`. -/
theorem kx_gap (m r z : ℝ) : m - kx m r (-z) - z = m * (1 - lx r (-z)) + pK (-z) := by
  have := pK_sub z
  rw [kx, neg_neg]; linarith

/-- Uniform bound for this part. -/
theorem gap_bd {m r w z c : ℝ} (hr : 0 < r) (hm : 0 < m) (hw : 0 < w) (hz : w ≤ z) (hv : vK (-w) < r) (hc : m * gph w ≤ c) :
    0 < m - kx m r (-z) - z ∧ m - kx m r (-z) - z ≤ gph w / w ^ 2 + c * (2 / w ^ 3 + 3 / w ^ 5) / r := by
  have mz := vK_mono.monotone (neg_le_neg hz)
  have dz := mz.trans_lt hv
  have l1 := lx_lt hr (-z)
  have l0 := lx_nn r (-z)
  rw [kx_gap]
  constructor
  · exact add_pos (mul_pos hm (sub_pos.mpr l1)) (pK_pos _)
  · have a1 : pK (-z) ≤ gph w / w ^ 2 := (pK_mono.monotone (neg_le_neg hz)).trans ((K_tail hw).2.trans (le_of_eq (mul_one_div _ _)))
    have a2 : 1 - lx r (-z) ≤ vK (-z) / r := by
      have := lx_sq hr dz
      have e : vK (-z) / r = 1 - lx r (-z) ^ 2 := by rw [this]; ring
      rw [e]; nlinarith
    have a3 : m * (1 - lx r (-z)) ≤ c * (2 / w ^ 3 + 3 / w ^ 5) / r := by
      calc m * (1 - lx r (-z)) ≤ m * (vK (-z) / r) := mul_le_mul_of_nonneg_left a2 hm.le
        _ ≤ m * (gph w * (2 / w ^ 3 + 3 / w ^ 5) / r) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mz.trans (V_tail hw).2) hr.le) hm.le
        _ = m * gph w * (2 / w ^ 3 + 3 / w ^ 5) / r := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hr.le
    linarith

section
variable (hr : 0 < r) (hm : Tendsto m F atTop) (hp : ∀ᶠ i in F, m i * pK (-y i) = r * lx r (-y i)) (h0 : Tendsto y0 F atTop) (hC : ∀ᶠ i in F, m i * gph (y0 i) ≤ C)
include hr hm hp h0 hC

/-- **The point of the curve with margin `m₀ - y₀`.** It is `x = -z` with `y₀ (y₀ - z) → 0`, on the increasing branch. -/
theorem bel_ex [F.NeBot] : ∃ z : ι → ℝ, (∀ᶠ i in F, 0 < z i ∧ -z i < -y i ∧ vK (-y i) < r ∧ kx (m i) r (-z i) = m i - y0 i ∧ m i - y0 i < kx (m i) r (-y i)) ∧ Tendsto (fun i => y0 i * (y0 i - z i)) F (𝓝 0) := by
  have hy := pk_top hr hm hp
  set c := C * Real.exp 1 with hc
  set w : ι → ℝ := fun i => y0 i - 1 / y0 i with hw
  have i1 : Tendsto (fun i => 1 / y0 i) F (𝓝 0) := by simpa using inv_lim h0 1 one_ne_zero 1
  have wt : Tendsto w F atTop := by
    have := h0.atTop_add (i1.neg)
    exact this.congr fun i => by rw [hw]; ring
  have w2 : ∀ᶠ i in F, y0 i ≤ 2 * w i := by
    filter_upwards [h0.eventually_ge_atTop 2] with i a
    have : 1 / y0 i ≤ y0 i / 2 := by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
    simp only [hw]; linarith
  have wC : ∀ᶠ i in F, m i * gph (w i) ≤ c := by
    filter_upwards [hC, h0.eventually_ge_atTop 1, hm.eventually_gt_atTop 0] with i a b m0
    have g := gph_pos (y0 i)
    have e : gph (w i) = gph (y0 i) * Real.exp ((y0 i ^ 2 - w i ^ 2) / 2) := by rw [← gph_quot]; field_simp
    have e2 : (y0 i ^ 2 - w i ^ 2) / 2 ≤ 1 := by
      have : y0 i ≠ 0 := by linarith
      have e3 : (y0 i ^ 2 - w i ^ 2) / 2 = 1 - (1 / y0 i) ^ 2 / 2 := by simp only [hw]; field_simp; ring
      rw [e3]; linarith [sq_nonneg (1 / y0 i)]
    rw [e, ← mul_assoc]
    exact mul_le_mul a (Real.exp_le_exp.mpr e2) (Real.exp_pos _).le ((mul_pos m0 g).le.trans a)
  have wy : ∀ᶠ i in F, y i < w i := by
    have t : Tendsto (fun i => m i * (gph (y i) / y i ^ 2) * y i ^ 2) F atTop := (pk_phi hr hm hp).pos_mul_atTop hr ((tendsto_pow_atTop two_ne_zero).comp hy)
    filter_upwards [t.eventually_gt_atTop c, wC, wt.eventually_ge_atTop 0, hy.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with i a b w0 yp m0
    by_contra h
    have := mul_le_mul_of_nonneg_left (gph_anti w0 (not_lt.mp h)) m0.le
    have e : m i * (gph (y i) / y i ^ 2) * y i ^ 2 = m i * gph (y i) := by field_simp
    linarith
  set S : ι → ℝ := fun i => gph (w i) / w i ^ 2 + c * (2 / w i ^ 3 + 3 / w i ^ 5) / r with hS
  have S0 : Tendsto (fun i => 2 * w i * S i) F (𝓝 0) := by
    have a := ((gph_lim.comp wt).mul (inv_lim wt 1 one_ne_zero 2)).add (((inv_lim wt 2 two_ne_zero 4).add (inv_lim wt 4 (by norm_num) 6)).const_mul (c / r))
    simp only [mul_zero, add_zero] at a
    refine a.congr' ?_
    filter_upwards [wt.eventually_gt_atTop 0] with i w0
    simp only [Function.comp, hS]; field_simp; ring
  have S1 := S0.eventually (gt_mem_nhds one_pos)
  have dy : ∀ᶠ i in F, vK (-y i) < r := (vK_lim.comp hy).eventually (gt_mem_nhds hr)
  have ex : ∀ᶠ i in F, ∃ z, w i < z ∧ -z < -y i ∧ kx (m i) r (-z) = m i - y0 i ∧ m i - y0 i < kx (m i) r (-y i) := by
    filter_upwards [wC, wy, S1, dy, wt.eventually_gt_atTop 0, w2, h0.eventually_gt_atTop 0, hm.eventually_gt_atTop 0, hp] with i a b s v w0 ww y0p m0 pp
    have vw := (vK_mono (neg_lt_neg b)).trans v
    obtain ⟨g1', g2⟩ := gap_bd hr m0 w0 le_rfl vw a
    have g2 : m i - kx (m i) r (-w i) - w i ≤ S i := g2
    have s1 : S i < 1 / y0 i := by
      rw [lt_div_iff₀ y0p]
      have : 0 ≤ S i := g1'.le.trans g2
      nlinarith
    have k1 : m i - y0 i < kx (m i) r (-w i) := by
      have : w i = y0 i - 1 / y0 i := rfl
      linarith
    have k2 := kx_max m0 hr v pp vw (neg_lt_neg b).ne
    obtain ⟨x, ⟨x1, x2⟩, -⟩ := kx_inv m0 hr v pp (k1.trans k2)
    refine ⟨-x, ?_, by rwa [neg_neg], by rwa [neg_neg], k1.trans k2⟩
    by_contra h
    have := (kx_mono m0 hr v pp).1.monotoneOn (mem_Iic.mpr (neg_lt_neg b).le) (mem_Iic.mpr x1.le) (by linarith)
    linarith
  obtain ⟨z, hz⟩ := ex.choice
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [hz, wt.eventually_gt_atTop 0, dy] with i a w0 v using ⟨w0.trans a.1, a.2.1, v, a.2.2⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S0 ?_ ?_
    all_goals
      filter_upwards [hz, wC, wy, dy, wt.eventually_gt_atTop 0, w2, h0.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with i a b c' v w0 ww y0p m0
      obtain ⟨g1', g2⟩ := gap_bd hr m0 w0 a.1.le ((vK_mono (neg_lt_neg c')).trans v) b
      have g2 : m i - kx (m i) r (-z i) - z i ≤ S i := g2
      rw [a.2.2.1] at g1' g2
      have e : m i - (m i - y0 i) - z i = y0 i - z i := by ring
      rw [e] at g1' g2
    · positivity
    · exact mul_le_mul ww g2 g1'.le (by positivity)
end

/-- Consequences of `y₀ (y₀ - z) → 0`. -/
theorem bel_near (h0 : Tendsto y0 F atTop) (hz : Tendsto (fun i => y0 i * (y0 i - z i)) F (𝓝 0)) :
    Tendsto z F atTop ∧ Tendsto (fun i => z i / y0 i) F (𝓝 1) ∧ Tendsto (fun i => gph (z i) / gph (y0 i)) F (𝓝 1) := by
  have a : Tendsto (fun i => z i / y0 i) F (𝓝 1) := by
    have := (hz.mul (inv_lim h0 2 two_ne_zero 1)).const_sub 1
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [h0.eventually_gt_atTop 0] with i y0p
    field_simp; ring
  refine ⟨?_, a, ?_⟩
  · refine (a.pos_mul_atTop one_pos h0).congr' ?_
    filter_upwards [h0.eventually_gt_atTop 0] with i y0p
    field_simp
  · have := (hz.mul (a.const_add 1)).div_const 2
    rw [zero_mul, zero_div] at this
    have e := (Real.continuous_exp.tendsto 0).comp this
    rw [Real.exp_zero] at e
    refine e.congr' ?_
    filter_upwards [h0.eventually_gt_atTop 0] with i y0p
    simp only [Function.comp]
    rw [gph_quot]; congr 1; field_simp; ring

/-- **The ratio of errors before the peak**: `log (Φ(-A l)/Φ(-A)) ~ A² φ(y₀)/(u² y₀³)`. -/
theorem bel_ratio (hr : 0 < r) (h0 : Tendsto y0 F atTop) (hz : Tendsto (fun i => y0 i * (y0 i - z i)) F (𝓝 0)) (hA : Tendsto A F atTop) :
    Tendsto (fun i => Real.log (pP (-(A i * lx r (-z i))) / pP (-A i)) / (A i ^ 2 * (gph (y0 i) / (r * y0 i ^ 3)))) F (𝓝 1) := by
  obtain ⟨zt, a, b⟩ := bel_near h0 hz
  have c := ratio_asy hA (lx_lim r zt) (Eventually.of_forall fun i => lx_lt hr _)
  have d := ((V_asy zt).mul b).mul ((a.inv₀ one_ne_zero).pow 3) |>.div_const 2
  have e := c.mul d
  simp only [mul_one, inv_one, one_pow] at e
  rw [div_self two_ne_zero, mul_one] at e
  refine e.congr' ?_
  have dz : ∀ᶠ i in F, vK (-z i) < r := (vK_lim.comp zt).eventually (gt_mem_nhds hr)
  filter_upwards [h0.eventually_gt_atTop 0, zt.eventually_gt_atTop 0, hA.eventually_gt_atTop 0, dz] with i y0p zp Ap v
  have g := gph_pos (y0 i)
  have g' := gph_pos (z i)
  have vp := vK_pos (-z i)
  rw [lx_sq hr v, show 1 - (1 - vK (-z i) / r) = vK (-z i) / r by ring]
  field_simp
end Full
