import Full.Nm1
/-! **The normal integral parametrization**: the curve `(l_x, κ_x)`. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {x y m r κ : ℝ}

/-- `l_x = √(1 - V(x)/u²)`, where `r = u²`. -/
def lx (r x : ℝ) : ℝ := √(1 - vK x / r)
/-- `κ_x = m₀ l_x - K(-x)`. -/
def kx (m r x : ℝ) : ℝ := m * lx r x - pK (-x)

theorem lx_cont (r : ℝ) : Continuous (lx r) := by unfold lx; have := vK_cont; fun_prop
theorem kx_cont (m r : ℝ) : Continuous (kx m r) := by unfold kx; have := lx_cont r; have := pK_cont; fun_prop
theorem lx_nn (r x : ℝ) : 0 ≤ lx r x := Real.sqrt_nonneg _
theorem lx_pos (hr : 0 < r) (hx : vK x < r) : 0 < lx r x := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hr).mpr hx))
theorem lx_dom (hr : 0 < r) (hx : 0 < lx r x) : vK x < r := (div_lt_one hr).mp (sub_pos.mp (Real.sqrt_pos.mp hx))
theorem lx_sq (hr : 0 < r) (hx : vK x < r) : lx r x ^ 2 = 1 - vK x / r := Real.sq_sqrt (sub_nonneg.mpr ((div_lt_one hr).mpr hx).le)

theorem K_lim : Tendsto (fun y => pK (-y)) atTop (𝓝 0) := by
  have : Tendsto (fun y => gph y * (1 / y ^ 2)) atTop (𝓝 0) := by simpa using gph_lim.mul (ipw_lim 2 two_ne_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds this (Eventually.of_forall fun _ => pK_nn _) ?_
  filter_upwards [eventually_gt_atTop 0] with y hy using (K_tail hy).2

theorem vK_lim : Tendsto (fun y => vK (-y)) atTop (𝓝 0) := by
  have a : Tendsto (fun y => gph y * (2 / y ^ 3 + 3 / y ^ 5)) atTop (𝓝 0) := by
    have p (k : ℕ) (hk : k ≠ 0) (c : ℝ) : Tendsto (fun y : ℝ => c / y ^ k) atTop (𝓝 0) := by
      have := (ipw_lim k hk).const_mul c
      rw [mul_zero] at this; exact this.congr fun y => by ring
    simpa using gph_lim.mul ((p 3 (by norm_num) 2).add (p 5 (by norm_num) 3))
  have b : Tendsto (fun y => -(pK (-y)) ^ 2) atTop (𝓝 0) := by simpa using (K_lim.pow 2).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b a (Eventually.of_forall fun y => ?_) ?_
  · have : 0 ≤ pV (-y) := integral_nonneg fun _ => sq_nonneg _
    unfold vK; linarith
  · filter_upwards [eventually_gt_atTop 0] with y hy using (V_tail hy).2

theorem vK_pos (x : ℝ) : 0 < vK x := by
  have : ∀ y, y < x → 0 ≤ vK y := fun y _ => by
    refine le_of_tendsto (vK_lim) ?_
    filter_upwards [eventually_ge_atTop (-y)] with z hz using vK_mono.monotone (by linarith)
  exact (this (x - 1) (by linarith)).trans_lt (vK_mono (by linarith))

theorem lx_lt (hr : 0 < r) (x : ℝ) : lx r x < 1 := by
  rw [lx, Real.sqrt_lt' one_pos]
  have := div_pos (vK_pos x) hr
  linarith

theorem lx_anti (hr : 0 < r) (h : x < y) (hy : vK y < r) : lx r y < lx r x := by
  refine Real.sqrt_lt_sqrt (sub_nonneg.mpr ((div_lt_one hr).mpr hy).le) ?_
  have := (div_lt_div_iff_of_pos_right hr).mpr (vK_mono h)
  linarith

theorem lx_der (hr : 0 < r) (hx : vK x < r) : HasDerivAt (lx r) (-(pK x * pP (-x) / (r * lx r x))) x := by
  have l0 := lx_pos hr hx
  have := (((vK_der x).div_const r).const_sub 1).sqrt (sub_pos.mpr ((div_lt_one hr).mpr hx)).ne'
  convert! this using 1
  rw [show √(1 - vK x / r) = lx r x from rfl]
  field_simp

/-- `κ_x' = Φ(-x) (1 - m₀ K(x)/(u² l_x))`. -/
theorem kx_der (hr : 0 < r) (hx : vK x < r) : HasDerivAt (kx m r) (pP (-x) * (1 - m * pK x / (r * lx r x))) x := by
  have l0 := lx_pos hr hx
  have a := (pK_der (-x)).comp x (hasDerivAt_neg x)
  have := ((lx_der hr hx).const_mul m).sub a
  convert! this using 1
  field_simp; ring

/-- **The peak**: the equation `K(x) = u² l_x / m₀` has a unique solution. -/
theorem peak (hm : 0 < m) (hr : 0 < r) : ∃ x, vK x < r ∧ m * pK x = r * lx r x := by
  have c : Continuous fun x => r * lx r x - m * pK x := by have := lx_cont r; have := pK_cont; fun_prop
  obtain ⟨a, ha⟩ : ∃ a, 0 < r * lx r a - m * pK a := by
    have t : Tendsto (fun y => r * lx r (-y) - m * pK (-y)) atTop (𝓝 (r * √(1 - 0 / r) - m * 0)) := ((((vK_lim.div_const r).const_sub 1).sqrt).const_mul r).sub (K_lim.const_mul m)
    rw [zero_div, sub_zero, Real.sqrt_one, mul_one, mul_zero, sub_zero] at t
    obtain ⟨y, hy⟩ := (t.eventually (lt_mem_nhds hr)).exists
    exact ⟨-y, hy⟩
  obtain ⟨b, hb⟩ : ∃ b, r * lx r b - m * pK b < 0 := by
    refine ⟨(r + 1) / m, ?_⟩
    have a1 := (lx_lt hr ((r + 1) / m)).le
    have a2 := pK_sub ((r + 1) / m)
    have a3 := pK_nn (-((r + 1) / m))
    have a4 := mul_le_mul_of_nonneg_left (show (r + 1) / m ≤ pK ((r + 1) / m) by linarith) hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at a4
    nlinarith
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge c ⟨b, hb.le⟩ ⟨a, ha.le⟩
  have hx : m * pK x = r * lx r x := by linarith [show r * lx r x - m * pK x = 0 from hx]
  refine ⟨x, lx_dom hr ?_, hx⟩
  have := mul_pos hm (pK_pos x)
  rw [hx] at this
  exact pos_of_mul_pos_right this hr.le

/-- The two factors of the derivative. -/
theorem peak_sign (hm : 0 < m) (hr : 0 < r) (hx : vK x < r) (hp : m * pK x = r * lx r x) :
    (∀ y < x, m * pK y < r * lx r y) ∧ ∀ y > x, vK y < r → r * lx r y < m * pK y := by
  constructor
  · intro y hy
    have := mul_lt_mul_of_pos_left (pK_mono hy) hm
    have := mul_lt_mul_of_pos_left (lx_anti hr hy hx) hr
    linarith
  · intro y hy h
    have := mul_lt_mul_of_pos_left (pK_mono hy) hm
    have := mul_lt_mul_of_pos_left (lx_anti hr hy h) hr
    linarith

/-- `κ_x` increases strictly up to the peak and decreases strictly after it. -/
theorem kx_mono (hm : 0 < m) (hr : 0 < r) (hx : vK x < r) (hp : m * pK x = r * lx r x) : StrictMonoOn (kx m r) (Iic x) ∧ StrictAntiOn (kx m r) {y | x ≤ y ∧ vK y < r} := by
  obtain ⟨s1, s2⟩ := peak_sign hm hr hx hp
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic x) (kx_cont m r).continuousOn fun y hy => ?_
    rw [interior_Iic] at hy
    have d : vK y < r := (vK_mono hy).trans hx
    rw [(kx_der hr d).deriv]
    refine mul_pos (pP_pos _) (sub_pos.mpr ((div_lt_one (mul_pos hr (lx_pos hr d))).mpr (s1 y hy)))
  · have cv : Convex ℝ {y | x ≤ y ∧ vK y < r} := by
      refine OrdConnected.convex ⟨fun a ha b hb c hc => ⟨ha.1.trans hc.1, (vK_mono.monotone hc.2).trans_lt hb.2⟩⟩
    refine strictAntiOn_of_deriv_neg cv (kx_cont m r).continuousOn fun y hy => ?_
    have hy1 : y ∈ {y | x ≤ y ∧ vK y < r} := interior_subset hy
    have hy2 : x < y := by
      have := interior_mono (show {y | x ≤ y ∧ vK y < r} ⊆ Ici x from fun y h => h.1) hy
      rwa [interior_Ici] at this
    rw [(kx_der hr hy1.2).deriv]
    exact mul_neg_of_pos_of_neg (pP_pos _) (sub_neg.mpr ((one_lt_div (mul_pos hr (lx_pos hr hy1.2))).mpr (s2 y hy2 hy1.2)))

theorem kx_max (hm : 0 < m) (hr : 0 < r) (hx : vK x < r) (hp : m * pK x = r * lx r x) (hy : vK y < r) (hne : y ≠ x) : kx m r y < kx m r x := by
  obtain ⟨a, b⟩ := kx_mono hm hr hx hp
  rcases lt_or_gt_of_ne hne with h | h
  · exact a h.le (mem_Iic.mpr le_rfl) h
  · exact b ⟨le_rfl, hx⟩ ⟨h.le, hy⟩ h

/-- Every value below the peak is attained exactly once on the increasing branch. -/
theorem kx_inv (hm : 0 < m) (hr : 0 < r) (hx : vK x < r) (hp : m * pK x = r * lx r x) (hκ : κ < kx m r x) : ∃! y, y < x ∧ kx m r y = κ := by
  obtain ⟨a, -⟩ := kx_mono hm hr hx hp
  have low : kx m r (min x (κ - m)) ≤ κ := by
    set z := min x (κ - m)
    have z1 : z ≤ κ - m := min_le_right _ _
    have := pK_sub z
    have := pK_nn z
    have := mul_le_of_le_one_right hm.le (lx_lt hr z).le
    unfold kx; linarith
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := intermediate_value_Icc (min_le_left x (κ - m)) (kx_cont m r).continuousOn ⟨low, hκ.le⟩
  have ne : y ≠ x := fun e => by rw [e] at y3; linarith
  refine ⟨y, ⟨lt_of_le_of_ne y2 ne, y3⟩, fun z hz => ?_⟩
  exact a.injOn (mem_Iic.mpr hz.1.le) (mem_Iic.mpr y2) (hz.2.trans y3.symm)
end Full
