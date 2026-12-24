import Full.Fi3
/-! **The scalar iteration can stall (Section 6.5).** For `h(g) = 1 + δ (Φ(g - b) + Φ(g + b) - 1)` with `b` large, `h / 2` is a strictly increasing link, but at some noise levels
`T(1/4) < 1/4 < p`: condition (24) fails, and the iteration `x ↦ T(x)` started at zero never reaches `1/4`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {δ b u p : ℝ}

theorem Isd_nn (C : Cls (stl δ b)) {s : ℝ} (s0 : 0 ≤ s) : 0 ≤ Isd (stl δ b) s := by
  have := C.mlw_prob
  unfold Isd
  split_ifs
  · exact sq_nonneg _
  · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) s0

/-- `T` is nondecreasing. -/
theorem Tsd_mono (C : Cls (stl δ b)) (hu : 0 < u) : MonotoneOn (Tsd (stl δ b) u) (Ico 0 1) := by
  intro x hx y hy hxy
  have m := Isd_mono C hx hy hxy
  have a := Isd_nn C hx.1
  have c := Isd_nn C hy.1
  have u2 : 0 < u ^ 2 := by positivity
  unfold Tsd
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The objective at `3/4` exceeds all its values on `[0, 1/4]`**. -/
theorem stl_obj (h0 : 0 < δ) (h1 : δ < 1) (gap : 54 * (1 + δ) / (1 - δ) * Jst δ b (1 / 4) ≤ Jst δ b (1 / 2)) (hi : u ^ 2 < 9 * Isd (stl δ b) (1 / 4)) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1 / 4) :
    Psi dU (U1 (stl δ b)) q + u ^ 2 / 2 * (q + Real.log (1 - q)) < Psi dU (U1 (stl δ b)) (3 / 4) + u ^ 2 / 2 * (3 / 4 + Real.log (1 - 3 / 4)) := by
  have C := stl_cls (b := b) h0 h1
  have ch := C.marg.chan
  have d1 : 0 < 1 - δ := by linarith
  have a1 := ch.psi_mono (show q ∈ Icc (0:ℝ) 1 from ⟨q0, by linarith⟩) (show (1 / 4 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num) q1
  have a2 := ch.psi_convex.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (show (3 / 4 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (show (0:ℝ) ≤ 2 / 3 by norm_num) (show (0:ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at a2
  rw [C.psi_zero, show (1:ℝ) / 3 * (3 / 4) = 1 / 4 by norm_num] at a2
  have a3 := stl_psi (b := b) h0 h1
  have a4 := (Isd_stl (b := b) h0 h1 (s := 1 / 4) (by norm_num) (by norm_num)).2
  have l1 : q + Real.log (1 - q) ≤ 0 := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - q by linarith)]
  have l2 : -1 ≤ 3 / 4 + Real.log (1 - 3 / 4) := by
    rw [show (1:ℝ) - 3 / 4 = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have b1 : u ^ 2 / 2 * (q + Real.log (1 - q)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) l1
  have b2 : -(u ^ 2 / 2) ≤ u ^ 2 / 2 * (3 / 4 + Real.log (1 - 3 / 4)) := by nlinarith [sq_nonneg u]
  have g : 9 / 2 * (Jst δ b (1 / 4) / (1 - δ)) ≤ 2 / 3 * (Jst δ b (1 / 2) / (8 * (1 + δ))) := by
    have e : 9 / 2 * (Jst δ b (1 / 4) / (1 - δ)) = 2 / 3 * ((54 * (1 + δ) / (1 - δ) * Jst δ b (1 / 4)) / (8 * (1 + δ))) := by field_simp; ring
    rw [e]
    gcongr
  linarith

/-- **Failure of the scalar iteration** for one `b`. -/
theorem stl_fail (h0 : 0 < δ) (h1 : δ < 1) (gap : 54 * (1 + δ) / (1 - δ) * Jst δ b (1 / 4) ≤ Jst δ b (1 / 2)) (hu : 0 < u) (lo : 6 * Isd (stl δ b) (1 / 4) < u ^ 2)
    (hi : u ^ 2 < 9 * Isd (stl δ b) (1 / 4)) (hp : Pmax (stl δ b) u p) :
    Tsd (stl δ b) u (1 / 4) < 1 / 4 ∧ 1 / 4 < p ∧ ¬ Easy (stl δ b) u p ∧ ∀ n : ℕ, (Tsd (stl δ b) u)^[n] 0 < 1 / 4 := by
  have C := stl_cls (b := b) h0 h1
  have I0 := Isd_nn C (s := 1 / 4) (by norm_num)
  have T : Tsd (stl δ b) u (1 / 4) < 1 / 4 := by
    unfold Tsd; rw [div_lt_iff₀ (by positivity)]; linarith
  have P : 1 / 4 < p := by
    by_contra hc
    have a := stl_obj h0 h1 gap hi hp.1.1 (not_lt.mp hc)
    have := hp.2 (3 / 4) (by norm_num) (by intro h; rw [← h] at hc; norm_num at hc)
    linarith
  refine ⟨T, P, fun h => absurd (h (1 / 4) (by norm_num) P) (not_lt.mpr T.le), fun n => ?_⟩
  suffices H : 0 ≤ (Tsd (stl δ b) u)^[n] 0 ∧ (Tsd (stl δ b) u)^[n] 0 < 1 / 4 from H.2
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have i := Isd_nn C ih.1
    exact ⟨div_nonneg i (by positivity), (Tsd_mono C hu ⟨ih.1, by linarith [ih.2]⟩ (by norm_num) ih.2.le).trans_lt T⟩

/-- `I(1/2) / I(1/4) → ∞` as `b → ∞`. -/
theorem stl_ratio (h0 : 0 < δ) (h1 : δ < 1) : Tendsto (fun b => Isd (stl δ b) (1 / 2) / Isd (stl δ b) (1 / 4)) atTop atTop := by
  have d1 : 0 < 1 - δ := by linarith
  refine tendsto_atTop.mpr fun K => ?_
  filter_upwards [stl_gap h0 (|K| * (1 + δ) / (1 - δ))] with b hb
  have a := Isd_stl (b := b) h0 h1 (s := 1 / 4) (by norm_num) (by norm_num)
  have c := (Isd_stl (b := b) h0 h1 (s := 1 / 2) (by norm_num) (by norm_num)).1
  have J0 : 0 < Jst δ b (1 / 4) := by
    have : 0 < √(4 - (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    unfold Jst; positivity
  have I0 : 0 < Isd (stl δ b) (1 / 4) := lt_of_lt_of_le (by positivity) a.1
  rw [le_div_iff₀ I0]
  calc K * Isd (stl δ b) (1 / 4) ≤ |K| * (Jst δ b (1 / 4) / (1 - δ)) := mul_le_mul (le_abs_self K) a.2 I0.le (abs_nonneg K)
    _ = |K| * (1 + δ) / (1 - δ) * Jst δ b (1 / 4) / (1 + δ) := by field_simp
    _ ≤ Jst δ b (1 / 2) / (1 + δ) := by gcongr
    _ ≤ _ := c

/-- **The example of Section 6.5.** Fix `0 < δ < 1`. For all large `b`: `h / 2` is a link and `h` is strictly increasing; `I` obeys the two explicit bounds;
all but countably many `u` have a unique maximizer; there is such a `u > 0` with `6 I(1/4) < u² < 9 I(1/4)`; and for every such `u`, `T(1/4) < 1/4 < p`, condition (24) fails,
and the iteration of `T` from zero stays below `1/4`. -/
theorem stalling (h0 : 0 < δ) (h1 : δ < 1) : ∀ᶠ b in atTop,
    (Link fun g => stl δ b g / 2) ∧ StrictMono (stl δ b) ∧
    (∀ s ∈ Ioo (0:ℝ) 1, Jst δ b s / (1 + δ) ≤ Isd (stl δ b) s ∧ Isd (stl δ b) s ≤ Jst δ b s / (1 - δ)) ∧
    {u : ℝ | 0 < u ∧ ¬ ∃ p, Pmax (stl δ b) u p}.Countable ∧
    (∃ u > 0, 6 * Isd (stl δ b) (1 / 4) < u ^ 2 ∧ u ^ 2 < 9 * Isd (stl δ b) (1 / 4) ∧ ∃ p, Pmax (stl δ b) u p) ∧
    ∀ u > 0, 6 * Isd (stl δ b) (1 / 4) < u ^ 2 → u ^ 2 < 9 * Isd (stl δ b) (1 / 4) → ∀ p, Pmax (stl δ b) u p →
      Tsd (stl δ b) u (1 / 4) < 1 / 4 ∧ 1 / 4 < p ∧ ¬ Easy (stl δ b) u p ∧ ∀ n : ℕ, (Tsd (stl δ b) u)^[n] 0 < 1 / 4 := by
  filter_upwards [stl_gap h0 (54 * (1 + δ) / (1 - δ))] with b gap
  have C := stl_cls (b := b) h0 h1
  have cnt : {u : ℝ | 0 < u ∧ ¬ ∃ p, Pmax (stl δ b) u p}.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun u : ℝ => u ^ 2) (t := {r : ℝ | 0 < r ∧ ¬ ∃ p, Uni (Psi dU (U1 (stl δ b))) r p}) ?_ ?_ (unique_ratio C.marg.chan)
    · rintro u ⟨u0, hn⟩
      refine ⟨by positivity, fun ⟨p, hp⟩ => hn ⟨p, hp.mem, fun q hq ne => ?_⟩⟩
      have := hp.lt q hq ne; unfold Jp at this; simpa using this
    · rintro x ⟨x0, -⟩ y ⟨y0, -⟩ e
      exact (pow_left_inj₀ x0.le y0.le two_ne_zero).mp e
  have a := Isd_stl (b := b) h0 h1 (s := 1 / 4) (by norm_num) (by norm_num)
  have J0 : 0 < Jst δ b (1 / 4) := by
    have : 0 < √(4 - (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    unfold Jst; positivity
  have I0 : 0 < Isd (stl δ b) (1 / 4) := lt_of_lt_of_le (by positivity) a.1
  refine ⟨stl_link h0 h1, stl_smono h0, fun s hs => Isd_stl h0 h1 hs.1 hs.2, cnt, ?_, fun u hu lo hi p hp => stl_fail h0 h1 gap hu lo hi hp⟩
  have lt : √(6 * Isd (stl δ b) (1 / 4)) < √(9 * Isd (stl δ b) (1 / 4)) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  obtain ⟨u, hn, hu⟩ := (cnt.dense_compl ℝ).exists_between lt
  have u0 : 0 < u := (Real.sqrt_nonneg _).trans_lt hu.1
  refine ⟨u, u0, (Real.sqrt_lt' u0).mp hu.1, (Real.lt_sqrt u0.le).mp hu.2, ?_⟩
  by_contra hc
  exact hn ⟨u0, hc⟩

#print axioms Full.Isd_nn
#print axioms Full.stl_obj
#print axioms Full.stl_ratio
#print axioms Full.stalling
end Full
