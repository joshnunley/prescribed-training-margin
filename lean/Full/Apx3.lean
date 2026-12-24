import Full.Apx2
/-! Approximation of a channel by bounded densities, in a weighted mean distance. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {ε : ℝ}

theorem lg_two {x : ℝ} (hx : 0 ≤ x) : lg (2 * x + 2) ≤ lg 4 + lg x := by
  rcases le_total 1 x with h1 | h1
  · have h2 : Real.log (2 * x + 2) ≤ Real.log 4 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (by linarith)]; exact Real.log_le_log (by linarith) (by linarith)
    exact max_le (h2.trans (add_le_add (le_max_left _ _) (le_max_left _ _))) (add_nonneg (lg_nn _) (lg_nn _))
  · exact (lg_mono (by linarith) (by linarith : 2 * x + 2 ≤ 4)).trans (le_add_of_nonneg_right (lg_nn _))

theorem wg_nn (h : S → ℝ → ℝ) (p : S × ℝ) : 1 ≤ wg h p := by unfold wg; nlinarith [sq_nonneg p.2, lg_nn (h p.1 p.2)]

theorem Chan.wg_meas (ch : Chan π h) : Measurable (wg h) := by
  have ml : Measurable fun p : S × ℝ => lg (h p.1 p.2) := lg_meas.comp ch.meas
  exact (measurable_const.add (by fun_prop)).add ml

theorem Chan.hwg_int (ch : Chan π h) : Integrable (fun p : S × ℝ => h p.1 p.2 * wg h p) (π.prod g1) := by
  refine ((ch.int.add ch.sq_int).add ch.lg_int).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, wg]; ring

theorem Chan.wg_mb (ch : Chan π h) : Mb (π.prod g1) (wg h) 3 := by
  have := ch.prob
  have i2 : Integrable (fun p : S × ℝ => p.2 ^ 2) (π.prod g1) := g1_sq_int.comp_snd π
  have il : Mb (π.prod g1) (fun p : S × ℝ => lg (h p.1 p.2)) 1 := by
    refine Mb.mono ⟨ch.int, ch.one.le⟩ (lg_meas.comp ch.meas).aestronglyMeasurable (Eventually.of_forall fun _ => lg_nn _) (Eventually.of_forall fun p => lg_le (ch.nn _ _))
  have e2 : ∫ p : S × ℝ, p.2 ^ 2 ∂(π.prod g1) = 1 := by
    have := integral_fun_snd (μ := π) (ν := g1) (fun x : ℝ => x ^ 2)
    rw [this, g1_sq]; simp
  have := ((Mb.const (μ := π.prod g1) 1).add ⟨i2, e2.le⟩).add il
  exact this.le (by norm_num)

/-- Loss by truncation. -/
theorem trunc_lim (ch : Chan π h) : Tendsto (fun k : ℕ => ∫ p : S × ℝ, (h p.1 p.2 - min (h p.1 p.2) k) * (wg h p + lg (2 * k + 2)) ∂(π.prod g1)) atTop (𝓝 0) := by
  have mh : Measurable fun p : S × ℝ => h p.1 p.2 := ch.meas
  have b : Integrable (fun p : S × ℝ => h p.1 p.2 * wg h p + (h p.1 p.2 * lg 4 + h p.1 p.2 * lg (h p.1 p.2))) (π.prod g1) := ch.hwg_int.add ((ch.int.mul_const _).add ch.lg_int)
  have w0 (p) : 0 ≤ wg h p := zero_le_one.trans (wg_nn h p)
  have key : Tendsto (fun k : ℕ => ∫ p : S × ℝ, (h p.1 p.2 - min (h p.1 p.2) k) * (wg h p + lg (2 * k + 2)) ∂(π.prod g1)) atTop (𝓝 (∫ _p : S × ℝ, (0:ℝ) ∂(π.prod g1))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun k => ((mh.sub (mh.min measurable_const)).mul (ch.wg_meas.add measurable_const)).aestronglyMeasurable) b (fun k => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · have h0 := ch.nn p.1 p.2
      have n0 : 0 ≤ h p.1 p.2 - min (h p.1 p.2) k := sub_nonneg.mpr (min_le_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg n0 (add_nonneg (w0 p) (lg_nn _)))]
      rcases le_total (h p.1 p.2) k with h1 | h1
      · rw [min_eq_left h1, sub_self, zero_mul]
        exact add_nonneg (mul_nonneg h0 (w0 p)) (add_nonneg (mul_nonneg h0 (lg_nn _)) (mul_nonneg h0 (lg_nn _)))
      · have n1 : h p.1 p.2 - min (h p.1 p.2) k ≤ h p.1 p.2 := sub_le_self _ (le_min h0 k.cast_nonneg)
        have h2 : lg (2 * k + 2) ≤ lg 4 + lg (h p.1 p.2) := (lg_two k.cast_nonneg).trans (add_le_add le_rfl (lg_mono k.cast_nonneg h1))
        calc _ ≤ h p.1 p.2 * (wg h p + (lg 4 + lg (h p.1 p.2))) := mul_le_mul n1 (by linarith) (add_nonneg (w0 p) (lg_nn _)) h0
          _ = _ := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈h p.1 p.2⌉₊] with k hk
      have : h p.1 p.2 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      rw [min_eq_left this, sub_self, zero_mul]
  rwa [integral_zero] at key

/-- **Approximation by bounded densities.** -/
theorem trunc (ch : Chan π h) (hε : 0 < ε) : ∃ g c C, 0 < c ∧ 1 ≤ C ∧ (∀ m x, c ≤ g m x) ∧ (∀ m x, g m x ≤ C) ∧ Chan π g ∧
    Mb (π.prod g1) (fun p => |h p.1 p.2 - g p.1 p.2| * wg h p) ε ∧ lg (2 * C) * ∫ p : S × ℝ, |h p.1 p.2 - g p.1 p.2| ∂(π.prod g1) ≤ ε := by
  have := ch.prob
  have mh : Measurable fun p : S × ℝ => h p.1 p.2 := ch.meas
  have one : ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 := ch.one
  have w0 (p) : 0 ≤ wg h p := zero_le_one.trans (wg_nn h p)
  set ε1 := min (ε / 8) (1 / 2) with hε1
  have e0 : 0 < ε1 := by positivity
  have e1 : ε1 ≤ ε / 8 := min_le_left _ _
  have e2 : ε1 ≤ 1 / 2 := min_le_right _ _
  obtain ⟨k, hk⟩ := ((trunc_lim ch).eventually (eventually_lt_nhds e0)).exists
  have l0 := lg_nn (2 * (k:ℝ) + 2)
  set L := lg (2 * (k:ℝ) + 2) with hL
  set u : S × ℝ → ℝ := fun p => h p.1 p.2 - min (h p.1 p.2) k with hu
  have mu : Measurable u := mh.sub (mh.min measurable_const)
  have u0 (p) : 0 ≤ u p := sub_nonneg.mpr (min_le_left _ _)
  have u1 (p) : u p ≤ h p.1 p.2 := sub_le_self _ (le_min (ch.nn _ _) k.cast_nonneg)
  have iu : Integrable u (π.prod g1) := Integrable.mono' ch.int mu.aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (u0 p)]; exact u1 p)
  have iw : Integrable (fun p => u p * wg h p) (π.prod g1) := Integrable.mono' ch.hwg_int (mu.mul ch.wg_meas).aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (mul_nonneg (u0 p) (w0 p))]; exact mul_le_mul_of_nonneg_right (u1 p) (w0 p))
  have s : ∫ p, u p * (wg h p + L) ∂(π.prod g1) = ∫ p, u p * wg h p ∂(π.prod g1) + (∫ p, u p ∂(π.prod g1)) * L := by
    simp_rw [mul_add]; rw [integral_add iw (iu.mul_const L), integral_mul_const]
  have hk' : ∫ p, u p * (wg h p + L) ∂(π.prod g1) < ε1 := hk
  rw [s] at hk'
  have U0 : 0 ≤ ∫ p, u p ∂(π.prod g1) := integral_nonneg u0
  have U1 : ∫ p, u p ∂(π.prod g1) ≤ ∫ p, u p * wg h p ∂(π.prod g1) := integral_mono iu iw fun p => le_mul_of_one_le_right (u0 p) (wg_nn h p)
  have U2 : 0 ≤ (∫ p, u p ∂(π.prod g1)) * L := mul_nonneg U0 l0
  set U := ∫ p, u p ∂(π.prod g1) with hU
  set H := ∫ p : S × ℝ, h p.1 p.2 * wg h p ∂(π.prod g1) with hH
  have H0 : 0 ≤ H := integral_nonneg fun p => mul_nonneg (ch.nn _ _) (w0 p)
  set δ := min (1 / 2) (min (ε / (2 * (H + 3))) (ε / (4 * (L + 1)))) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1 / 2 := min_le_left _ _
  have d2 : δ * (H + 3) ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ ε / (2 * (H + 3))) (by positivity : 0 ≤ H + 3)
    refine this.trans (le_of_eq ?_); field_simp
  have d3 : δ * (L + 1) ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ ε / (4 * (L + 1))) (by positivity : 0 ≤ L + 1)
    refine this.trans (le_of_eq ?_); field_simp
  set r := δ + (1 - δ) * U with hr
  have r0 : δ ≤ r := by have := mul_nonneg (by linarith : 0 ≤ 1 - δ) U0; linarith
  have r1 : r ≤ δ + U := by nlinarith
  have r2 : r ≤ 1 := by linarith
  set g : S → ℝ → ℝ := fun m x => (1 - δ) * min (h m x) k + r with hg
  have n0 (m x) : 0 ≤ min (h m x) (k:ℝ) := le_min (ch.nn _ _) k.cast_nonneg
  have lo (m x) : δ ≤ g m x := r0.trans (le_add_of_nonneg_left (mul_nonneg (by linarith) (n0 m x)))
  have hi (m x) : g m x ≤ k + 1 := by
    have : (1 - δ) * min (h m x) k ≤ k := (mul_le_of_le_one_left (n0 m x) (by linarith)).trans (min_le_right _ _)
    simp only [hg]; linarith
  have mg : Measurable (Function.uncurry g) := ((mh.min measurable_const).const_mul _).add_const _
  have eg (p : S × ℝ) : h p.1 p.2 - g p.1 p.2 = (1 - δ) * u p + δ * h p.1 p.2 - r := by simp only [hg, hu]; ring
  have ig : Integrable (fun p : S × ℝ => (1 - δ) * u p + δ * h p.1 p.2 - r) (π.prod g1) := ((iu.const_mul _).add (ch.int.const_mul _)).sub (integrable_const r)
  have G1 : ∫ p : S × ℝ, g p.1 p.2 ∂(π.prod g1) = 1 := by
    have e (p : S × ℝ) : g p.1 p.2 = h p.1 p.2 - ((1 - δ) * u p + δ * h p.1 p.2 - r) := by rw [← eg]; ring
    simp_rw [e]
    have a1 := integral_sub ch.int ig
    have a2 := integral_sub ((iu.const_mul (1 - δ)).add (ch.int.const_mul δ)) (integrable_const (μ := π.prod g1) r)
    have a3 := integral_add (iu.const_mul (1 - δ)) (ch.int.const_mul δ)
    simp only [Pi.add_apply] at a2
    rw [a1, a2, a3, integral_const_mul, integral_const_mul, one, ← hU]; simp only [integral_const, probReal_univ, one_smul]; rw [hr]; ring
  have b (p : S × ℝ) : |h p.1 p.2 - g p.1 p.2| ≤ u p + δ * h p.1 p.2 + r := by
    rw [eg, abs_le]
    have := mul_nonneg d0.le (u0 p)
    have := mul_nonneg d0.le (ch.nn p.1 p.2)
    have := u0 p
    constructor <;> nlinarith
  have ma : Measurable fun p : S × ℝ => |h p.1 p.2 - g p.1 p.2| := (mh.sub mg).abs
  have r0' : 0 ≤ r := d0.le.trans r0
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  refine ⟨g, δ, k + 1, d0, by linarith, lo, hi, chan_bd ch.prob mg (fun m x => d0.le.trans (lo m x)) hi G1, ?_, ?_⟩
  · have w3 := ch.wg_mb
    have a1 : Mb (π.prod g1) (fun p => u p * wg h p) ε1 := ⟨iw, by linarith⟩
    have a2 : Mb (π.prod g1) (fun p : S × ℝ => h p.1 p.2 * wg h p) H := ⟨ch.hwg_int, le_rfl⟩
    have a : Mb (π.prod g1) (fun p => u p * wg h p + δ * (h p.1 p.2 * wg h p) + r * wg h p) (ε1 + δ * H + r * 3) := (a1.add (a2.cmul d0.le)).add (w3.cmul r0')
    refine (Mb.mono a (ma.mul ch.wg_meas).aestronglyMeasurable (Eventually.of_forall fun p => mul_nonneg (abs_nonneg _) (w0 p)) (Eventually.of_forall fun p => ?_)).le ?_
    · exact (mul_le_mul_of_nonneg_right (b p) (w0 p)).trans (le_of_eq (by ring))
    · linarith
  · have a1 : Mb (π.prod g1) u U := ⟨iu, le_rfl⟩
    have a2 : Mb (π.prod g1) (fun p : S × ℝ => h p.1 p.2) 1 := ⟨ch.int, one.le⟩
    have a : Mb (π.prod g1) (fun p => u p + δ * h p.1 p.2 + r) (U + δ * 1 + r) := (a1.add (a2.cmul d0.le)).add (Mb.const r)
    have a' := (Mb.mono a ma.aestronglyMeasurable (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall b)).2
    rw [show 2 * ((k:ℝ) + 1) = 2 * k + 2 by ring, ← hL]
    have := mul_le_mul_of_nonneg_left a' l0
    nlinarith
end Full
