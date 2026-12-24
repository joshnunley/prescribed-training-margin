import Full.Apx1
/-! **Two nearby channels have a large common part.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h' f1 f2 f3 : S → ℝ → ℝ} {θ ε : ℝ}

/-- Decomposition of two channels into a common part and small remainders. -/
structure Dc (π : Measure S) (h h' : S → ℝ → ℝ) (θ : ℝ) (f1 f2 f3 : S → ℝ → ℝ) (ε M2 M3 : ℝ) : Prop where
  c1 : Chan π f1
  c2 : Chan π f2
  c3 : Chan π f3
  t0 : 0 < θ
  t1 : θ < 1
  te : θ ≤ ε
  hbe : hb θ ≤ ε
  e2 : h = mx θ f1 f2
  e3 : h' = mx θ f1 f3
  k2 : θ * ∫ p : S × ℝ, klFun (f2 p.1 p.2) ∂(π.prod g1) ≤ ε
  k3 : θ * ∫ p : S × ℝ, klFun (f3 p.1 p.2) ∂(π.prod g1) ≤ ε
  b2 : Mb (markLaw π f2) (fun p => p.2 ^ 2) M2
  b3 : Mb (markLaw π f3) (fun p => p.2 ^ 2) M3
  m2 : 0 ≤ M2
  m3 : 0 ≤ M3
  mb : θ * (2 * M2 + 2 * M3) ≤ ε

/-- Weight for the distance of two channels. -/
def wg (h : S → ℝ → ℝ) (p : S × ℝ) : ℝ := 1 + p.2 ^ 2 + lg (h p.1 p.2)

theorem hb_small (hε : 0 < ε) : ∃ η > 0, ∀ θ, 0 < θ → θ ≤ η → hb θ ≤ ε ∧ -(θ * Real.log θ) ≤ ε := by
  have c1 : Continuous fun θ : ℝ => -(θ * Real.log θ) := Real.continuous_mul_log.neg
  have c2 : Continuous fun θ : ℝ => -((1 - θ) * Real.log (1 - θ)) - θ * Real.log θ := (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg.sub Real.continuous_mul_log
  have a1 := (c1.tendsto 0).eventually (eventually_lt_nhds (show _ < ε by simpa using hε))
  have a2 := (c2.tendsto 0).eventually (eventually_lt_nhds (show _ < ε by simpa using hε))
  obtain ⟨η, h0, h1⟩ := Metric.eventually_nhds_iff.mp (a1.and a2)
  refine ⟨η / 2, by positivity, fun θ t0 t1 => ?_⟩
  have := h1 (y := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos t0]; linarith)
  refine ⟨le_trans (le_of_eq ?_) this.2.le, this.1.le⟩
  unfold hb; ring

theorem dec (ch : Chan π h) (ch' : Chan π h') {C δ κ H : ℝ} (d0 : 0 < δ) (d1 : δ < 1) (hC : ∀ m x, h' m x ≤ C) (k1 : κ < 1) (D : Mb (π.prod g1) (fun p => |h p.1 p.2 - h' p.1 p.2| * wg h p) κ)
    (D' : lg C * ∫ p : S × ℝ, |h p.1 p.2 - h' p.1 p.2| ∂(π.prod g1) ≤ κ) (hH : ∫ p : S × ℝ, h p.1 p.2 * wg h p ∂(π.prod g1) ≤ H) :
    ∃ θ f1 f2 f3 M2 M3, Chan π f1 ∧ Chan π f2 ∧ Chan π f3 ∧ 0 < θ ∧ θ < 1 ∧ θ ≤ δ + κ ∧ h = mx θ f1 f2 ∧ h' = mx θ f1 f3 ∧
      θ * ∫ p : S × ℝ, klFun (f2 p.1 p.2) ∂(π.prod g1) ≤ κ + δ * H - θ * Real.log θ ∧ θ * ∫ p : S × ℝ, klFun (f3 p.1 p.2) ∂(π.prod g1) ≤ κ + δ * lg C - θ * Real.log θ ∧
      Mb (markLaw π f2) (fun p => p.2 ^ 2) M2 ∧ Mb (markLaw π f3) (fun p => p.2 ^ 2) M3 ∧ θ * M2 ≤ κ + δ * H ∧ θ * M3 ≤ κ + δ * (H + κ) := by
  have := ch.prob
  have h0 := ch.nn
  have h0' := ch'.nn
  have i1 := ch.int
  have i2 := ch'.int
  have one : ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 := ch.one
  have mh : Measurable fun p : S × ℝ => h p.1 p.2 := ch.meas
  have mh' : Measurable fun p : S × ℝ => h' p.1 p.2 := ch'.meas
  have ml : Measurable fun p : S × ℝ => lg (h p.1 p.2) := lg_meas.comp mh
  have mg : Measurable fun p : S × ℝ => p.2 ^ 2 := by fun_prop
  -- the difference
  set A : S × ℝ → ℝ := fun p => |h p.1 p.2 - h' p.1 p.2| with hA
  have A0 (p) : 0 ≤ A p := abs_nonneg _
  have iA : Integrable A (π.prod g1) := (i1.sub i2).abs
  have w1 (p : S × ℝ) : 1 ≤ wg h p := by unfold wg; nlinarith [sq_nonneg p.2, lg_nn (h p.1 p.2)]
  have w2 (p : S × ℝ) : p.2 ^ 2 ≤ wg h p := by unfold wg; linarith [lg_nn (h p.1 p.2)]
  have w3 (p : S × ℝ) : lg (h p.1 p.2) ≤ wg h p := by unfold wg; nlinarith [sq_nonneg p.2]
  have B1 : Mb (π.prod g1) A κ := Mb.mono D iA.aestronglyMeasurable (Eventually.of_forall A0) (Eventually.of_forall fun p => le_mul_of_one_le_right (A0 p) (w1 p))
  have B2 : Mb (π.prod g1) (fun p => A p * p.2 ^ 2) κ := Mb.mono D (iA.aestronglyMeasurable.mul mg.aestronglyMeasurable) (Eventually.of_forall fun p => mul_nonneg (A0 p) (sq_nonneg _))
    (Eventually.of_forall fun p => mul_le_mul_of_nonneg_left (w2 p) (A0 p))
  have B3 : Mb (π.prod g1) (fun p => A p * lg (h p.1 p.2)) κ := Mb.mono D (iA.aestronglyMeasurable.mul ml.aestronglyMeasurable) (Eventually.of_forall fun p => mul_nonneg (A0 p) (lg_nn _))
    (Eventually.of_forall fun p => mul_le_mul_of_nonneg_left (w3 p) (A0 p))
  have iH : Integrable (fun p : S × ℝ => h p.1 p.2 * wg h p) (π.prod g1) := by
    refine ((i1.add ch.sq_int).add ch.lg_int).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, wg]; ring
  have HH : Mb (π.prod g1) (fun p : S × ℝ => h p.1 p.2 * wg h p) H := ⟨iH, hH⟩
  have H2 : Mb (π.prod g1) (fun p => h p.1 p.2 * p.2 ^ 2) H := Mb.mono HH ch.sq_int.aestronglyMeasurable (Eventually.of_forall fun p => mul_nonneg (h0 _ _) (sq_nonneg _))
    (Eventually.of_forall fun p => mul_le_mul_of_nonneg_left (w2 p) (h0 _ _))
  have H3 : Mb (π.prod g1) (fun p => h p.1 p.2 * lg (h p.1 p.2)) H := Mb.mono HH ch.lg_int.aestronglyMeasurable (Eventually.of_forall fun p => mul_nonneg (h0 _ _) (lg_nn _))
    (Eventually.of_forall fun p => mul_le_mul_of_nonneg_left (w3 p) (h0 _ _))
  -- the common part
  set c : S → ℝ → ℝ := fun m x => (1 - δ) * min (h m x) (h' m x) with hc
  have d2 : 0 < 1 - δ := by linarith
  have mm : Measurable fun p : S × ℝ => min (h p.1 p.2) (h' p.1 p.2) := mh.min mh'
  have mc : Measurable (Function.uncurry c) := mm.const_mul (1 - δ)
  have n0 (m x) : 0 ≤ min (h m x) (h' m x) := le_min (h0 _ _) (h0' _ _)
  have c0 (m x) : 0 ≤ c m x := mul_nonneg d2.le (n0 m x)
  have c1 (m x) : c m x ≤ h m x := (mul_le_of_le_one_left (n0 m x) (by linarith)).trans (min_le_left _ _)
  have c1' (m x) : c m x ≤ h' m x := (mul_le_of_le_one_left (n0 m x) (by linarith)).trans (min_le_right _ _)
  have im : Integrable (fun p : S × ℝ => min (h p.1 p.2) (h' p.1 p.2)) (π.prod g1) := i1.inf i2
  have ic : Integrable (fun p : S × ℝ => c p.1 p.2) (π.prod g1) := im.const_mul (1 - δ)
  have u1 (p : S × ℝ) : h p.1 p.2 - c p.1 p.2 ≤ A p + δ * h p.1 p.2 := by
    simp only [hA, hc]
    rcases le_total (h p.1 p.2) (h' p.1 p.2) with hh | hh
    · rw [min_eq_left hh]; linarith [abs_nonneg (h p.1 p.2 - h' p.1 p.2)]
    · rw [min_eq_right hh]; nlinarith [le_abs_self (h p.1 p.2 - h' p.1 p.2)]
  have u2 (p : S × ℝ) : h' p.1 p.2 - c p.1 p.2 ≤ A p + δ * h' p.1 p.2 := by
    simp only [hA, hc]
    rcases le_total (h p.1 p.2) (h' p.1 p.2) with hh | hh
    · rw [min_eq_left hh]; nlinarith [neg_abs_le (h p.1 p.2 - h' p.1 p.2)]
    · rw [min_eq_right hh]; linarith [abs_nonneg (h p.1 p.2 - h' p.1 p.2)]
  have I1 : 1 - κ ≤ ∫ p : S × ℝ, min (h p.1 p.2) (h' p.1 p.2) ∂(π.prod g1) := by
    have := integral_mono (i1.sub iA) im fun p => by
      simp only [Pi.sub_apply, hA]
      rcases le_total (h p.1 p.2) (h' p.1 p.2) with hh | hh
      · rw [min_eq_left hh]; linarith [abs_nonneg (h p.1 p.2 - h' p.1 p.2)]
      · rw [min_eq_right hh]; linarith [le_abs_self (h p.1 p.2 - h' p.1 p.2)]
    have e := integral_sub i1 iA
    simp only [Pi.sub_apply] at this
    rw [e, one] at this
    linarith [B1.2]
  have I2 : ∫ p : S × ℝ, min (h p.1 p.2) (h' p.1 p.2) ∂(π.prod g1) ≤ 1 := by rw [← one]; exact integral_mono im i1 fun p => min_le_left _ _
  have Ic : ∫ p : S × ℝ, c p.1 p.2 ∂(π.prod g1) = (1 - δ) * ∫ p : S × ℝ, min (h p.1 p.2) (h' p.1 p.2) ∂(π.prod g1) := integral_const_mul _ _
  set θ := 1 - (1 - δ) * ∫ p : S × ℝ, min (h p.1 p.2) (h' p.1 p.2) ∂(π.prod g1) with hθ
  have t0 : 0 < θ := by nlinarith
  have t1 : θ < 1 := by have := mul_pos d2 (by linarith : 0 < ∫ p : S × ℝ, min (h p.1 p.2) (h' p.1 p.2) ∂(π.prod g1)); linarith
  have k0 : 0 ≤ κ := (integral_nonneg A0).trans B1.2
  have t2 : θ ≤ δ + κ := by nlinarith
  have Ic' : ∫ p : S × ℝ, c p.1 p.2 ∂(π.prod g1) = 1 - θ := by rw [Ic, hθ]; ring
  obtain ⟨P2, K2, L2⟩ := part ch mc c0 c1 t0 Ic'
  obtain ⟨P3, K3, L3⟩ := part ch' mc c0 c1' t0 Ic'
  have Ih : ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) ∂(π.prod g1) = 1 - (1 - θ) := by rw [integral_sub i1 ic, one, Ic']
  obtain ⟨P1, -, -⟩ := part (c := fun m x => h m x - c m x) ch (mh.sub mc) (fun m x => sub_nonneg.mpr (c1 m x)) (fun m x => sub_le_self _ (c0 m x)) (by linarith : 0 < 1 - θ) Ih
  have t3 : (1:ℝ) - θ ≠ 0 := by linarith
  have mg0 {F : S × ℝ → ℝ} {w : S × ℝ → ℝ} {b e B B' : ℝ} (he : 0 ≤ e) (mF : AEStronglyMeasurable F (π.prod g1)) (F0 : ∀ p, 0 ≤ F p) (h1 : Mb (π.prod g1) (fun p => A p * w p) B) {k : S × ℝ → ℝ} (h2 : Mb (π.prod g1) (fun p => k p * w p) B')
      (hF : ∀ p, F p ≤ A p * w p + e * (k p * w p)) (hb : B + e * B' ≤ b) : ∫ p, F p ∂(π.prod g1) ≤ b :=
    (Mb.mono (h1.add (h2.cmul he)) mF (Eventually.of_forall F0) (Eventually.of_forall hF)).2.trans hb
  have q2 : ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) * lg (h p.1 p.2) ∂(π.prod g1) ≤ κ + δ * H := by
    refine mg0 (w := fun p => lg (h p.1 p.2)) d0.le ((mh.sub mc).mul ml).aestronglyMeasurable (fun p => mul_nonneg (sub_nonneg.mpr (c1 _ _)) (lg_nn _)) B3 H3 (fun p => ?_) le_rfl
    have := mul_le_mul_of_nonneg_right (u1 p) (lg_nn (h p.1 p.2)); linarith
  have q4 : ∫ p : S × ℝ, (h p.1 p.2 - c p.1 p.2) * p.2 ^ 2 ∂(π.prod g1) ≤ κ + δ * H := by
    refine mg0 (w := fun p => p.2 ^ 2) d0.le ((mh.sub mc).mul mg).aestronglyMeasurable (fun p => mul_nonneg (sub_nonneg.mpr (c1 _ _)) (sq_nonneg _)) B2 H2 (fun p => ?_) le_rfl
    have := mul_le_mul_of_nonneg_right (u1 p) (sq_nonneg p.2); linarith
  have H2' : Mb (π.prod g1) (fun p => h' p.1 p.2 * p.2 ^ 2) (H + κ) := by
    refine Mb.mono (H2.add B2) ch'.sq_int.aestronglyMeasurable (Eventually.of_forall fun p => mul_nonneg (h0' _ _) (sq_nonneg _)) (Eventually.of_forall fun p => ?_)
    have h5 : h' p.1 p.2 ≤ h p.1 p.2 + A p := by simp only [hA]; linarith [neg_abs_le (h p.1 p.2 - h' p.1 p.2)]
    have := mul_le_mul_of_nonneg_right h5 (sq_nonneg p.2); linarith
  have q5 : ∫ p : S × ℝ, (h' p.1 p.2 - c p.1 p.2) * p.2 ^ 2 ∂(π.prod g1) ≤ κ + δ * (H + κ) := by
    refine mg0 (w := fun p => p.2 ^ 2) d0.le ((mh'.sub mc).mul mg).aestronglyMeasurable (fun p => mul_nonneg (sub_nonneg.mpr (c1' _ _)) (sq_nonneg _)) B2 H2' (fun p => ?_) le_rfl
    have := mul_le_mul_of_nonneg_right (u2 p) (sq_nonneg p.2); linarith
  have q3 : ∫ p : S × ℝ, (h' p.1 p.2 - c p.1 p.2) * lg (h' p.1 p.2) ∂(π.prod g1) ≤ κ + δ * lg C := by
    have a1 : Mb (π.prod g1) (fun p => A p * lg C) κ := ⟨iA.mul_const _, by rw [integral_mul_const, mul_comm]; exact D'⟩
    have a2 : Mb (π.prod g1) (fun p => h' p.1 p.2 * lg C) (lg C) := ⟨i2.mul_const _, by rw [integral_mul_const, show ∫ p : S × ℝ, h' p.1 p.2 ∂(π.prod g1) = 1 from ch'.one, one_mul]⟩
    refine mg0 (w := fun _ => lg C) d0.le ((mh'.sub mc).mul (lg_meas.comp mh')).aestronglyMeasurable (fun p => mul_nonneg (sub_nonneg.mpr (c1' _ _)) (lg_nn _)) a1 a2 (fun p => ?_) le_rfl
    have r1 := mul_le_mul_of_nonneg_left (lg_mono (h0' p.1 p.2) (hC p.1 p.2)) (sub_nonneg.mpr (c1' p.1 p.2))
    have r2 := mul_le_mul_of_nonneg_right (u2 p) (lg_nn C); linarith
  refine ⟨θ, _, _, _, _, _, P1, P2, P3, t0, t1, t2, ?_, ?_, K2.trans (by linarith), K3.trans (by linarith), L2, L3, ?_, ?_⟩
  · funext m x; simp only [mx]; field_simp; ring
  · funext m x; simp only [mx]; field_simp; ring
  · rw [← mul_assoc, mul_inv_cancel₀ t0.ne', one_mul]; exact q4
  · rw [← mul_assoc, mul_inv_cancel₀ t0.ne', one_mul]; exact q5

/-- **Decomposition with prescribed accuracy.** -/
theorem dec_lim (ch : Chan π h) (hε : 0 < ε) : ∃ κ > 0, ∀ (h' : S → ℝ → ℝ) (C : ℝ), Chan π h' → (∀ m x, h' m x ≤ C) → Mb (π.prod g1) (fun p => |h p.1 p.2 - h' p.1 p.2| * wg h p) κ →
    lg C * ∫ p : S × ℝ, |h p.1 p.2 - h' p.1 p.2| ∂(π.prod g1) ≤ κ → ∃ θ f1 f2 f3 M2 M3, Dc π h h' θ f1 f2 f3 ε M2 M3 := by
  obtain ⟨η, η0, hη⟩ := hb_small (show 0 < ε / 4 by positivity)
  set H := ∫ p : S × ℝ, h p.1 p.2 * wg h p ∂(π.prod g1) with hH
  have H0 : 0 ≤ H := integral_nonneg fun p => mul_nonneg (ch.nn _ _) (by unfold wg; have := lg_nn (h p.1 p.2); positivity)
  refine ⟨min (min (η / 2) (ε / 16)) (1 / 2), by positivity, fun h' C ch' hC D D' => ?_⟩
  set κ := min (min (η / 2) (ε / 16)) (1 / 2) with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ 1 / 2 := min_le_right _ _
  have l0 := lg_nn C
  set δ := min (min (min (η / 2) (1 / 2)) (ε / 2)) (min (ε / (16 * (H + 1))) (ε / (16 * (lg C + 1)))) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ η / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have d2 : δ ≤ 1 / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have d5 : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ * (H + 1) ≤ ε / 16 := by
    have := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) : δ ≤ ε / (16 * (H + 1))) (by positivity : 0 ≤ H + 1)
    refine this.trans (le_of_eq ?_); field_simp
  have d4 : δ * (lg C + 1) ≤ ε / 16 := by
    have := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _) : δ ≤ ε / (16 * (lg C + 1))) (by positivity : 0 ≤ lg C + 1)
    refine this.trans (le_of_eq ?_); field_simp
  obtain ⟨θ, f1, f2, f3, M2, M3, c1, c2, c3, t0, t1, t2, e2, e3, q2, q3, b2, b3, r2, r3⟩ := dec ch ch' d0 (by linarith) hC (by linarith) D D' le_rfl
  obtain ⟨g1', g2'⟩ := hη θ t0 (by linarith)
  have m2 : 0 ≤ M2 := (integral_nonneg fun _ => sq_nonneg _).trans b2.2
  have m3 : 0 ≤ M3 := (integral_nonneg fun _ => sq_nonneg _).trans b3.2
  have dk : δ * κ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) d0.le
  refine ⟨θ, f1, f2, f3, M2, M3, c1, c2, c3, t0, t1, by linarith, by linarith, e2, e3, by linarith, by linarith, b2, b3, m2, m3, by linarith⟩
end Full
