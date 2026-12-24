import Full.Fe3
/-! **The margin correction for large samples**: a bounded matrix with slack in every coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (Slack strict_stop)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {d n : ℕ} {κ κ' c t B K η : ℝ}

theorem mlt_lim : Tendsto mlt atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp (tendsto_natCast_atTop_atTop.comp lgn_lim)
theorem dlt_eq (n : ℕ) : dlt n = (mlt n)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
theorem dlt_lim : Tendsto dlt atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp mlt_lim
  exact h.congr fun n => (dlt_eq n).symm
theorem lgn_sq (n : ℕ) : √(lgn n : ℝ) = mlt n ^ 4 := by
  rw [mlt, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]; norm_num

/-- Bound for the gap of the first stage. -/
def gapn (B K : ℝ) (n : ℕ) : ℝ := (1 + mlt n ^ 2 + ((1 + B * mlt n) ^ 2 + (K + B) ^ 2)) / (2 * √(lgn n : ℝ))

theorem gap_lim (B K : ℝ) : Tendsto (gapn B K) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (mlt n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp mlt_lim
  have h2 : Tendsto (fun n => ((mlt n)⁻¹ ^ 4 + (mlt n)⁻¹ ^ 2 + ((((mlt n)⁻¹ ^ 2 + B * (mlt n)⁻¹)) ^ 2 + (K + B) ^ 2 * (mlt n)⁻¹ ^ 4)) / 2) atTop (𝓝 0) := by
    have c : Continuous fun x : ℝ => (x ^ 4 + x ^ 2 + (((x ^ 2 + B * x)) ^ 2 + (K + B) ^ 2 * x ^ 4)) / 2 := by fun_prop
    have := (c.tendsto' 0 0 (by norm_num)).comp h1
    exact this
  refine h2.congr' ?_
  filter_upwards [mlt_lim.eventually_gt_atTop 0] with n hn
  rw [gapn, lgn_sq]; field_simp

/-- The geometric rate is below the stopping level. -/
theorem sml_ev {ρ C : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, C * ρ ^ (lgn n ^ 2) < (√(n:ℝ))⁻¹ * dlt n / 2 := by
  set l := -Real.log ρ with hl
  have l0 : 0 < l := neg_pos.mpr (Real.log_neg r0 r1)
  have L : Tendsto (fun n : ℕ => (lgn n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp lgn_lim
  filter_upwards [L.eventually_ge_atTop 1, L.eventually_ge_atTop ((3 + Real.log (2 * C)) / l), L.eventually_gt_atTop (3 + |Real.log (2 * C)|), L.eventually_ge_atTop (4 / l), eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
  set J : ℝ := (lgn n : ℝ) with hJ
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have a1 : Real.exp (-J) ≤ (√(n:ℝ))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.sqrt_pos.mpr n0) ?_
    have : (n:ℝ) ≤ Real.exp J := by rw [← Real.log_le_iff_le_exp n0]; exact Nat.le_ceil _
    refine (Real.sqrt_le_sqrt this).trans ?_
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    exact le_self_pow₀ (Real.one_le_exp (by linarith)) two_ne_zero
  have a2 : Real.exp (-J) ≤ dlt n := by
    rw [Real.exp_neg, dlt_eq]
    have m0 : 0 < mlt n := Real.rpow_pos_of_pos (by linarith) _
    refine inv_anti₀ m0 ?_
    have : mlt n ≤ J := by
      have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : ((1/8 : ℝ)) ≤ 1)
      rwa [Real.rpow_one] at this
    linarith [Real.add_one_le_exp J]
  have a3 : 2 * C * ρ ^ (lgn n ^ 2) = Real.exp (Real.log (2 * C) - l * J ^ 2) := by
    rw [Real.exp_sub, Real.exp_log (by positivity), hl, neg_mul, Real.exp_neg, div_inv_eq_mul]
    congr 1
    rw [← Real.exp_log (pow_pos r0 _), Real.log_pow, Nat.cast_pow, mul_comm (Real.log ρ)]
  have a4 : Real.log (2 * C) - l * J ^ 2 < -J + -J := by
    have b1 : 4 ≤ l * J := by have := (div_le_iff₀ l0).mp h4; linarith
    have b2 : 4 * J ≤ l * J ^ 2 := by nlinarith
    have b3 := le_abs_self (Real.log (2 * C))
    linarith
  have a5 := Real.exp_lt_exp.mpr a4
  rw [← a3, Real.exp_add] at a5
  have a6 := mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)
  linarith

theorem bvx_nm (hκ : 0 ≤ κ) (hn : 0 < n) : ‖bvx κ n‖ = κ := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [← sq_eq_sq₀ (norm_nonneg _) hκ, EuclideanSpace.real_norm_sq_eq]
  simp only [bvx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt n0.le]
  field_simp

theorem opx_nm {X : Fin n → Ed d} (hn : 0 < n) (hX : ‖rm X‖ ≤ B * √(n:ℝ)) (x : Ed d) : ‖opx X x‖ ≤ B * ‖x‖ := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have s0 := Real.sqrt_pos.mpr n0
  change ‖(√(n:ℝ))⁻¹ • rm X x‖ ≤ _
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos s0, inv_mul_le_iff₀ s0]
  refine ((rm X).le_opNorm x).trans ((mul_le_mul_of_nonneg_right hX (norm_nonneg _)).trans_eq (by ring))

/-- **The rule for large samples.** For a matrix with `‖X‖ ≤ B √n` and slack `c`, the corrected direction has margin above `κ`, and its product with `e` is almost that of any feasible vector `w`. -/
theorem fcl_ok (hB : 1 ≤ B) (hc : 0 < c) (hκ : 0 ≤ κ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (X : Fin n → Ed d) (e w : Ed d), ‖e‖ ≤ 1 → ‖rm X‖ ≤ B * √(n:ℝ) → Slack (opx X) (bvx (κ + dlt n) n) c →
    ‖w‖ ≤ 1 → (∀ i, κ + dlt n ≤ ⟪X i, w⟫) → η ≤ ⟪e, w⟫ → ‖fcl κ X e‖ = 1 ∧ (∀ i, κ < ⟪X i, fcl κ X e⟫) ∧ ⟪e, w⟫ - η ≤ ⟪e, fcl κ X e⟫ := by
  have B0 : 0 ≤ B := by linarith
  obtain ⟨ρ, C, r0, r1, C0, H⟩ := cor_ok hB hc (show 0 ≤ κ + 1 by linarith)
  have g1 := gap_lim B (κ + 1)
  have g2 : Tendsto (fun n => gapn B (κ + 1) n + C * ((2 + gapn B (κ + 1) n) * (mlt n)⁻¹)) atTop (𝓝 0) := by
    have := g1.add (((g1.const_add 2).mul (tendsto_inv_atTop_zero.comp mlt_lim)).const_mul C)
    simpa using this
  filter_upwards [sml_ev r0 r1 C0, g2.eventually (gt_mem_nhds hη), mlt_lim.eventually_ge_atTop 1, eventually_gt_atTop 0, lgn_lim.eventually_gt_atTop 0] with n h1 h2 h3 hn hJ d X e w he hX sl hw hf hew
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have s0 := Real.sqrt_pos.mpr n0
  have si : 0 < (√(n:ℝ))⁻¹ := inv_pos.mpr s0
  have m0 : 0 < mlt n := by linarith
  have d0 : 0 < dlt n := by rw [dlt_eq]; positivity
  have d1 : dlt n ≤ 1 := by rw [dlt_eq]; exact inv_le_one_of_one_le₀ h3
  have hA := opx_nm hn hX
  have hT := opx_tr X
  have bn : ‖bvx (κ + dlt n) n‖ ≤ κ + 1 := by rw [bvx_nm (by linarith) hn]; linarith
  have hG (u : Ed d) (v : Ed n) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ mlt n) : ‖e + otx X v‖ ^ 2 + ‖bvx (κ + dlt n) n - opx X u‖ ^ 2 ≤ (1 + B * mlt n) ^ 2 + ((κ + 1) + B) ^ 2 := by
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    · exact (norm_add_le _ _).trans (add_le_add he ((tr_le hT hA B0 v).trans (mul_le_mul_of_nonneg_left hv B0)))
    · exact (norm_sub_le _ _).trans (add_le_add bn ((hA u).trans (mul_le_of_le_one_right B0 hu)))
  obtain ⟨p1, p2⟩ := pav_out (b := bvx (κ + dlt n) n) hT m0 hJ he hw (fun i => by rw [opx_app]; exact mul_le_mul_of_nonneg_left (hf i) si.le) hG
  change ⟪e, w⟫ - gapn B (κ + 1) n ≤ ⟪e, frs κ X e⟫ at p1
  change ‖rsd (opx X) (bvx (κ + dlt n) n) (frs κ X e)‖ ≤ (2 + gapn B (κ + 1) n) / mlt n at p2
  obtain ⟨q1, q2, q3⟩ := H (opx X) (otx X) (bvx (κ + dlt n) n) (frs κ X e) ((√(n:ℝ))⁻¹ * dlt n / 2) (lgn n ^ 2) hT hA bn sl (pav_in m0.le _) h1
  change ‖rsd (opx X) (bvx (κ + dlt n) n) (fcr κ X e).1‖ < _ at q1
  change ‖(fcr κ X e).1‖ ≤ 1 at q2
  change ‖(fcr κ X e).1 - frs κ X e‖ ≤ _ at q3
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t1, t2, t3⟩ := strict_stop (X := X) (y := rsd (opx X) (bvx (κ + dlt n) n) (fcr κ X e).1) hκ d0 si q2 (fun i => by rw [rsd, psp_app, PiLp.sub_apply, opx_app, mul_sub]; rfl) q1
  have ef : fcl κ X e = TrainingMargin.unit (fcr κ X e).1 := by rw [fcl, if_pos q1]; rfl
  set z := (fcr κ X e).1
  rw [ef]
  refine ⟨t2, fun i => by linarith [t3 i], ?_⟩
  have u1 : |⟪e, z⟫ - ⟪e, frs κ X e⟫| ≤ C * ((2 + gapn B (κ + 1) n) * (mlt n)⁻¹) := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans (q3.trans ?_))
    rw [← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left p2 C0.le
  have u2 : ⟪e, w⟫ - η ≤ ⟪e, z⟫ := by linarith [(abs_le.mp u1).1]
  refine u2.trans ?_
  have z0 : 0 < ‖z‖ := norm_pos_iff.mpr t1
  rw [TrainingMargin.unit, real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ z0]
  exact mul_le_of_le_one_right (by linarith) q2

/-- **Slack of all rows** from the slack with an axis. -/
theorem slk_sl {X : Fin n → Ed d} {e : Ed d} (he : ‖e‖ = 1) (hn : 0 < n) (hκ : κ ≤ κ') (H : ∀ y ∈ Sv n, η * √(n:ℝ) ≤ slk X e κ' t y) : Slack (opx X) (bvx κ n) (η / √(1 + t ^ 2)) := by
  intro y hy
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have s0 := Real.sqrt_pos.mpr n0
  have q0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have q2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  by_cases y0 : ‖y‖ = 0
  · refine ⟨0, by simp, ?_⟩
    rw [norm_eq_zero.mp y0]; simp
  have y1 : 0 < ‖y‖ := (norm_nonneg _).lt_of_ne (Ne.symm y0)
  have hs := H (‖y‖⁻¹ • y) ⟨fun i => mul_nonneg (by positivity) (hy i), dr_norm (norm_pos_iff.mp y1)⟩
  set a := bk X y with ha
  have e1 : ∑ i, (‖y‖⁻¹ • y) i • X i = ‖y‖⁻¹ • a := by
    rw [ha, bk, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  have e2 : pef e (‖y‖⁻¹ • a) = ‖y‖⁻¹ • pef e a := by unfold pef; rw [real_inner_smul_left, smul_sub, smul_smul]
  have e3 : ∑ i, (‖y‖⁻¹ • y) i * (κ' * √(1 + t ^ 2) - t * ⟪X i, e⟫) = ‖y‖⁻¹ * (κ' * √(1 + t ^ 2) * ∑ i, y i - t * ⟪a, e⟫) := by
    rw [ha, bk, sum_inner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]; ring
  rw [slk, e1, e2, e3, norm_smul, norm_inv, norm_norm, ← mul_sub] at hs
  have hs2 : η * √(n:ℝ) * ‖y‖ ≤ ‖pef e a‖ - (κ' * √(1 + t ^ 2) * ∑ i, y i - t * ⟪a, e⟫) := by
    have := mul_le_mul_of_nonneg_right hs y1.le
    rwa [mul_comm ‖y‖⁻¹, inv_mul_cancel_right₀ y0] at this
  set x := dr (pef e a) with hx
  have x1 : ‖x‖ ≤ 1 := dr_le _
  have x2 : ⟪x, e⟫ = 0 := by rw [hx, dr, real_inner_smul_left, pef_e he, mul_zero]
  have x3 : ⟪a, x⟫ = ‖pef e a‖ := by
    rw [← pef_ip x2]
    by_cases h0 : pef e a = 0
    · rw [h0]; simp
    · rw [hx, dr, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have := norm_pos_iff.mpr h0
      field_simp
  refine ⟨(√(1 + t ^ 2))⁻¹ • (t • e + x), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos q0, inv_mul_le_iff₀ q0, mul_one]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm, x2, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg x]
  · have sy : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
    have b1 : ⟪y, bvx κ n⟫ = (√(n:ℝ))⁻¹ * (κ * ∑ i, y i) := by
      rw [real_inner_comm, bvx, cvc_inner, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [inner_sub_right, ← opx_tr, otx, ← ha, real_inner_smul_left, real_inner_smul_right, inner_add_right, real_inner_smul_right, x3, b1]
    have b2 : κ * ∑ i, y i ≤ κ' * ∑ i, y i := mul_le_mul_of_nonneg_right hκ sy
    have b3 : η / √(1 + t ^ 2) * ‖y‖ = (√(n:ℝ))⁻¹ * ((√(1 + t ^ 2))⁻¹ * (η * √(n:ℝ) * ‖y‖)) := by field_simp
    rw [b3, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have b4 := mul_le_mul_of_nonneg_left hs2 (inv_pos.mpr q0).le
    have b5 : (√(1 + t ^ 2))⁻¹ * (‖pef e a‖ - (κ' * √(1 + t ^ 2) * ∑ i, y i - t * ⟪a, e⟫)) = (√(1 + t ^ 2))⁻¹ * (t * ⟪a, e⟫ + ‖pef e a‖) - κ' * ∑ i, y i := by field_simp; ring
    linarith
end Full
