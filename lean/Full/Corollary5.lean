import Full.Str5
/-! **Corollary 5 of the paper**: strong signals in two Gaussian classes.

The class means are `±μ v` and `u² = lim d/n` is fixed while `μ → ∞` after the proportional limit. `m₀ = √(μ² + u²)` is `m0 μ u`. The largest margin is `kgs μ u`, the error without a training
requirement is `Rfree μ u` and the sharp error at margin `κ` is `Rmar μ u κ`. These are the quantities of Theorem 2 for this model. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {u : ℝ}

/-- The largest margin `κ_*` for two Gaussian classes. -/
def kgs (μ u : ℝ) : ℝ := kmax (locf μ) (pg μ u) u
/-- The optimal error `R(√p)` without a training requirement. -/
def Rfree (μ u : ℝ) : ℝ := risk (locf μ) √(pg μ u)
/-- The sharp error at margin `κ`. -/
def Rmar (μ u κ : ℝ) : ℝ := bopt (locf μ) (pg μ u) (u ^ 2) κ

theorem risk_free_pos {μ : ℝ} (hμ : 0 < μ) (u : ℝ) : 0 < Rfree μ u := by rw [Rfree, free_eq hμ]; exact pP_pos _

/-- **Corollary 5 (strong signal).** Fix `u > 0` and let `μ → ∞`.

1. Eventually `κ_* > 0`, and `κ_* = m₀ - (1 + o(1)) √(2 log m₀)`.
2. The limiting error `R_max = R(t_*)` of maximum margin, with the `t_*` of Theorem 3, satisfies `log (R_max/R_free) ~ μ/√(2 log μ)`, and it tends to zero.
3. For fixed `b ≥ √2` the margin `κ = m₀ - b √(log m₀)` is eventually feasible, `κ/κ_* → 1`, `R_κ → 0` and
   `log (R_κ/R_free) ~ m₀^(2 - b²/2) / (√(2π) u² b³ (log m₀)^(3/2))`. So `R_κ/R_free` tends to one for `b ≥ 2` and diverges for `b < 2`.
4. For fixed `s` let `y₀ > 0` with `y₀² = 4 log m₀ - 3 log log m₀ + s`. The margin `κ = m₀ - y₀` is eventually feasible, `κ/κ_* → 1` and `R_κ/R_free → exp (e^(-s/2)/(8 √(2π) u²))`.
5. The best error with zero training errors has `R_0/R_free → 1`, and `R_free → 0`. -/
theorem corollary5 (hu : 0 < u) :
    ((∀ᶠ μ in atTop, 0 < kgs μ u) ∧ Tendsto (fun μ => (m0 μ u - kgs μ u) / √(2 * Real.log (m0 μ u))) atTop (𝓝 1)) ∧
    (∀ T : ℝ → ℝ, (∀ᶠ μ in atTop, Dk (nuf (locf μ) (pg μ u)) (kgs μ u) (T μ) = ENNReal.ofReal (u ^ 2)) →
      Tendsto (fun μ => Real.log (Rtt (locf μ) (pg μ u) (T μ) / Rfree μ u) / (μ / √(2 * Real.log μ))) atTop (𝓝 1) ∧ Tendsto (fun μ => Rtt (locf μ) (pg μ u) (T μ)) atTop (𝓝 0)) ∧
    (∀ b, √2 ≤ b → let κ := fun μ => m0 μ u - b * √(Real.log (m0 μ u))
      (∀ᶠ μ in atTop, 0 ≤ κ μ ∧ κ μ < kgs μ u) ∧ Tendsto (fun μ => κ μ / kgs μ u) atTop (𝓝 1) ∧ Tendsto (fun μ => Rmar μ u (κ μ)) atTop (𝓝 0) ∧
      Tendsto (fun μ => Real.log (Rmar μ u (κ μ) / Rfree μ u) / (m0 μ u ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ)))) atTop (𝓝 1) ∧
      (2 ≤ b → Tendsto (fun μ => Rmar μ u (κ μ) / Rfree μ u) atTop (𝓝 1)) ∧ (b < 2 → Tendsto (fun μ => Rmar μ u (κ μ) / Rfree μ u) atTop atTop)) ∧
    (∀ (s : ℝ) (y0 : ℝ → ℝ), (∀ᶠ μ in atTop, 0 < y0 μ ∧ y0 μ ^ 2 = 4 * Real.log (m0 μ u) - 3 * Real.log (Real.log (m0 μ u)) + s) →
      (∀ᶠ μ in atTop, 0 ≤ m0 μ u - y0 μ ∧ m0 μ u - y0 μ < kgs μ u) ∧ Tendsto (fun μ => (m0 μ u - y0 μ) / kgs μ u) atTop (𝓝 1) ∧
      Tendsto (fun μ => Rmar μ u (m0 μ u - y0 μ) / Rfree μ u) atTop (𝓝 (Real.exp (Real.exp (-(s / 2)) / (8 * √(2 * Real.pi) * u ^ 2))))) ∧
    Tendsto (fun μ => Rmar μ u 0 / Rfree μ u) atTop (𝓝 1) ∧ Tendsto (fun μ => Rfree μ u) atTop (𝓝 0) := by
  have r0 : 0 < u ^ 2 := by positivity
  obtain ⟨X, P⟩ := pk_ex hu
  have mt := m0_top u
  have ps := P.hp hu
  -- positive ratios
  have q0 (κ : ℝ → ℝ) (hκ : ∀ᶠ μ in atTop, 0 ≤ κ μ ∧ κ μ < kgs μ u) : ∀ᶠ μ in atTop, 0 < Rmar μ u (κ μ) / Rfree μ u := by
    filter_upwards [hκ, eventually_gt_atTop 0] with μ a hμ
    obtain ⟨x, x1, x2⟩ := P.ex μ hμ _ a.1 a.2
    refine div_pos ?_ (risk_free_pos hμ u)
    rw [Rmar, P.opt μ hμ _ x a.1 x1 x2]; exact pP_pos _
  have L1 : Tendsto (fun μ => Real.log (m0 μ u)) atTop atTop := Real.tendsto_log_atTop.comp mt
  -- the scale `b √(log m₀)`
  have S3 (b : ℝ) (hb : √2 ≤ b) := by
    have b0 : 0 < b := (Real.sqrt_pos.mpr two_pos).trans_le hb
    refine P.before hu (y0 := fun μ => b * √(Real.log (m0 μ u))) ((Real.tendsto_sqrt_atTop.comp L1).const_mul_atTop b0) ?_ ?_
    · filter_upwards [mt.eventually_gt_atTop 1] with μ h using scale_c hb h
    · have := (log_lin mt 1).const_mul b
      rw [mul_zero] at this
      exact this.congr fun μ => by rw [one_mul]; ring
  have E3 (b : ℝ) (hb : √2 ≤ b) : ∀ᶠ μ in atTop, m0 μ u ^ 2 * (gph (b * √(Real.log (m0 μ u))) / (u ^ 2 * (b * √(Real.log (m0 μ u))) ^ 3)) = m0 μ u ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ)) := by
    filter_upwards [mt.eventually_gt_atTop 1] with μ h using scale_b ((Real.sqrt_pos.mpr two_pos).trans_le hb) u h
  have T3 (b : ℝ) (hb : √2 ≤ b) : Tendsto (fun μ => Real.log (Rmar μ u (m0 μ u - b * √(Real.log (m0 μ u))) / Rfree μ u) / (m0 μ u ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ)))) atTop (𝓝 1) :=
    (S3 b hb).2.1.congr' ((E3 b hb).mono fun μ h => by simp only [h]; rfl)
  have p3 (b : ℝ) (hb : √2 ≤ b) : ∀ᶠ μ in atTop, 0 < m0 μ u ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ)) := by
    have b0 : 0 < b := (Real.sqrt_pos.mpr two_pos).trans_le hb
    filter_upwards [mt.eventually_gt_atTop 1] with μ h
    have := Real.log_pos h
    have : 0 < m0 μ u := by linarith
    positivity
  have R1 (b : ℝ) (hb : √2 ≤ b) (h2 : 2 ≤ b) : Tendsto (fun μ => Rmar μ u (m0 μ u - b * √(Real.log (m0 μ u))) / Rfree μ u) atTop (𝓝 1) := by
    have b0 : 0 < b := by linarith
    have z : Tendsto (fun μ => m0 μ u ^ (2 - b ^ 2 / 2) / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
      have c0 : 0 < √(2 * Real.pi) * u ^ 2 * b ^ 3 := by positivity
      have a : Tendsto (fun μ => 1 / (√(2 * Real.pi) * u ^ 2 * b ^ 3 * Real.log (m0 μ u) ^ (3 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_rpow_atTop (show (0:ℝ) < 3 / 2 by norm_num)).comp L1).const_mul_atTop c0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ((p3 b hb).mono fun _ h => h.le) ?_
      filter_upwards [mt.eventually_gt_atTop 1] with μ h
      have := Real.log_pos h
      refine div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos h.le (by nlinarith)) (by positivity)
    have := rat_exp' (T3 b hb) (q0 _ (S3 b hb).1) (p3 b hb) z
    rwa [Real.exp_zero] at this
  have R2 (b : ℝ) (hb : √2 ≤ b) (h2 : b < 2) : Tendsto (fun μ => Rmar μ u (m0 μ u - b * √(Real.log (m0 μ u))) / Rfree μ u) atTop atTop := by
    have b0 : 0 < b := (Real.sqrt_pos.mpr two_pos).trans_le hb
    refine rat_top' (T3 b hb) (q0 _ (S3 b hb).1) ?_
    have a0 : 0 < 2 - b ^ 2 / 2 := by nlinarith
    have c0 : 0 < √(2 * Real.pi) * u ^ 2 * b ^ 3 := by positivity
    have a := (log_pw (3 / 2) a0).comp mt
    have a' : Tendsto (fun μ => Real.log (m0 μ u) ^ (3 / 2 : ℝ) / m0 μ u ^ (2 - b ^ 2 / 2)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨a, ?_⟩
      filter_upwards [mt.eventually_gt_atTop 1] with μ h
      have := Real.log_pos h
      have : 0 < m0 μ u := by linarith
      exact mem_Ioi.mpr (by positivity)
    refine ((tendsto_inv_nhdsGT_zero.comp a').const_mul_atTop (inv_pos.mpr c0)).congr' ?_
    filter_upwards [mt.eventually_gt_atTop 1] with μ h
    have := Real.log_pos h
    have m1 : 0 < m0 μ u := by linarith
    have : 0 < m0 μ u ^ (2 - b ^ 2 / 2) := Real.rpow_pos_of_pos m1 _
    simp only [Function.comp]; field_simp
  have s2 : √2 ≤ 2 := by rw [Real.sqrt_le_left two_pos.le]; norm_num
  have Fr0 : Tendsto (fun μ => Rfree μ u) atTop (𝓝 0) := by
    refine (pP_lim.comp (A_top u)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with μ hμ using (free_eq hμ u).symm
  refine ⟨⟨(P.ev hu).mono fun μ h => h.1, ?_⟩, fun T hT => P.at_max hu (hT.mono fun μ h => h.le), fun b hb => ⟨(S3 b hb).1, (S3 b hb).2.2.1, (S3 b hb).2.2.2, T3 b hb, R1 b hb, R2 b hb⟩, fun s y0 hy => ?_, ?_, Fr0⟩
  · refine (pk_kst r0 mt ps).congr' ?_
    filter_upwards [P.ev hu] with μ h
    rw [neg_neg, kgs, h.2]
  · have ey : ∀ᶠ μ in atTop, y0 μ = fsc s (m0 μ u) := by
      filter_upwards [hy, mt.eventually (fsc_rat s).2] with μ a b
      exact (pow_left_inj₀ a.1.le b.2.le two_ne_zero).mp (a.2.trans b.1.symm)
    have B := P.before hu (y0 := y0) (((fsc_top s).comp mt).congr' (ey.mono fun μ h => h.symm)) (by
        filter_upwards [ey, mt.eventually (fsc_c s)] with μ a b
        rw [a]; exact b) (((fsc_lin s).comp mt).congr' (ey.mono fun μ h => by simp only [Function.comp, h]))
    refine ⟨B.1, B.2.2.1, ?_⟩
    have e : Tendsto (fun μ => m0 μ u ^ 2 * (gph (y0 μ) / (u ^ 2 * y0 μ ^ 3))) atTop (𝓝 (Real.exp (-(s / 2)) / (8 * √(2 * Real.pi) * u ^ 2))) :=
      ((fsc_lim hu s).comp mt).congr' (ey.mono fun μ h => by simp only [Function.comp, h])
    refine rat_exp' B.2.1 (q0 _ B.1) ?_ e
    filter_upwards [hy, eventually_gt_atTop 0] with μ a hμ
    have := m0_pos hμ u
    have := gph_pos (y0 μ)
    have := a.1
    positivity
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (R1 2 s2 le_rfl) ?_ ?_
    · filter_upwards [P.ev hu, eventually_gt_atTop 0] with μ a hμ
      obtain ⟨x, x1, x2⟩ := P.ex μ hμ 0 le_rfl a.1
      rw [one_le_div (risk_free_pos hμ u), Rmar, P.opt μ hμ 0 x le_rfl x1 x2, Rfree, free_eq hμ]
      refine measureReal_mono (Iic_subset_Iic.mpr (neg_le_neg ?_))
      have := m0_pos hμ u
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (lx_lt r0 _).le) this.le
    · filter_upwards [(S3 2 s2).1, eventually_gt_atTop 0] with μ a hμ
      refine div_le_div_of_nonneg_right ?_ (risk_free_pos hμ u).le
      rcases a.1.eq_or_lt with e | e
      · exact le_of_eq (by rw [← e])
      · exact ((margin_cost (locf_cls hμ) hu (locf_max hμ hu)).1 0 _ le_rfl e a.2).le
end Full

#print axioms Full.corollary5
