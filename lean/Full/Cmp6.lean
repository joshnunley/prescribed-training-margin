import Full.Cmp5
/-! **The determinant of the data matrix.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem erc_le {d n b K η r B1 B3 D V ε3 l : ℝ} (n0 : 0 < n) (hd : d ≤ 2 * l * n) (hb : 0 < b) (hK : 0 ≤ K) (hη : 0 < η) (hr : 0 < r) (hB1 : 0 ≤ B1) (hB3 : 0 ≤ B3) (hV : V ≤ ε3 * n ^ 2) :
    erc d n b K η r (B1 * n) (B3 * n ^ 3) D V ≤ (2 * b)⁻¹ * K * (1 / 2 * (η * (2 * l * B3) + D / η) + (r / 2 * ((4 * B1 + 8) / n + 10 * ε3) + 2 * l * (1 + B1) / r)) := by
  unfold erc
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hη.le) le_rfl) (by norm_num)) ?_) (by positivity)
  · have e : d * (B3 * n ^ 3 * n⁻¹ ^ 4) = d / n * B3 := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ n0).mpr hd) hB3
  · have e : n⁻¹ * (n⁻¹ * (r / 2 * (4 * (B1 * n) + 10 * V + 8 * n) + (n * d + d * (B1 * n)) / r)) = r / 2 * ((4 * B1 + 8) / n + 10 * (V / n ^ 2)) + d / n * (1 + B1) / r := by field_simp; ring
    rw [e]
    have h1 : V / n ^ 2 ≤ ε3 := (div_le_iff₀ (by positivity)).mpr hV
    have h2 : d / n ≤ 2 * l := (div_le_iff₀ n0).mpr hd
    gcongr

/-- Choice of the constants. -/
theorem erc_small {b K B1 B3 l ε : ℝ} (hl : 0 < l) (hb : 0 < b) (hK : 0 ≤ K) (hB1 : 0 ≤ B1) (hB3 : 0 ≤ B3) (hε : 0 < ε) : ∃ η > 0, ∃ r > 0, ∃ ε3 > 0, ∃ ε4 > 0, ∃ N : ℝ,
    ∀ d n D V : ℝ, 0 < n → d ≤ 2 * l * n → N ≤ n → D ≤ ε4 → V ≤ ε3 * n ^ 2 → erc d n b K η r (B1 * n) (B3 * n ^ 3) D V ≤ ε := by
  obtain ⟨q, hq⟩ : ∃ q, q = (2 * b)⁻¹ * K := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  set e := ε / (5 * (q + 1)) with he
  have e0 : 0 < e := by positivity
  set η := e / (l * B3 + 1) with hη
  have η0 : 0 < η := by positivity
  set r := 2 * l * (1 + B1) / e + 1 with hr
  have r0 : 0 < r := by positivity
  refine ⟨η, η0, r, r0, e / (5 * r), by positivity, 2 * η * e, by positivity, r * (4 * B1 + 8) / (2 * e), fun d n D V n0 hd hN hD hV => ?_⟩
  refine (erc_le n0 hd hb hK η0 r0 hB1 hB3 hV).trans ?_
  rw [← hq]
  have a1 : 1 / 2 * (η * (2 * l * B3)) ≤ e := by
    have : 1 / 2 * (η * (2 * l * B3)) = e * (l * B3 / (l * B3 + 1)) := by rw [hη]; field_simp
    rw [this]
    exact mul_le_of_le_one_right e0.le ((div_le_one (by positivity)).mpr (by linarith))
  have a2 : 1 / 2 * (D / η) ≤ e := by
    have : D / η ≤ 2 * e := (div_le_iff₀ η0).mpr (by linarith)
    linarith
  have a3 : r / 2 * ((4 * B1 + 8) / n) ≤ e := by
    rw [div_le_iff₀ (by positivity)] at hN
    rw [← mul_div_assoc, div_le_iff₀ n0]; linarith
  have a4 : r / 2 * (10 * (e / (5 * r))) = e := by field_simp; ring
  have a5 : 2 * l * (1 + B1) / r ≤ e := by
    rw [div_le_iff₀ r0]
    have : e * r = 2 * l * (1 + B1) + e := by rw [hr]; field_simp
    linarith
  have a6 : 1 / 2 * (η * (2 * l * B3) + D / η) + (r / 2 * ((4 * B1 + 8) / n + 10 * (e / (5 * r))) + 2 * l * (1 + B1) / r) ≤ 5 * e := by
    rw [mul_add, mul_add]; linarith
  calc _ ≤ q * (5 * e) := mul_le_mul_of_nonneg_left a6 q0
    _ = ε * (q / (q + 1)) := by rw [he]; field_simp
    _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

theorem rp_lip (j : ℕ) (x y : ℝ) : |rp j x - rp j y| ≤ |x - y| := by
  unfold rp
  have h1 := abs_max_sub_max_le_max 0 (min 1 (x - j)) 0 (min 1 (y - j))
  have h2 := abs_min_sub_min_le_max 1 (x - j) 1 (y - j)
  rw [sub_self, abs_zero, sub_sub_sub_cancel_right] at h2
  rw [sub_self, abs_zero] at h1
  exact (h1.trans (max_le (abs_nonneg _) le_rfl)).trans (h2.trans (max_le (abs_nonneg _) le_rfl))

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

/-- A ramp of the mark, as a function of the margin. -/
theorem ramp_bl (hp : p < 1) (h0 : 0 ≤ p) (j : ℕ) (K' : ℝ) {η : ℝ} (hη : 0 < η) : ∃ M, 0 ≤ M ∧ ∀ m, BL (fun w => rp j ((xw h h1 h2 p m w - -K') / η)) 1 M := by
  obtain ⟨K, K0, hK⟩ := T.xw_bl hp h0
  refine ⟨K / η, by positivity, fun m => ⟨fun w => rp_bd _ _, fun u w => (rp_lip _ _ _).trans ?_⟩⟩
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hη, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((hK m).lip u w) hη.le

theorem ramp_meas (hp : p < 1) (j : ℕ) (K' η : ℝ) : Measurable (Function.uncurry fun m w => rp j ((xw h h1 h2 p m w - -K') / η)) :=
  (rp_cont j).measurable.comp (((T.xw_meas hp).sub_const _).div_const _)

theorem ramp_lm (ch : Chan π h) (hp : p < 1) (h0 : 0 ≤ p) (j : ℕ) (K' η : ℝ) :
    (lm π h p fun m u => rp j ((xw h h1 h2 p m (rg h h1 p m u) - -K') / η)) = ∫ x, rp j ((x - -K') / η) ∂(tau π h h1 h2 p) := by
  have m := (rp_cont j).measurable
  rw [T.tau_int ch h0 hp.le (φ := fun x => rp j ((x - -K') / η)) (by fun_prop)]
  simp only [xw, T.ri_rg hp]

variable (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (L : ℝ) {b : ℝ} (hb : 0 < b)
include hl hu hb

/-- Averages of a ramp of the marks under the first marginal of the coupling. -/
theorem ramp_z (h0 : 0 ≤ p) (j : ℕ) (K' : ℝ) {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l,
    ∀ (Γ : Measure ((Sb S (Ed z.2.2.1) z.2.2.2 × (Fin z.2.2.2 → Ed z.2.2.1)) × (Fin z.2.2.2 → Ed z.2.2.1))) (α' : Measure (Sb S (Ed z.2.2.1) z.2.2.2)) (V : ℝ), Cpl Γ α' (Pz h1 h2 p ch L b z) V →
      Mb α' (fun a => |(∑ i, rp j ((xs h h1 h2 p a i - -K') / η)) / z.2.2.2 - ∫ x, rp j ((x - -K') / η) ∂(tau π h h1 h2 p)|) ε := by
  obtain ⟨M, M0, hM⟩ := T.ramp_bl hu.mem.2 h0 j K' hη
  have mr := T.ramp_meas hu.mem.2 j K' η
  filter_upwards [T.av_bl ch hl hu (L := L) hb hM mr zero_le_one M0 hε] with z hz Γ α' V H
  rw [T.ramp_lm ch hu.mem.2 h0 j K' η] at hz
  refine H.mb_par ?_ (fun a w => ?_) hz
  · have m1 := T.xs_meas (E := Ed z.2.2.1) (n := z.2.2.2) hu.mem.2
    have m2 := (rp_cont j).measurable
    have m3 (i : Fin z.2.2.2) : Measurable fun a : Sb S (Ed z.2.2.1) z.2.2.2 => rp j ((xs h h1 h2 p a i - -K') / η) := m2.comp (((measurable_pi_iff.mp m1 i).sub_const _).div_const _)
    exact (((Finset.measurable_fun_sum _ fun i _ => m3 i).div_const _).sub_const _).abs
  · have e : av (fun m w => rp j ((xw h h1 h2 p m w - -K') / η)) (Sp (a, w)).1 (Sp (a, w)).2 = (∑ i, rp j ((xs h h1 h2 p a i - -K') / η)) / z.2.2.2 := by
      rw [av]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [xs_Sp]
    rw [e]
end Smo
end Full
