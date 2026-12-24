import Full.Tau3
import Full.Spl
/-! Joint law of the data and the auxiliary vector. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

/-- Mark of a row in the determinant, as a function of the fitted value. -/
def xw (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (m : S) (w : ℝ) : ℝ := (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w)

variable (h1 h2 p) in
/-- The curvature matrix at the posterior mean. -/
def AA (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L : ℝ) (ω : Dt S E n) : E →L[ℝ] E :=
  Om L (fun i => tv (mw ch ρ n t (xw h h1 h2 p) i ω)) fun i => (ω.1 i).2

variable (h1 h2 p) in
/-- Law of the auxiliary vector given the data. -/
def axk (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L b R : ℝ) : Kernel (Dt S E n) E :=
  (Kernel.const _ (stdGaussian E)).withDensity fun ω y => ENNReal.ofReal (Real.exp (yl b R (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) y))

variable (h1 h2 p) in
/-- Joint law of the data and the auxiliary vector. -/
def P1 (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L b R : ℝ) : Measure (Dt S E n × E) := dl ch ρ n t ⊗ₘ axk h1 h2 p ch ρ n t L b R

/-- Difference between the auxiliary vector and the posterior mean. -/
def dl' (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (q : Dt S E n × E) : E := q.2 - dm ch ρ n t q.1

theorem dl'_meas (ch : Chan π h) (hρ : Sph ρ) : Measurable (dl' ch ρ n t) := measurable_snd.sub ((dm_meas ch n t hρ).comp measurable_fst)

/-- Moments of the auxiliary vector. -/
structure Axm (A : E →L[ℝ] E) (μ : E) (b R : ℝ) (κ : Measure E) : Prop where
  prob : IsProbabilityMeasure κ
  dist : Mb κ (fun y => ‖y - μ‖ ^ 2) (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E)
  img : Mb κ (fun y => ‖A (y - μ)‖ ^ 2) (R ^ 2 * Module.finrank ℝ E)
  four : ∀ u, Mb κ (fun y => ⟪u, y - μ⟫ ^ 4) (R ^ 4 * (b⁻¹ * ‖u‖) ^ 4 * m4)
  nsq : Mb κ (fun y => ‖y‖ ^ 2) (‖μ‖ ^ 2 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E)
  ent : Mb κ (yl b R A μ) (Ph b A - Module.finrank ℝ E * Real.log R + (‖μ‖ ^ 2 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) / 2 - Module.finrank ℝ E / 2)

theorem axm {b R : ℝ} (hb : 0 < b) (hR : 0 < R) {A : E →L[ℝ] E} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (μ : E) {κ : Measure E}
    (hκ : κ = (stdGaussian E).withDensity fun y => ENNReal.ofReal (Real.exp (yl b R A μ y))) : Axm A μ b R κ := by
  obtain ⟨a1, a2, a3, -, -, a4, a5, -, a6⟩ := yl_mom hb hR hA μ hκ
  exact ⟨a1, a2, a3, a4, ⟨a5, a6⟩, yl_ent hb hR hA μ hκ⟩

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem xw_meas (hp : p < 1) : Measurable (Function.uncurry (xw h h1 h2 p)) :=
  ((T.sc1_meas p).comp (measurable_fst.prodMk (T.ri_meas hp))).const_mul _

theorem xw_bl (hp : p < 1) (h0 : 0 ≤ p) : ∃ K, 0 < K ∧ ∀ m, BL (xw h h1 h2 p m) K K := by
  by_cases hS : Nonempty S
  swap
  · exact ⟨1, one_pos, fun m => (hS ⟨m⟩).elim⟩
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  have r0 := T.ratio_pos
  have a0 : 0 ≤ C / c := by rw [← inv_div]; exact (inv_pos.mpr r0).le
  refine ⟨K + K * (C / c) + 1, by positivity, fun m => ⟨fun w => ?_, fun u w => ?_⟩⟩
  · rw [xw, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    have := (hK p m).2.bd (ri h h1 p m w)
    nlinarith [abs_nonneg (sc1 h h1 h2 p m (ri h h1 p m w)), mul_nonneg K0 a0]
  · have := ((hK p m).2.lip (ri h h1 p m u) (ri h h1 p m w)).trans (mul_le_mul_of_nonneg_left (T.ri_lip hp m u w) K0)
    rw [xw, xw, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    calc _ ≤ 1 * |sc1 h h1 h2 p m (ri h h1 p m u) - sc1 h h1 h2 p m (ri h h1 p m w)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ K * (C / c) * |u - w| := by rw [one_mul]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem xw_low (hp : p < 1) (m : S) (w : ℝ) : c / C ≤ 1 + xw h h1 h2 p m w := T.rg_slope hp m _

theorem xw_tv (m : S) (w : ℝ) : tv (xw h h1 h2 p m w) = (1 - p) * ks1 h h1 h2 p m w := by
  rw [tv, xw, ks1, div_eq_mul_inv, mul_assoc]

variable (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (L : ℝ) {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
include hρ hp

theorem mks_meas : Measurable fun ω : Dt S E n => (fun i => tv (mw ch ρ n t (xw h h1 h2 p) i ω), fun i => (ω.1 i).2) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun i => tv_meas.comp (mw_meas ch n t hρ (T.xw_meas hp) i)) (by fun_prop)

theorem yl_jm : Measurable fun q : Dt S E n × E => yl b R (AA h1 h2 p ch ρ n t L q.1) (dm ch ρ n t q.1) q.2 := by
  have m1 : Measurable fun q : Dt S E n × E => (((fun i => tv (mw ch ρ n t (xw h h1 h2 p) i q.1), fun i => (q.1.1 i).2), (dm ch ρ n t q.1, q.2)) : ((Fin n → ℝ) × (Fin n → E)) × (E × E)) :=
    ((T.mks_meas ch hρ hp).comp measurable_fst).prodMk (((dm_meas ch n t hρ).comp measurable_fst).prodMk measurable_snd)
  have m2 := Measurable.comp (g := fun q : ((Fin n → ℝ) × (Fin n → E)) × (E × E) => yl b R (Om L q.1.1 q.1.2) q.2.1 q.2.2) (yl_meas b R L) m1
  exact m2

theorem axk_apply (ω : Dt S E n) : axk h1 h2 p ch ρ n t L b R ω = (stdGaussian E).withDensity fun y => ENNReal.ofReal (Real.exp (yl b R (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) y)) := by
  have m : Measurable (Function.uncurry fun (ω : Dt S E n) (y : E) => ENNReal.ofReal (Real.exp (yl b R (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) y))) :=
    (Real.measurable_exp.comp (T.yl_jm ch hρ hp L)).ennreal_ofReal
  rw [axk, Kernel.withDensity_apply _ m, Kernel.const_apply]

include hb hR
theorem axk_mom (ω : Dt S E n) : Axm (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) b R (axk h1 h2 p ch ρ n t L b R ω) := axm hb hR (Om_symm L (fun i => tv (mw ch ρ n t (xw h h1 h2 p) i ω)) fun i => (ω.1 i).2) (dm ch ρ n t ω) (T.axk_apply ch hρ hp L (b := b) (R := R) ω)

theorem axk_prob : IsMarkovKernel (axk h1 h2 p ch ρ n t L b R) := ⟨fun ω => (T.axk_mom ch hρ hp L hb hR ω).prob⟩

theorem P1_prob : IsProbabilityMeasure (P1 h1 h2 p ch ρ n t L b R) := by
  have := T.axk_prob (n := n) (t := t) ch hρ hp L hb hR
  have := dl_prob ch n t hρ
  unfold P1; infer_instance

/-- Means of functions of the data. -/
theorem P1_fst {F : Dt S E n → ℝ} {B : ℝ} (hF : Mb (dl ch ρ n t) F B) : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => F q.1) B := by
  have := T.axk_prob (n := n) (t := t) ch hρ hp L hb hR
  have := dl_prob ch n t hρ
  exact hF.map measurable_fst (Measure.fst_compProd _ _)

theorem P1_comp {F : Dt S E n × E → ℝ} (mF : Measurable F) (h0 : ∀ q, 0 ≤ F q) {β : Dt S E n → ℝ} {B : ℝ} (hβ : Mb (dl ch ρ n t) β B)
    (hF : ∀ ω, Mb (axk h1 h2 p ch ρ n t L b R ω) (fun x => F (ω, x)) (β ω)) : Mb (P1 h1 h2 p ch ρ n t L b R) F B := by
  have := T.axk_prob (n := n) (t := t) ch hρ hp L hb hR
  have := dl_prob ch n t hρ
  exact Mb.comp mF h0 hβ (Eventually.of_forall hF)

/-- Mean square distance of the auxiliary vector from the posterior mean. -/
theorem P1_dl : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖dl' ch ρ n t q‖ ^ 2) (R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) := by
  have := dl_prob ch n t hρ
  exact T.P1_comp ch hρ hp L hb hR ((dl'_meas ch hρ).norm.pow_const 2) (fun q => sq_nonneg _) (Mb.const _) fun ω => (T.axk_mom ch hρ hp L hb hR ω).dist

theorem P1_Adl : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖AA h1 h2 p ch ρ n t L q.1 (dl' ch ρ n t q)‖ ^ 2) (R ^ 2 * Module.finrank ℝ E) := by
  have := dl_prob ch n t hρ
  refine T.P1_comp ch hρ hp L hb hR ?_ (fun q => sq_nonneg _) (Mb.const _) fun ω => (T.axk_mom ch hρ hp L hb hR ω).img
  have m : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × E => Om L q.1.1 q.1.2 q.2 := by
    refine Continuous.measurable ?_
    simp only [Om_apply]; fun_prop
  exact (m.comp (((T.mks_meas ch hρ hp).comp measurable_fst).prodMk (dl'_meas ch hρ))).norm.pow_const 2

/-- Fourth moments along the rows. -/
theorem P1_four {M : ℝ} (hM : Mb (dl ch ρ n t) (fun ω => ‖dx ω‖ ^ 6) M) :
    Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖dx q.1‖ ^ 2 * ∑ i, ⟪(q.1.1 i).2, dl' ch ρ n t q⟫ ^ 4) (R ^ 4 * (b⁻¹) ^ 4 * m4 * Module.finrank ℝ E * M) := by
  have m1 := dl'_meas (n := n) (t := t) ch hρ
  have mx := dx_meas (S := S) (E := E) (n := n)
  refine T.P1_comp ch hρ hp L hb hR ?_ (fun q => by positivity) (hM.cmul (a := R ^ 4 * (b⁻¹) ^ 4 * m4 * Module.finrank ℝ E) (by have := m4_nn; positivity)) fun ω => ?_
  · exact ((mx.comp measurable_fst).pow_const 2).mul (Finset.measurable_fun_sum _ fun i _ => (Measurable.inner (by fun_prop) m1).pow_const 4)
  · have hm := T.axk_mom (t := t) ch hρ hp L hb hR ω
    refine ((Mb.sum fun i (_ : i ∈ Finset.univ) => hm.four (ω.1 i).2).cmul (sq_nonneg ‖dx ω‖)).le ?_
    have row (i : Fin n) : ‖(ω.1 i).2‖ ^ 2 ≤ ‖dx ω‖ ^ 2 := by
      by_cases hi : (ω.1 i).2 = 0
      · rw [hi, norm_zero, zero_pow two_ne_zero]; positivity
      · have h3 := rm_sum (fun i => (ω.1 i).2) (ω.1 i).2
        have h4 := Finset.single_le_sum (f := fun j => ⟪(ω.1 j).2, (ω.1 i).2⟫ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have h5 := h4.trans h3
        simp only [real_inner_self_eq_norm_sq] at h5
        have h6 : 0 < ‖(ω.1 i).2‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
        rw [sq (‖(ω.1 i).2‖ ^ 2)] at h5
        exact le_of_mul_le_mul_right h5 h6
    have h7 : ∑ i, ‖(ω.1 i).2‖ ^ 4 ≤ Module.finrank ℝ E * ‖dx ω‖ ^ 4 := by
      calc ∑ i, ‖(ω.1 i).2‖ ^ 4 ≤ ∑ i, ‖dx ω‖ ^ 2 * ‖(ω.1 i).2‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            have := mul_le_mul_of_nonneg_right (row i) (sq_nonneg ‖(ω.1 i).2‖); nlinarith
        _ ≤ ‖dx ω‖ ^ 2 * (Module.finrank ℝ E * ‖dx ω‖ ^ 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (rows_sq _) (sq_nonneg _)
        _ = _ := by ring
    have e : ∑ i, R ^ 4 * (b⁻¹ * ‖(ω.1 i).2‖) ^ 4 * m4 = R ^ 4 * (b⁻¹) ^ 4 * m4 * ∑ i, ‖(ω.1 i).2‖ ^ 4 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    have := m4_nn
    calc _ ≤ ‖dx ω‖ ^ 2 * (R ^ 4 * (b⁻¹) ^ 4 * m4 * (Module.finrank ℝ E * ‖dx ω‖ ^ 4)) := by gcongr
      _ = _ := by ring

end Smo
end Full
