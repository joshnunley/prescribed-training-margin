import Full.Cmp2
/-! Bound for the mean determinant of the data matrix by determinants of Gaussian matrices with independent weights. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

/-- Mark of a row in the determinant as a function of the margin along the auxiliary vector. -/
def xs (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (a : Sb S E n) (i : Fin n) : ℝ := xw h h1 h2 p (a.2.1 i).1 (‖a.1‖ * (a.2.1 i).2)

/-- Density of data and auxiliary vector with respect to the null law. -/
def D1 (h1 h2 : S → ℝ → ℝ) (p : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L b R : ℝ) (q : Dt S E n × E) : ℝ :=
  (dat ch E n t).ev ρ q.1 * Real.exp (yl b R (AA h1 h2 p ch ρ n t L q.1) (dm ch ρ n t q.1) q.2)

/-- Upper bound for its logarithm. -/
def g1' (h1 h2 : S → ℝ → ℝ) (p : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (L b R : ℝ) (q : Dt S E n × E) : ℝ :=
  Real.log ((dat ch E n t).ev ρ q.1) + (Ph b (AA h1 h2 p ch ρ n t L q.1) + -(Module.finrank ℝ E * Real.log R)) + 2⁻¹ * ‖q.2‖ ^ 2

theorem mar_inner (a : Sb S E n) (w : Fin n → E) (i : Fin n) : ⟪((Sp (a, w)).1.1 i).2, a.1⟫ = ‖a.1‖ * (a.2.1 i).2 := by
  by_cases hx : a.1 = 0
  · rw [hx]; simp
  · have := rwz_inner (dr_norm hx) (a.2.1 i).2 (w i)
    calc _ = ⟪rwz (dr a.1) (a.2.1 i).2 (w i), ‖a.1‖ • dr a.1⟫ := by rw [norm_dr]; rfl
      _ = _ := by rw [real_inner_smul_right, this]

theorem xs_Sp (a : Sb S E n) (w : Fin n → E) (i : Fin n) : xw h h1 h2 p ((Sp (a, w)).1.1 i).1 ⟪((Sp (a, w)).1.1 i).2, (Sp (a, w)).2⟫ = xs h h1 h2 p a i := by
  have := mar_inner a w i
  rw [xs, ← this]; rfl

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem xs_meas (hp : p < 1) : Measurable fun a : Sb S E n => xs h h1 h2 p a := by
  refine measurable_pi_lambda _ fun i => ?_
  exact (T.xw_meas hp).comp (by fun_prop : Measurable fun a : Sb S E n => ((a.2.1 i).1, ‖a.1‖ * (a.2.1 i).2))

variable (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (L : ℝ) {b R : ℝ} (hb : 0 < b) (hR : 0 < R)
include hρ hp

theorem D1_meas : Measurable (D1 h1 h2 p ch ρ n t L b R) := by
  have := hρ.prob
  exact (((dat ch E n t).ev_meas ρ).comp measurable_fst).mul (Real.measurable_exp.comp (T.yl_jm ch hρ hp L))

theorem AA_meas (b : ℝ) : Measurable fun ω : Dt S E n => Ph b (AA h1 h2 p ch ρ n t L ω) := by
  have m1 := T.mks_meas (n := n) (t := t) ch hρ hp
  have m2 := Measurable.comp (g := fun q : (Fin n → ℝ) × (Fin n → E) => Ph b (Om L q.1 q.2)) (Ph_meas b L) m1
  exact m2

include hb hR
theorem axk_lint (ω : Dt S E n) {F : E → ℝ≥0∞} (mF : Measurable F) : ∫⁻ y, F y ∂(axk h1 h2 p ch ρ n t L b R ω) =
    ∫⁻ y, ENNReal.ofReal (Real.exp (yl b R (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) y)) * F y ∂(stdGaussian E) := by
  have m2 := T.yl_jm (n := n) (t := t) (b := b) (R := R) ch hρ hp L
  have m5 : Measurable fun y => ENNReal.ofReal (Real.exp (yl b R (AA h1 h2 p ch ρ n t L ω) (dm ch ρ n t ω) y)) :=
    (Real.measurable_exp.comp (m2.comp measurable_prodMk_left)).ennreal_ofReal
  rw [T.axk_apply ch hρ hp L, lintegral_withDensity_eq_lintegral_mul _ m5 mF]; rfl

theorem P1_lint {F : Dt S E n × E → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(P1 h1 h2 p ch ρ n t L b R) =
    ∫⁻ ω, ENNReal.ofReal ((dat ch E n t).ev ρ ω) * ∫⁻ y, F (ω, y) ∂(axk h1 h2 p ch ρ n t L b R ω) ∂(nullLaw π E n) := by
  have := hρ.prob
  have := T.axk_prob (n := n) (t := t) ch hρ hp L hb hR
  have := dl_prob ch n t hρ
  have m3 : Measurable fun ω => ∫⁻ y, F (ω, y) ∂(axk h1 h2 p ch ρ n t L b R ω) := mF.lintegral_kernel_prod_right'
  rw [P1, Measure.lintegral_compProd mF]
  exact (dat ch E n t).law_lint m3

theorem P1_eq : P1 h1 h2 p ch ρ n t L b R = ((nullLaw π E n).prod (stdGaussian E)).withDensity fun q => ENNReal.ofReal (D1 h1 h2 p ch ρ n t L b R q) := by
  have := ch.prob
  have : IsProbabilityMeasure (nullLaw π E n) := by unfold nullLaw; infer_instance
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have mD := (T.D1_meas (n := n) (t := t) (b := b) (R := R) ch hρ hp L).ennreal_ofReal
  have m6 : Measurable fun q => ENNReal.ofReal (D1 h1 h2 p ch ρ n t L b R q) * F q := mD.mul mF
  rw [T.P1_lint ch hρ hp L hb hR mF, lintegral_withDensity_eq_lintegral_mul _ mD mF]
  refine Eq.trans ?_ (lintegral_prod _ m6.aemeasurable).symm
  refine lintegral_congr fun ω => ?_
  have m4 : Measurable fun y => F (ω, y) := mF.comp measurable_prodMk_left
  rw [T.axk_lint ch hρ hp L hb hR ω m4, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [D1, ENNReal.ofReal_mul ((dat ch E n t).ev_nn ρ ω), mul_assoc]

theorem g1_mb {I Q : ℝ} (hI : (dat ch E n t).inf ρ ≤ I) (hQ : Mb (dl ch ρ n t) (fun ω => Ph b (AA h1 h2 p ch ρ n t L ω)) Q) :
    Mb (P1 h1 h2 p ch ρ n t L b R) (g1' h1 h2 p ch ρ n t L b R) (I + (Q + -(Module.finrank ℝ E * Real.log R)) + 2⁻¹ * (1 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E)) := by
  have := dl_prob ch n t hρ
  have a1 : Mb (dl ch ρ n t) (fun ω => Real.log ((dat ch E n t).ev ρ ω)) I := ((dat ch E n t).log_mb hρ).le hI
  have a2 := T.P1_fst ch hρ hp L hb hR (a1.add (hQ.add (Mb.const (-(Module.finrank ℝ E * Real.log R)))))
  have a3 : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖q.2‖ ^ 2) (1 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) := by
    refine T.P1_comp ch hρ hp L hb hR (by fun_prop) (fun q => sq_nonneg _) (Mb.const _) fun ω => ((T.axk_mom ch hρ hp L hb hR ω).nsq).le ?_
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (dm_norm ch n t hρ ω)
    linarith
  exact a2.add (a3.cmul (a := 2⁻¹) (by norm_num))

omit hR in
theorem D1_log (q : Dt S E n × E) (hq : 0 < D1 h1 h2 p ch ρ n t L b R q) : Real.log (D1 h1 h2 p ch ρ n t L b R q) ≤ g1' h1 h2 p ch ρ n t L b R q := by
  have e0 : 0 < (dat ch E n t).ev ρ q.1 := by
    rcases ((dat ch E n t).ev_nn ρ q.1).eq_or_lt with h0 | h0
    · rw [D1, ← h0, zero_mul] at hq; exact absurd hq (lt_irrefl _)
    · exact h0
  rw [D1, Real.log_mul e0.ne' (Real.exp_pos _).ne', Real.log_exp, g1', yl]
  have : 0 ≤ qf b (AA h1 h2 p ch ρ n t L q.1) (q.2 - dm ch ρ n t q.1) / (2 * R ^ 2) := by
    refine div_nonneg ?_ (by positivity)
    unfold qf; positivity
  linarith

/-- **Coupling of the data with an independent Gaussian matrix.** -/
theorem cpl_P1 [Nontrivial E] {I Q V : ℝ} (hI : (dat ch E n t).inf ρ ≤ I) (hQ : Mb (dl ch ρ n t) (fun ω => Ph b (AA h1 h2 p ch ρ n t L ω)) Q)
    (hV : I + (Q + -(Module.finrank ℝ E * Real.log R)) + 2⁻¹ * (1 + R ^ 2 * (b⁻¹) ^ 2 * Module.finrank ℝ E) ≤ V) (V0 : 0 ≤ V) :
    ∃ (Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))) (α' : Measure (Sb S E n)), Cpl Γ α' (P1 h1 h2 p ch ρ n t L b R) (3 * V + 1) := by
  have := ch.prob
  have := T.P1_prob (n := n) (t := t) ch hρ hp L hb hR
  exact cpl_ex (T.D1_meas ch hρ hp L) (fun q => mul_nonneg ((dat ch E n t).ev_nn ρ _) (Real.exp_pos _).le) (T.P1_eq ch hρ hp L hb hR) (T.D1_log ch hρ hp L hb) V0 ((T.g1_mb ch hρ hp L hb hR hI hQ).le hV)

end Smo
end Full
