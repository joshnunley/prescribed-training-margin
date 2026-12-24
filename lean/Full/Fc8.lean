import Full.Fc7
/-! **The learned score rule**: the variance estimate, the mixture fit, the fitted score at the data and the average of its derivative. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {m n : ℕ} {q x : ℝ} {w : Fin (2 * m ^ 2 + 1) → ℝ}

/-- The grid parameter `⌈n^(1/4)⌉`. -/
def gmn (n : ℕ) : ℕ := ⌈(n:ℝ) ^ (1 / 4 : ℝ)⌉₊
/-- Clipping to `[1/n, 1]`. -/
def clq (n : ℕ) (q : ℝ) : ℝ := max (1 / n) (min q 1)

/-- The mixture with weights `w` and variance `q`, without normalization, and its two derivatives. -/
def fs0 (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (q x : ℝ) : ℝ := ∑ k, w k * gex q (x - gpt m k)
def fs1 (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (q x : ℝ) : ℝ := ∑ k, w k * (-((x - gpt m k) / q) * gex q (x - gpt m k))
def fs2 (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (q x : ℝ) : ℝ := ∑ k, w k * ((((x - gpt m k) / q) ^ 2 - 1 / q) * gex q (x - gpt m k))
/-- **The fitted score** `x + (log ρ)'(x)` and its derivative. -/
def fsv (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (q x : ℝ) : ℝ := x + fs1 m w q x / fs0 m w q x
def fsg (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (q x : ℝ) : ℝ := 1 + (fs2 m w q x / fs0 m w q x - (fs1 m w q x / fs0 m w q x) ^ 2)

theorem fsv_eq (w0 : ∀ k, 0 ≤ w k) (q x : ℝ) : fsv m w q x = msc (mixw m w) q x ∧ fsg m w q x = msd (mixw m w) q x := by
  have e0 : zm0 (mixw m w) q x = fs0 m w q x := mixw_int w0 _
  have e1 : zm1 (mixw m w) q x = fs1 m w q x := mixw_int w0 _
  have e2 : zm2 (mixw m w) q x = fs2 m w q x := mixw_int w0 _
  rw [msc, msd, e0, e1, e2]; exact ⟨rfl, rfl⟩

/-- The variance estimate `d ‖b‖² / (n² D²)`, clipped. -/
def qhx (k : ℕ × ℕ) (a : Ed k.2 × ℝ × Ed k.2) : ℝ := clq k.2 ((k.1:ℝ) / k.2 * (‖a.1‖ ^ 2 / k.2) / a.2.1 ^ 2)
/-- The fitted weights after `m³` steps. -/
def whx (k : ℕ × ℕ) (a : Ed k.2 × ℝ × Ed k.2) : Fin (2 * gmn k.2 ^ 2 + 1) → ℝ := fww (gmn k.2) (qhx k a) (fun i => a.2.2 i) (gmn k.2 ^ 3)

/-- **The rule** that turns the old scores, the norm `D` and the new values into new scores and the average of the derivative. -/
def Smx (k : ℕ × ℕ) (a : Ed k.2 × ℝ × Ed k.2) : Ed k.2 × ℝ :=
  (cvc fun j => fsv (gmn k.2) (whx k a) (qhx k a) (a.2.2 j), (∑ j, fsg (gmn k.2) (whx k a) (qhx k a) (a.2.2 j)) / k.2)

theorem fs_meas (m : ℕ) : (Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => fsv m p.1 p.2.1 p.2.2) ∧ Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => fsg m p.1 p.2.1 p.2.2 := by
  have g (k : Fin (2 * m ^ 2 + 1)) : Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => gex p.2.1 (p.2.2 - gpt m k) := by unfold gex; fun_prop
  have m0 : Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => fs0 m p.1 p.2.1 p.2.2 := Finset.measurable_fun_sum _ fun k _ => by have := g k; fun_prop
  have m1 : Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => fs1 m p.1 p.2.1 p.2.2 := Finset.measurable_fun_sum _ fun k _ => by have := g k; fun_prop
  have m2 : Measurable fun p : (Fin (2 * m ^ 2 + 1) → ℝ) × ℝ × ℝ => fs2 m p.1 p.2.1 p.2.2 := Finset.measurable_fun_sum _ fun k _ => by have := g k; fun_prop
  unfold fsv fsg
  exact ⟨by fun_prop, by fun_prop⟩

theorem fww_meas (m n j : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => fww m p.1 p.2 j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have kg : Measurable fun p : ℝ × ℝ => kgu p.1 p.2 := by unfold kgu gex; fun_prop
    have wk (k : Fin (2 * m ^ 2 + 1)) : Measurable fun p : ℝ × (Fin n → ℝ) => fww m p.1 p.2 j k := (measurable_pi_apply k).comp ih
    have mg : Measurable fun p : ℝ × (Fin n → ℝ) => grd m p.1 p.2 (fww m p.1 p.2 j) := measurable_pi_iff.mpr fun k => by
      unfold grd
      refine (Finset.measurable_fun_sum _ fun l _ => (wk l).mul (kg.comp (by fun_prop : Measurable fun p : ℝ × (Fin n → ℝ) => (2 * p.1 + 2, gpt m l - gpt m k)))).sub ?_
      exact (Finset.measurable_fun_sum _ fun i _ => kg.comp (by fun_prop : Measurable fun p : ℝ × (Fin n → ℝ) => (p.1 + 2, p.2 i - gpt m k))).div_const _
    refine measurable_pi_iff.mpr fun k => ?_
    unfold fww
    refine ((wk k).const_mul _).add (Measurable.const_mul ?_ _)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_eq_fun measurable_const (amn_meas.comp mg)

theorem Smx_meas (k : ℕ × ℕ) : Measurable (Smx k) := by
  have mq : Measurable (qhx k) := by unfold qhx clq; fun_prop
  have mw : Measurable (whx k) := (fww_meas _ _ _).comp (mq.prodMk (measurable_pi_iff.mpr fun i => by fun_prop))
  obtain ⟨h1, h2⟩ := fs_meas (gmn k.2)
  have y (j : Fin k.2) : Measurable fun a : Ed k.2 × ℝ × Ed k.2 => (whx k a, qhx k a, a.2.2 j) := mw.prodMk (mq.prodMk (by fun_prop))
  refine Measurable.prodMk (cvc_meas.comp (measurable_pi_iff.mpr fun j => h1.comp (y j))) ?_
  exact (Finset.measurable_fun_sum _ fun j _ => h2.comp (y j)).div_const _
end Full
