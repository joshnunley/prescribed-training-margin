import Full.Null
/-! The determinant on a likely event. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Weight of a row with mark `x`. -/
def tv (x : ℝ) : ℝ := x / (1 + x)

theorem tv_meas : Measurable tv := by unfold tv; fun_prop

theorem tv_abs {a K x : ℝ} (ha : 0 < a) (h1 : a ≤ 1 + x) (h2 : |x| ≤ K) : |tv x| ≤ K / a := by
  rw [tv, abs_div, abs_of_pos (ha.trans_le h1)]
  exact div_le_div₀ ((abs_nonneg _).trans h2) h2 ha h1

/-- The conclusion for one list of marks and one matrix. -/
theorem det_ev [Nontrivial E] {s : Fin n → ℝ} {x : Fin n → E} {a K C0 η b ρ L c δ : ℝ} (hn : 0 < n) (hc : 0 < c) (a0 : 0 < a)
    (h1 : ∀ i, a ≤ 1 + s i) (h2 : ∀ i, |s i| ≤ K) (hx : ‖rm x‖ ^ 2 ≤ C0 * n)
    (hEV : ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + s i)) / 2))) ≤ EV (fun i => tv (s i)) x)
    (hW : Wt b (fun i => tv (s i)) x ≤ ENNReal.ofReal (Real.exp (ρ * n)))
    (b0 : 0 < b) (b1 : b ≤ 1 / 2) (bK : b * K ≤ 1 / 2) (hb : 2 * v4 ≤ (b ^ 2) ^ 2 * Module.finrank ℝ E)
    (δ0 : 0 < δ) (δ1 : δ < 1) (hδ : 2 * v4 ≤ δ ^ 2 * Module.finrank ℝ E)
    (st : ρ * n < -(η * n) + b / 2 * (n * (L + c / 2) - Module.finrank ℝ E - ∑ i, s i) -
      b ^ 2 * (n * (K + 2 * K ^ 2) + 2 * (K / a * (C0 * n)) + Module.finrank ℝ E) - Real.log (32 / b ^ 2)) :
    Ph c (Om L (fun i => tv (s i)) x) ≤ -(Module.finrank ℝ E * Real.log (n / Module.finrank ℝ E)) - Module.finrank ℝ E + n * L + 2 * n * c +
      2 * (η * n - (∑ i, Real.log (1 + s i)) / 2) + 2 * Real.log 2 +
      δ * (Module.finrank ℝ E + n * (|L| + 2 * c) + K / a * (C0 * n)) := by
  set t : Fin n → ℝ := fun i => tv (s i) with ht
  have K0 : 0 ≤ K := (abs_nonneg _).trans (h2 ⟨0, hn⟩)
  have hM (v : E) : |qs' t x v| ≤ K / a * (C0 * n) * ‖v‖ ^ 2 := by
    rw [qs']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e1 : ∀ i, |t i * ⟪x i, v⟫ ^ 2| ≤ K / a * ⟪x i, v⟫ ^ 2 := fun i => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪x i, v⟫)]
      exact mul_le_mul_of_nonneg_right (tv_abs a0 (h1 i) (h2 i)) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((rm_sum x v).trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))) (by positivity)
  refine det_up hn hc hM δ0 δ1 hδ ?_ hEV
  by_contra hneg
  have := neg_low (L := L) (c := c) (s := s) hn hM b0 b1 hb (fun i => by linarith [h1 i]) (fun i => rfl) h2 bK hneg hEV
  have h3 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp (this.trans hW)
  have h4 := Real.exp_le_exp.mp h3
  linarith

/-- Marks and rows of the null law. -/
def sx (ω : Dt ℝ E n) : (Fin n → ℝ) × (Fin n → E) := (fun i => (ω.1 i).1, fun i => (ω.1 i).2)

theorem sx_mp {τ : Measure ℝ} [IsProbabilityMeasure τ] : MeasurePreserving (sx (E := E) (n := n)) (nullLaw τ E n)
    ((Measure.pi fun _ : Fin n => τ).prod (Measure.pi fun _ : Fin n => stdGaussian E)) :=
  (measurePreserving_arrowProdEquivProdArrow ℝ E (Fin n) (fun _ => τ) (fun _ => stdGaussian E)).comp measurePreserving_fst

theorem EV_meas [Nontrivial E] : Measurable fun q : (Fin n → ℝ) × (Fin n → E) => EV (fun i => tv (q.1 i)) q.2 := by
  have := (sphU_sph (E := E)).prob
  have := tv_meas
  have m : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × E => ENNReal.ofReal (Real.exp (qs' (fun i => tv (q.1.1 i)) q.1.2 q.2 / 2)) := by
    unfold qs'; fun_prop
  have := m.lintegral_prod_right' (ν := sphU E)
  exact this

theorem Wt_meas {b : ℝ} : Measurable fun q : (Fin n → ℝ) × (Fin n → E) => Wt b (fun i => tv (q.1 i)) q.2 := by
  have := tv_meas
  have m : Measurable fun q : ((Fin n → ℝ) × (Fin n → E)) × E => ENNReal.ofReal (Real.exp ((∑ i, Real.log (1 - ‖q.2‖ ^ 2 / Module.finrank ℝ E * tv (q.1.1 i))) / 2 +
      qs' (fun i => tv (q.1.1 i)) q.1.2 q.2 / (2 * Module.finrank ℝ E))) := by
    unfold qs'; fun_prop
  have := m.lintegral_prod_right' (ν := (stdGaussian E).restrict (Sh1 E b))
  exact this

/-- The likelihood in terms of the spherical integral. -/
theorem ev_EV {τ : Measure ℝ} (ch : Chan τ qh) (ω : Dt ℝ E n) (h : ∀ i, -1 < (sx ω).1 i) :
    ENNReal.ofReal ((dat ch E n 0).ev (sphU E) ω) ≤ ENNReal.ofReal (Real.exp (-((∑ i, Real.log (1 + (sx ω).1 i)) / 2))) * EV (fun i => tv ((sx ω).1 i)) (sx ω).2 := by
  have e (v : E) : (dat ch E n 0).L ω v = Real.exp (-((∑ i, Real.log (1 + (sx ω).1 i)) / 2)) * Real.exp (qs' (fun i => tv ((sx ω).1 i)) (sx ω).2 v / 2) := by
    rw [dat_L]
    have e1 : en ((0 : ℝ≥0) : ℝ) (√((0 : ℝ≥0) : ℝ) • ω.2) v = 0 := by simp [en]
    rw [e1, Real.exp_zero, mul_one, ← Real.exp_add, Finset.sum_div, qs', Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have p : 0 < 1 + (ω.1 i).1 := by have := h i; simp only [sx] at this; linarith
    simp only [qh, wd, sx, tv]
    rw [Real.log_sqrt p.le, Real.sq_sqrt p.le]
    congr 1; field_simp; ring
  have h1 : (dat ch E n 0).ev (sphU E) ω = ∫ v, (dat ch E n 0).L ω v ∂(sphU E) := rfl
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun v => (dat ch E n 0).nn ω v) ((dat ch E n 0).meas_right ω).aestronglyMeasurable]
  refine ENNReal.ofReal_toReal_le.trans (le_of_eq ?_)
  have m : Measurable fun v : E => ENNReal.ofReal (Real.exp (qs' (fun i => tv ((sx ω).1 i)) (sx ω).2 v / 2)) := (((qs'_cont _ _).div_const 2).rexp).measurable.ennreal_ofReal
  rw [EV, ← lintegral_const_mul _ m]
  refine lintegral_congr fun v => ?_
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]

end Full
