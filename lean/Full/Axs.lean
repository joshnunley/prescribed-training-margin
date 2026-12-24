import Full.Mst
/-! **Comparison of the posterior means of two channels with a common part.** Both samples are built on one space; rows on which the two channels
disagree are replaced by rows without information, and this third sample is a coarser version of both. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {f1 f2 f3 : S → ℝ → ℝ} {θ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E}

/-- Mark, flag and margin. -/
def sel (a : Bool) (p1 p2 : S × ℝ) : (S × Bool) × ℝ := if a = true then ((p1.1, true), p1.2) else ((p2.1, false), p2.2)

theorem sel_meas : Measurable fun q : Bool × ((S × ℝ) × (S × ℝ)) => sel q.1 q.2.1 q.2.2 := by
  unfold sel
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

theorem mark_lint (ch : Chan π f1) {F : S × ℝ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ p, F p ∂(markLaw π f1) = ∫⁻ p : S × ℝ, ENNReal.ofReal (f1 p.1 p.2) * F p ∂(π.prod g1) := by
  have m1 : Measurable fun p : S × ℝ => ENNReal.ofReal (f1 p.1 p.2) := ch.meas.ennreal_ofReal
  rw [markLaw, lintegral_withDensity_eq_lintegral_mul _ m1 mF]; rfl

theorem rt_lint (ch : Chan π f1) (v : E) {F : S × E → ℝ≥0∞} (mF : Measurable F) : ∫⁻ p, F p ∂(rt ch v) = ∫⁻ p : S × E, ENNReal.ofReal (f1 p.1 ⟪p.2, v⟫) * F p ∂(π.prod (stdGaussian E)) := by
  have m1 : Measurable fun p : S × E => ENNReal.ofReal (f1 p.1 ⟪p.2, v⟫) := ((rw1 E ch).meas_left v).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul _ m1 mF

/-- Law of mark, flag and margin. -/
theorem fg_mark (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {F : (S × Bool) × ℝ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ q, F q ∂(markLaw (π.prod (bm θ)) (fg f1 f2)) = ∫⁻ a, ∫⁻ p1, ∫⁻ p2, F (sel a p1 p2) ∂(markLaw π f2) ∂(markLaw π f1) ∂(bm θ) := by
  have := c1.prob
  have := mark_prob c1
  have := mark_prob c2
  have c := fg_chan c1 c2 h0 h1
  have m1 : Measurable fun q : (S × Bool) × ℝ => ENNReal.ofReal (fg f1 f2 q.1 q.2) * F q := c.meas.ennreal_ofReal.mul mF
  rw [mark_lint c mF, fg_lint m1, bm_lint]
  have m2 (a : Bool) : Measurable fun p : S × ℝ => F ((p.1, a), p.2) := mF.comp (by fun_prop)
  simp only [sel, fg, ite_true, Bool.false_eq_true, ite_false, lintegral_const, measure_univ, mul_one]
  rw [mark_lint c1 (m2 true), mark_lint c2 (m2 false)]

/-- Space for one row: flag, common part, the two different parts, a row without information, and noise. -/
abbrev Yb (S E : Type) := Bool × ((S × ℝ) × (((S × ℝ) × (S × ℝ)) × ((S × E) × E)))
/-- Law on the space for one row. -/
def Yl (π : Measure S) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (θ : ℝ) (f1 f2 f3 : S → ℝ → ℝ) : Measure (Yb S E) :=
  (bm θ).prod ((markLaw π f1).prod (((markLaw π f2).prod (markLaw π f3)).prod ((π.prod (stdGaussian E)).prod (stdGaussian E))))

theorem yl_prob (c1 : Chan π f1) (c2 : Chan π f2) (c3 : Chan π f3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : IsProbabilityMeasure (Yl π E θ f1 f2 f3) := by
  have := c1.prob
  have := mark_prob c1
  have := mark_prob c2
  have := mark_prob c3
  have := bm_prob h0 h1
  unfold Yl; infer_instance

/-- The flagged row and the row without information. -/
def Tr (g : (S × ℝ) × (S × ℝ) → S × ℝ) (v : E) (y : Yb S E) : ((S × Bool) × E) × (S × E) := (((sel y.1 y.2.1 (g y.2.2.1)).1, rwz v (sel y.1 y.2.1 (g y.2.2.1)).2 y.2.2.2.2), y.2.2.2.1)

theorem Tr_meas {g : (S × ℝ) × (S × ℝ) → S × ℝ} (mg : Measurable g) : Measurable (Function.uncurry (Tr (E := E) g)) := by
  have m1 : Measurable fun q : E × Yb S E => sel q.2.1 q.2.2.1 (g q.2.2.2.1) := sel_meas.comp (by fun_prop : Measurable fun q : E × Yb S E => (q.2.1, (q.2.2.1, g q.2.2.2.1)))
  exact (m1.fst.prodMk (rwz_meas measurable_fst m1.snd (by fun_prop))).prodMk (by fun_prop)

theorem Tr_law (c1 : Chan π f1) (c2 : Chan π f2) (c3 : Chan π f3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {f : S → ℝ → ℝ} (cf : Chan π f) {g : (S × ℝ) × (S × ℝ) → S × ℝ} (mg : Measurable g)
    (hg : ((markLaw π f2).prod (markLaw π f3)).map g = markLaw π f) {v : E} (hv : ‖v‖ = 1) :
    (Yl π E θ f1 f2 f3).map (Tr g v) = (rt (fg_chan c1 cf h0 h1) v).prod (π.prod (stdGaussian E)) := by
  have := c1.prob
  have := mark_prob c1
  have := mark_prob c2
  have := mark_prob c3
  have := bm_prob h0 h1
  have c := fg_chan c1 cf h0 h1
  have := mark_prob c
  set W := (π.prod (stdGaussian E)).prod (stdGaussian E) with hW
  have m1 : Measurable fun y : Yb S E => (sel y.1 y.2.1 (g y.2.2.1), y.2.2.2) := (sel_meas.comp (by fun_prop : Measurable fun y : Yb S E => (y.1, (y.2.1, g y.2.2.1)))).prodMk (by fun_prop)
  have e1 : (Yl π E θ f1 f2 f3).map (fun y => (sel y.1 y.2.1 (g y.2.2.1), y.2.2.2)) = (markLaw (π.prod (bm θ)) (fg f1 f)).prod W := by
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have m2 : Measurable fun y : Yb S E => F (sel y.1 y.2.1 (g y.2.2.1), y.2.2.2) := mF.comp m1
    have m3 : Measurable fun x : (S × Bool) × ℝ => ∫⁻ w, F (x, w) ∂W := mF.lintegral_prod_right'
    rw [lintegral_map mF m1, Yl, lintegral_prod _ m2.aemeasurable, lintegral_prod _ mF.aemeasurable, fg_mark c1 cf h0 h1 m3]
    refine lintegral_congr fun a => ?_
    have m4 : Measurable fun y : (S × ℝ) × (((S × ℝ) × (S × ℝ)) × ((S × E) × E)) => F (sel a y.1 (g y.2.1), y.2.2) := m2.comp measurable_prodMk_left
    rw [lintegral_prod _ m4.aemeasurable]
    refine lintegral_congr fun p1 => ?_
    have m5 : Measurable fun y : ((S × ℝ) × (S × ℝ)) × ((S × E) × E) => F (sel a p1 (g y.1), y.2) := m4.comp measurable_prodMk_left
    have m6 : Measurable fun p2 : S × ℝ => ∫⁻ w, F (sel a p1 p2, w) ∂W := m3.comp (sel_meas.comp (by fun_prop : Measurable fun p2 : S × ℝ => (a, (p1, p2))))
    rw [lintegral_prod _ m5.aemeasurable, ← hg, lintegral_map m6 mg]
  have m7 : Measurable fun q : ((S × Bool) × ℝ) × ((S × E) × E) => ((q.1.1, rwz v q.1.2 q.2.2), q.2.1) := (measurable_fst.fst.prodMk (rwz_meas measurable_const measurable_fst.snd measurable_snd.snd)).prodMk measurable_snd.fst
  rw [← row_noise c hv, ← e1, Measure.map_map m7 m1]
  rfl

/-- Forgetting the flag. -/
def fD (q : ((S × Bool) × E) × (S × E)) : S × E := (q.1.1.1, q.1.2)
/-- Replacing the rows with the flag `false`. -/
def fN (q : ((S × Bool) × E) × (S × E)) : (S × Bool) × E := if q.1.1.2 = true then ((q.1.1.1, true), q.1.2) else ((q.2.1, false), q.2.2)

theorem fD_meas : Measurable (fD : ((S × Bool) × E) × (S × E) → _) := by unfold fD; fun_prop
theorem fN_meas : Measurable (fN : ((S × Bool) × E) × (S × E) → _) := by
  unfold fN
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

theorem fD_law (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {v : E} (hv : ‖v‖ = 1) :
    ((rt (fg_chan c1 c2 h0 h1) v).prod (π.prod (stdGaussian E))).map fD = rt (mx_chan c1 c2 h0 h1) v := by
  have := c1.prob
  have := rt_prob (fg_chan c1 c2 h0 h1) hv
  have t0 : 0 ≤ 1 - θ := by linarith
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : ((S × Bool) × E) × (S × E) => F (fD q) := mF.comp fD_meas
  have m2 : Measurable fun q : (S × Bool) × E => F (q.1.1, q.2) := mF.comp (by fun_prop)
  rw [lintegral_map mF fD_meas, lintegral_prod _ m1.aemeasurable]
  simp only [fD, lintegral_const, measure_univ, mul_one]
  have m3 : Measurable fun q : (S × Bool) × E => ENNReal.ofReal (fg f1 f2 q.1 ⟪q.2, v⟫) * F (q.1.1, q.2) := (((rw1 E (fg_chan c1 c2 h0 h1)).meas_left v).ennreal_ofReal).mul m2
  have a1 : Measurable fun p : S × E => ENNReal.ofReal (f1 p.1 ⟪p.2, v⟫) * F p := (((rw1 E c1).meas_left v).ennreal_ofReal).mul mF
  have a2 : Measurable fun p : S × E => ENNReal.ofReal (f2 p.1 ⟪p.2, v⟫) * F p := (((rw1 E c2).meas_left v).ennreal_ofReal).mul mF
  rw [rt_lint _ v m2, fg_lint m3, rt_lint _ v mF]
  simp only [fg, ite_true, Bool.false_eq_true, ite_false]
  rw [← lintegral_const_mul _ a1, ← lintegral_const_mul _ a2, ← lintegral_add_left (a1.const_mul _)]
  refine lintegral_congr fun p => ?_
  simp only [mx]
  rw [ENNReal.ofReal_add (mul_nonneg t0 (c1.nn _ _)) (mul_nonneg h0 (c2.nn _ _)), ENNReal.ofReal_mul t0, ENNReal.ofReal_mul h0]; ring

theorem fN_law [IsProbabilityMeasure π] (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {v : E} (hv : ‖v‖ = 1) :
    ((rt (fg_chan c1 c2 h0 h1) v).prod (π.prod (stdGaussian E))).map fN = rt (fg_chan c1 one_chan h0 h1) v := by
  have := rt_prob (fg_chan c1 c2 h0 h1) hv
  have := rt_prob c2 hv
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : ((S × Bool) × E) × (S × E) => F (fN q) := mF.comp fN_meas
  have m2 : Measurable fun q : (S × Bool) × E => ∫⁻ ξ, F (fN (q, ξ)) ∂(π.prod (stdGaussian E)) := m1.lintegral_prod_right'
  have m3 : Measurable fun q : (S × Bool) × E => ENNReal.ofReal (fg f1 f2 q.1 ⟪q.2, v⟫) * ∫⁻ ξ, F (fN (q, ξ)) ∂(π.prod (stdGaussian E)) := (((rw1 E (fg_chan c1 c2 h0 h1)).meas_left v).ennreal_ofReal).mul m2
  have m4 : Measurable fun q : (S × Bool) × E => ENNReal.ofReal (fg f1 (fun _ _ => 1) q.1 ⟪q.2, v⟫) * F q := (((rw1 E (fg_chan c1 one_chan h0 h1)).meas_left v).ennreal_ofReal).mul mF
  have m5 : Measurable fun p : S × E => ENNReal.ofReal (f2 p.1 ⟪p.2, v⟫) := ((rw1 E c2).meas_left v).ennreal_ofReal
  have e2 : ∫⁻ p : S × E, ENNReal.ofReal (f2 p.1 ⟪p.2, v⟫) ∂(π.prod (stdGaussian E)) = 1 := by
    have := rt_lint c2 v (F := fun _ => 1) measurable_const
    simpa using this.symm
  rw [lintegral_map mF fN_meas, lintegral_prod _ m1.aemeasurable, rt_lint _ v m2, fg_lint m3, rt_lint _ v mF, fg_lint m4]
  simp only [fg, fN, ite_true, Bool.false_eq_true, ite_false, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one, one_mul]
  rw [lintegral_mul_const _ m5, e2, one_mul]
end Full
