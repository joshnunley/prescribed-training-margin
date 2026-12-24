import Full.Val
/-! The likely event has a probability that is not exponentially small. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- **Selection of one list of marks.** All bad events have small probability compared with the event that the likelihood is not small. -/
theorem pick [Nontrivial E] {τ : Measure ℝ} [IsProbabilityMeasure τ] (ch : Chan τ qh) {a K : ℝ} (a0 : 0 < a) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K)
    {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (mf : ∀ j, Measurable (f j)) {B : ℝ} (hB : 0 < B) (hf : ∀ j, ∀ᵐ x ∂τ, |f j x| ≤ B)
    {θ η b ρ κ C0 ω : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) (b0 : 0 < b) (b1 : b ≤ 1 / 2) (bK : b * K ≤ 1 / 2) (hη : 2 ≤ η * n)
    (hA : At ch (sphU E) n 0 ≤ κ)
    (o1 : ω * n ≤ ρ * n) (o2 : ω * n ≤ θ ^ 2 / (2 * B ^ 2) * n) (o3 : g4 ^ n * 2 ^ Module.finrank ℝ E * Real.exp (-(C0 * n / 16)) ≤ Real.exp (-(ω * n)))
    (o4 : (2 * Fintype.card ι + 2) * Real.exp (-(ω * n)) ≤ 1 / 4 * Real.exp (-(4 * κ + 1))) :
    ∃ s : Fin n → ℝ, (∀ i, a ≤ 1 + s i) ∧ (∀ i, |s i| ≤ K) ∧ (∀ j, |∑ i, f j (s i) - n * ∫ x, f j x ∂τ| ≤ θ * n) ∧
      ∃ G : Set (Fin n → E), MeasurableSet G ∧ ENNReal.ofReal (1 / 4 * Real.exp (-(4 * κ + 1))) ≤ (Measure.pi fun _ : Fin n => stdGaussian E) G ∧
        ∀ x ∈ G, ‖rm x‖ ^ 2 ≤ C0 * n ∧ ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + s i)) / 2))) ≤ EV (fun i => tv (s i)) x ∧
          Wt b (fun i => tv (s i)) x ≤ ENNReal.ofReal (Real.exp (ρ * n)) := by
  set P := Measure.pi fun _ : Fin n => τ with hP
  set R := Measure.pi fun _ : Fin n => stdGaussian E with hR
  -- the events
  set A1 : Set ((Fin n → ℝ) × (Fin n → E)) := {q | ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + q.1 i)) / 2))) ≤ EV (fun i => tv (q.1 i)) q.2} with hA1
  set A2 : Set ((Fin n → ℝ) × (Fin n → E)) := {q | ENNReal.ofReal (Real.exp (C0 * n / 16)) < ENNReal.ofReal (Real.exp (‖rm q.2‖ ^ 2 / 16))} with hA2
  set A3 : ι → Set ((Fin n → ℝ) × (Fin n → E)) := fun j => {q | θ * n < |∑ i, f j (q.1 i) - n * ∫ x, f j x ∂τ|} with hA3
  set A4 : Set ((Fin n → ℝ) × (Fin n → E)) := {q | ENNReal.ofReal (Real.exp (ρ * n)) < Wt b (fun i => tv (q.1 i)) q.2} with hA4
  have mr : Measurable fun q : (Fin n → ℝ) × (Fin n → E) => ENNReal.ofReal (Real.exp (‖rm q.2‖ ^ 2 / 16)) :=
    (Real.measurable_exp.comp (((rm_meas.comp measurable_snd).pow_const 2).div_const 16)).ennreal_ofReal
  have m1 : MeasurableSet A1 := measurableSet_le (f := fun q : (Fin n → ℝ) × (Fin n → E) => ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + q.1 i)) / 2)))) (by fun_prop) EV_meas
  have m2 : MeasurableSet A2 := measurableSet_lt measurable_const mr
  have m3 (j) : MeasurableSet (A3 j) := by
    have := mf j
    exact measurableSet_lt measurable_const (g := fun q : (Fin n → ℝ) × (Fin n → E) => |∑ i, f j (q.1 i) - n * ∫ x, f j x ∂τ|) (by fun_prop)
  have m4 : MeasurableSet A4 := measurableSet_lt measurable_const Wt_meas
  -- marks in the range
  have rg : ∀ᵐ s ∂P, ∀ i, a ≤ 1 + s i ∧ |s i| ≤ K := by
    rw [ae_all_iff]
    exact fun i => (measurePreserving_eval (fun _ : Fin n => τ) i).quasiMeasurePreserving.ae hr
  have rgq : ∀ᵐ q ∂(P.prod R), ∀ i, a ≤ 1 + q.1 i ∧ |q.1 i| ≤ K := Measure.quasiMeasurePreserving_fst.ae rg
  -- probabilities
  have p1 : ENNReal.ofReal (1 / 2 * Real.exp (-(4 * κ + 1))) ≤ (P.prod R) A1 := by
    have h1 := Ex.ev_low (e := dat ch E n 0) sphU_sph hκ (by rw [dat_inf ch sphU_sph]; exact hA) hη
    refine h1.trans ?_
    rw [← (sx_mp (τ := τ) (E := E) (n := n)).measure_preimage m1.nullMeasurableSet]
    refine measure_mono_ae ?_
    have h2 := (sx_mp (τ := τ) (E := E) (n := n)).quasiMeasurePreserving.ae rgq
    filter_upwards [h2] with ω hω h3
    have h4 := ev_EV ch ω fun i => by linarith [(hω i).1]
    have h5 := (ENNReal.ofReal_le_ofReal (show Real.exp (-(η * n)) ≤ _ from h3)).trans h4
    change ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + (sx ω).1 i)) / 2))) ≤ EV (fun i => tv ((sx ω).1 i)) (sx ω).2
    set S1 := (∑ i, Real.log (1 + (sx ω).1 i)) / 2
    have h6 := mul_le_mul_right h5 (ENNReal.ofReal (Real.exp S1))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h6
    rwa [show -(η * n - S1) = S1 + -(η * n) by ring]
  have p2 : (P.prod R) A2 ≤ ENNReal.ofReal (Real.exp (-(ω * n))) := by
    refine (markov mr (B := g4 ^ n * 2 ^ Module.finrank ℝ E) ?_).trans (ENNReal.ofReal_le_ofReal o3)
    rw [lintegral_prod _ mr.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact op_null
  have p3 (j) : (P.prod R) (A3 j) ≤ ENNReal.ofReal (2 * Real.exp (-(ω * n))) := by
    have : A3 j = (fun q : (Fin n → ℝ) × (Fin n → E) => q.1) ⁻¹' {s | θ * n < |∑ i, f j (s i) - n * ∫ x, f j x ∂τ|} := rfl
    rw [this, measurePreserving_fst.measure_preimage]
    · refine (hoef (mf j) hB (hf j) hθ n).trans (ENNReal.ofReal_le_ofReal ?_)
      have := Real.exp_le_exp.mpr (neg_le_neg o2)
      linarith
    · have := mf j
      exact (measurableSet_lt measurable_const (g := fun s : Fin n → ℝ => |∑ i, f j (s i) - n * ∫ x, f j x ∂τ|) (by fun_prop)).nullMeasurableSet
  have p4 : (P.prod R) A4 ≤ ENNReal.ofReal (Real.exp (-(ω * n))) := by
    refine (markov Wt_meas (B := 1) ?_).trans (ENNReal.ofReal_le_ofReal (by rw [one_mul]; exact Real.exp_le_exp.mpr (neg_le_neg o1)))
    rw [lintegral_prod _ Wt_meas.aemeasurable, ENNReal.ofReal_one]
    calc ∫⁻ s, ∫⁻ x, Wt b (fun i => tv (s i)) x ∂R ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono_ae (rg.mono fun s hs =>
          Wt_null b0 b1 (fun i => by linarith [(hs i).1]) (fun i => rfl) (fun i => (hs i).2) bK)
      _ = 1 := by simp
  -- the good event
  set bad := A2 ∪ (⋃ j, A3 j) ∪ A4 with hbad
  have mb : MeasurableSet bad := (m2.union (MeasurableSet.iUnion m3)).union m4
  set β := 1 / 4 * Real.exp (-(4 * κ + 1)) with hβ
  have pb : (P.prod R) bad ≤ ENNReal.ofReal β := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal o4)
    have h3 : (P.prod R) (⋃ j, A3 j) ≤ ENNReal.ofReal (Fintype.card ι * (2 * Real.exp (-(ω * n)))) := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => p3 j).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add p2 h3)) p4).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have pg : ENNReal.ofReal β ≤ (P.prod R) (A1 \ bad) := by
    refine le_trans ?_ (le_measure_sdiff ..)
    have : ENNReal.ofReal (1 / 2 * Real.exp (-(4 * κ + 1))) = ENNReal.ofReal β + ENNReal.ofReal β := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; rw [hβ]; ring
    rw [this] at p1
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ((add_le_add le_rfl pb).trans p1)
  rw [Measure.prod_apply (m1.diff mb)] at pg
  obtain ⟨s, hs, h5⟩ := exists_notMem_null_lintegral_le (μ := P) (f := fun s => R (Prod.mk s ⁻¹' (A1 \ bad))) (by
    refine ((lintegral_mono fun s => prob_le_one).trans_lt ?_).ne
    simp) (ae_iff.mp rg)
  have hs' : ∀ i, a ≤ 1 + s i ∧ |s i| ≤ K := not_not.mp hs
  have β0 : 0 < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨x0, h0⟩ : (Prod.mk s ⁻¹' (A1 \ bad)).Nonempty := nonempty_of_measure_ne_zero (β0.trans_le (pg.trans h5)).ne'
  have use {x : Fin n → E} (hx : x ∈ Prod.mk s ⁻¹' (A1 \ bad)) : (s, x) ∈ A1 ∧ (s, x) ∉ A2 ∧ (∀ j, (s, x) ∉ A3 j) ∧ (s, x) ∉ A4 := by
    have h1 := hx.2
    simp only [hbad, mem_union, mem_iUnion, not_or, not_exists] at h1
    exact ⟨hx.1, h1.1.1, h1.1.2, h1.2⟩
  refine ⟨s, fun i => (hs' i).1, fun i => (hs' i).2, fun j => not_lt.mp ((use h0).2.2.1 j), Prod.mk s ⁻¹' (A1 \ bad), measurable_prodMk_left (m1.diff mb), pg.trans h5, fun x hx => ?_⟩
  obtain ⟨u1, u2, -, u4⟩ := use hx
  refine ⟨?_, u1, not_lt.mp u4⟩
  have h6 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp (not_lt.mp u2)
  have h7 := Real.exp_le_exp.mp h6
  change ‖rm x‖ ^ 2 / 16 ≤ _ at h7
  linarith

end Full
