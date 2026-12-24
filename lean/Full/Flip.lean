import Full.Top
import Full.Gen3
/-! **Reversal of the reference.** For a symmetric channel the reference law does not change when axis, fitted values and scores change sign together, and the matrix stays the same. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem std_neg : (stdGaussian E).map (fun x => -x) = stdGaussian E := stdGaussian_map (LinearIsometryEquiv.neg ℝ)

theorem sphU_neg : (sphU E).map (fun x => -x) = sphU E := by
  have m : Measurable fun x : E => ‖x‖⁻¹ • x := by fun_prop
  rw [sphU, Measure.map_map (by fun_prop) m]
  conv_rhs => rw [← std_neg, Measure.map_map m (by fun_prop)]
  congr 1; funext x; simp

/-- Reversal of one triple. -/
def n3 (x : S × ℝ × ℝ) : S × ℝ × ℝ := (x.1, -x.2.1, -x.2.2)
theorem n3_meas : Measurable (n3 : S × ℝ × ℝ → _) := by unfold n3; fun_prop

/-- Reversal of the reference. -/
def fl (q : Rf S E n) : Rf S E n := (-q.1, fun i => n3 (q.2.1 i), q.2.2)
theorem fl_meas : Measurable (fl : Rf S E n → _) := by
  refine Measurable.prodMk (by fun_prop) (Measurable.prodMk (measurable_pi_lambda _ fun i => n3_meas.comp (by fun_prop)) (by fun_prop))

theorem unv_neg (F : Fin n → ℝ) (i : Fin n) : unv (fun i => -F i) i = -unv F i := by simp [unv]

theorem X0_fl (q : Rf S E n) (i : Fin n) : X0 (fl q) i = X0 q i := by
  have s : ∑ j, unv (fun i => -(q.2.1 i).2.2) j • q.2.2 j = -∑ j, unv (fun i => (q.2.1 i).2.2) j • q.2.2 j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [unv_neg, neg_smul]
  have g : gv (-q.1) (unv fun i => -(q.2.1 i).2.2) q.2.2 = -gv q.1 (unv fun i => (q.2.1 i).2.2) q.2.2 := by
    unfold gv; rw [s, inner_neg_left, inner_neg_right]; module
  unfold X0 Mt Th
  simp only [fl, g, unv_neg, n3]
  unfold rwz
  have a : (q.2.2 i - ((1 - 0) * -unv (fun i => (q.2.1 i).2.2) i) • -gv q.1 (unv fun i => (q.2.1 i).2.2) q.2.2) = q.2.2 i - ((1 - 0) * unv (fun i => (q.2.1 i).2.2) i) • gv q.1 (unv fun i => (q.2.1 i).2.2) q.2.2 := by module
  rw [a, inner_neg_right]; module

theorem Ng.flip {ε : ℝ} {D : Fin n → S × E} {e : E} {q : Rf S E n} (H : Ng ε D e q) : Ng ε D (-e) (fl q) := by
  refine ⟨?_, ?_, H.marks⟩
  · simp_rw [X0_fl]; exact H.rows
  · have : -e - (fl q).1 = -(e - q.1) := by simp only [fl]; abel
    rw [this, norm_neg]; exact H.axis

theorem rl_fl {ν : Measure (S × ℝ × ℝ)} [IsProbabilityMeasure ν] [SFinite (sphU E)] (hν : ν.map n3 = ν) : (rl ν E n).map fl = rl ν E n := by
  have m1 : Measurable fun (x : Fin n → S × ℝ × ℝ) i => n3 (x i) := measurable_pi_lambda _ fun i => n3_meas.comp (measurable_pi_apply i)
  have p1 : (Measure.pi fun _ : Fin n => ν).map (fun x i => n3 (x i)) = Measure.pi fun _ : Fin n => ν := by
    have : IsProbabilityMeasure (ν.map n3) := Measure.isProbabilityMeasure_map n3_meas.aemeasurable
    have := Measure.pi_map_pi (μ := fun _ : Fin n => ν) (f := fun _ => n3) fun _ => n3_meas.aemeasurable
    rwa [hν] at this
  have p2 := Measure.map_prod_map (Measure.pi fun _ : Fin n => ν) (be E n) m1 measurable_id
  rw [p1, Measure.map_id] at p2
  have p3 := Measure.map_prod_map (sphU E) ((Measure.pi fun _ : Fin n => ν).prod (be E n)) (f := fun x => -x) (g := Prod.map (fun x i => n3 (x i)) id) (by fun_prop) (m1.prodMap measurable_id)
  rw [sphU_neg, ← p2] at p3
  exact p3.symm

/-- For a symmetric channel the densities are even. -/
theorem Sy.even (ch : Chan π h) (hS : Sy π h) : ∀ᵐ q ∂(π.prod g1), h q.1 (-q.2) = h q.1 q.2 := by
  have := ch.prob
  have mh : Measurable fun q : S × ℝ => ENNReal.ofReal (h q.1 q.2) := ch.meas.ennreal_ofReal
  have mN : Measurable fun q : S × ℝ => (q.1, -q.2) := by fun_prop
  have g : (π.prod g1).map (fun q => (q.1, -q.2)) = π.prod g1 := by
    have a := Measure.map_prod_map π g1 (f := id) (g := fun x => -x) measurable_id (by fun_prop)
    have b : g1.map (fun x => -x) = g1 := by have := gaussianReal_map_neg (μ := 0) (v := 1); rwa [neg_zero] at this
    rw [Measure.map_id, b] at a; exact a.symm
  have fin : ∫⁻ q, ENNReal.ofReal (h q.1 q.2) ∂(π.prod g1) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ch.int (Eventually.of_forall fun _ => ch.nn _ _)]; exact ENNReal.ofReal_ne_top
  have H : (π.prod g1).withDensity (fun q => ENNReal.ofReal (h q.1 q.2)) = (π.prod g1).withDensity fun q => ENNReal.ofReal (h q.1 (-q.2)) := by
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have m2 : Measurable fun q : S × ℝ => ENNReal.ofReal (h q.1 (-q.2)) := mh.comp mN
    have s : ∫⁻ q, F q ∂(markLaw π h) = ∫⁻ q, F (q.1, -q.2) ∂(markLaw π h) := by
      conv_lhs => rw [← hS]
      exact lintegral_map mF mN
    have m3 : Measurable fun q : S × ℝ => F (q.1, -q.2) := mF.comp mN
    refine s.trans ?_
    rw [markLaw, lintegral_withDensity_eq_lintegral_mul _ mh m3, lintegral_withDensity_eq_lintegral_mul _ m2 mF]
    have m4 : Measurable fun q : S × ℝ => ENNReal.ofReal (h q.1 (-q.2)) * F q := m2.mul mF
    have := lintegral_map (μ := π.prod g1) m4 mN
    rw [g] at this
    refine Eq.trans (lintegral_congr fun q => ?_) this.symm
    simp
  have := (withDensity_eq_iff mh.aemeasurable (mh.comp mN).aemeasurable fin).mp H
  refine this.mono fun q hq => ?_
  have hq' : ENNReal.ofReal (h q.1 q.2) = ENNReal.ofReal (h q.1 (-q.2)) := hq
  exact ((ENNReal.ofReal_eq_ofReal_iff (ch.nn _ _) (ch.nn _ _)).mp hq').symm

theorem ga_neg {f f' : ℝ → ℝ} (hf : ∀ᵐ x ∂g1, f (-x) = f' x) {a s : ℝ} (hs : s ≠ 0) (b : ℝ) : ∫ z, f (a * -b + s * z) ∂g1 = ∫ z, f' (a * b + s * z) ∂g1 := by
  have g : g1.map (fun x => -x) = g1 := by have := gaussianReal_map_neg (μ := 0) (v := 1); rwa [neg_zero] at this
  have me : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  have a1 : ∫ z, f (a * -b + s * z) ∂g1 = ∫ z, f (a * -b + s * -z) ∂g1 := by
    conv_lhs => rw [← g]
    exact me.integral_map _
  rw [a1]
  -- the affine image of the normal law has the same null sets
  have ac : g1.map (fun z => a * b + s * z) ≪ g1 := by
    have t2 := congrArg (Measure.map fun x => a * b + x) (gaussianReal_map_const_mul (μ := 0) (v := 1) s)
    rw [Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_add] at t2
    have t3 : g1.map (fun z => a * b + s * z) = _ := t2
    rw [t3]
    refine (gaussianReal_absolutelyContinuous _ ?_).trans (gaussianReal_absolutelyContinuous' _ one_ne_zero)
    refine mul_ne_zero (fun hc => hs (pow_eq_zero_iff two_ne_zero |>.mp (congrArg NNReal.toReal hc))) one_ne_zero
  have := ae_of_ae_map (by fun_prop) (ac.ae_le hf)
  refine integral_congr_ae (this.mono fun z hz => ?_)
  simp only at hz ⊢
  rw [← hz]; congr 1; ring

theorem nv_sym (ch : Chan π h) (hS : Sy π h) (h1 : p < 1) : (nv π h p).map n3 = nv π h p := by
  have := ch.prob
  have mN : Measurable fun q : S × ℝ => (q.1, -q.2) := by fun_prop
  have g : (π.prod g1).map (fun q => (q.1, -q.2)) = π.prod g1 := by
    have a := Measure.map_prod_map π g1 (f := id) (g := fun x => -x) measurable_id (by fun_prop)
    have b : g1.map (fun x => -x) = g1 := by have := gaussianReal_map_neg (μ := 0) (v := 1); rwa [neg_zero] at this
    rw [Measure.map_id, b] at a; exact a.symm
  have s0 : √(1 - p) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have ev := Measure.ae_ae_of_ae_prod (Sy.even ch hS)
  have k : ∀ᵐ m ∂π, ∀ b, sm h p m (-b) = sm h p m b ∧ sm (m1f h) p m (-b) = -sm (m1f h) p m b := by
    refine ev.mono fun m hm b => ⟨ga_neg hm s0 b, ?_⟩
    have : ∀ᵐ x ∂g1, m1f h m (-x) = (fun x => -m1f h m x) x := hm.mono fun x hx => by simp only [m1f]; rw [hx]; ring
    refine (ga_neg this s0 b).trans ?_
    exact integral_neg _
  have k2 : ∀ᵐ q ∂(π.prod g1), sm h p q.1 (-q.2) = sm h p q.1 q.2 ∧ sm (m1f h) p q.1 (-q.2) = -sm (m1f h) p q.1 q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae k).mono fun q hq => hq q.2
  have mV := Vt_meas ch.meas p
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m3 : Measurable fun x : S × ℝ × ℝ => F (n3 x) := mF.comp n3_meas
  have ms : Measurable fun q : S × ℝ => ENNReal.ofReal (sm h p q.1 q.2) := (sm_meas' ch.meas p).ennreal_ofReal
  have m4 : Measurable fun q : S × ℝ => ENNReal.ofReal (sm h p q.1 q.2) * F (n3 (Vt h p q)) := ms.mul (m3.comp mV)
  rw [lintegral_map mF n3_meas, nv, lintegral_map m3 mV, lintegral_map mF mV]
  refine (lw_lint ch.meas (m3.comp mV)).trans (Eq.trans ?_ (lw_lint ch.meas (mF.comp mV)).symm)
  simp only [Function.comp_def]
  conv_lhs => rw [← g]
  rw [lintegral_map m4 mN]
  refine lintegral_congr_ae (k2.mono fun q hq => ?_)
  have e : n3 (Vt h p (q.1, -q.2)) = Vt h p q := by
    have r : Rc h p q.1 (-q.2) = -Rc h p q.1 q.2 := by rw [Rc, hq.1, hq.2, neg_div]; rfl
    simp only [Vt, n3, r]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only; ring
    · simp only; ring
  simp only [e, hq.1]

/-- **A fair sign does not change a symmetric reference law.** -/
theorem fair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → E} (mb : Measurable b) (hb : ∀ ω, b ω ≠ 0) {q : Ω → Rf S E n} (mq : Measurable q) {R : Measure (Rf S E n)} (hq : μ.map q = R) (hR : R.map fl = R) :
    Measurable (fun x : Ω × E => if 0 ≤ ⟪x.2, b x.1⟫ then q x.1 else fl (q x.1)) ∧ (μ.prod (stdGaussian E)).map (fun x => if 0 ≤ ⟪x.2, b x.1⟫ then q x.1 else fl (q x.1)) = R := by
  have mS : MeasurableSet {x : Ω × E | 0 ≤ ⟪x.2, b x.1⟫} := measurableSet_le measurable_const (measurable_snd.inner (mb.comp measurable_fst))
  have m0 : Measurable fun x : Ω × E => q x.1 := mq.comp measurable_fst
  have m1 : Measurable fun x : Ω × E => fl (q x.1) := fl_meas.comp m0
  have mT : Measurable (fun x : Ω × E => if 0 ≤ ⟪x.2, b x.1⟫ then q x.1 else fl (q x.1)) := Measurable.ite mS m0 m1
  refine ⟨mT, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have mFT : Measurable fun x : Ω × E => F (if 0 ≤ ⟪x.2, b x.1⟫ then q x.1 else fl (q x.1)) := mF.comp mT
  rw [lintegral_map mF mT, lintegral_prod _ mFT.aemeasurable]
  have I (ω : Ω) : 2 * ∫⁻ g, F (if 0 ≤ ⟪g, b ω⟫ then q ω else fl (q ω)) ∂(stdGaussian E) = F (q ω) + F (fl (q ω)) := by
    have mg : Measurable fun g : E => F (if 0 ≤ ⟪g, b ω⟫ then q ω else fl (q ω)) := mF.comp (mT.comp (by fun_prop : Measurable fun g : E => (ω, g)))
    have a : ∫⁻ g, F (if 0 ≤ ⟪g, b ω⟫ then q ω else fl (q ω)) ∂(stdGaussian E) = ∫⁻ g, F (if 0 ≤ ⟪-g, b ω⟫ then q ω else fl (q ω)) ∂(stdGaussian E) := by
      conv_lhs => rw [← std_neg]
      exact lintegral_map mg measurable_neg
    rw [two_mul]
    nth_rewrite 2 [a]
    rw [← lintegral_add_left mg]
    have c : ∀ᵐ g ∂(stdGaussian E), F (if 0 ≤ ⟪g, b ω⟫ then q ω else fl (q ω)) + F (if 0 ≤ ⟪-g, b ω⟫ then q ω else fl (q ω)) = F (q ω) + F (fl (q ω)) := (gauss_ne (hb ω)).mono fun g hg => by
      rw [inner_neg_left]
      rcases lt_or_gt_of_ne hg with h | h
      · rw [if_neg (not_le.mpr h), if_pos (by linarith), add_comm]
      · rw [if_pos h.le, if_neg (by linarith)]
    rw [lintegral_congr_ae c]; simp
  have m5 : Measurable fun ω => ∫⁻ g, F (if 0 ≤ ⟪g, b ω⟫ then q ω else fl (q ω)) ∂(stdGaussian E) := (mF.comp mT).lintegral_prod_right'
  have m6 : Measurable fun ω => F (q ω) := mF.comp mq
  have m7 : Measurable fun x => F (fl x) := mF.comp fl_meas
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp ?_
  rw [← lintegral_const_mul _ m5]
  simp only [I]
  rw [lintegral_add_left m6, two_mul]
  have r1 : ∫⁻ ω, F (q ω) ∂μ = ∫⁻ x, F x ∂R := by rw [← hq]; exact (lintegral_map mF mq).symm
  have r2 : ∫⁻ ω, F (fl (q ω)) ∂μ = ∫⁻ x, F x ∂R := by
    conv_rhs => rw [← hR]
    rw [lintegral_map mF fl_meas, ← hq]; exact (lintegral_map m7 mq).symm
  rw [r1, r2]
end Full
