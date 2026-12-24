import Full.Nu3
/-! **Continuity of the scalar law in the channel and in `p`.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {F f f1 f2 f3 g h h1 h2 : S → ℝ → ℝ} {p c C Λ θ K M M2 M3 ε τ : ℝ}

theorem dc_comm {X : Type} (x y : X) : dc x y = dc y x := by
  classical
  unfold dc
  by_cases h : x = y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]
theorem dc_tri {X : Type} (x y z : X) : dc x z ≤ dc x y + dc y z := by
  classical
  unfold dc
  by_cases h1 : x = y
  · subst h1; simp
  · simp only [h1, if_false]
    refine le_trans ?_ le_self_add
    split_ifs <;> simp

theorem ofReal_sq_tri (a b c : ℝ) : ENNReal.ofReal ((a - c) ^ 2) ≤ 2 * (ENNReal.ofReal ((a - b) ^ 2) + ENNReal.ofReal ((b - c) ^ 2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b - (b - c))])

theorem c3_tri (a b d : S × ℝ × ℝ) : c3 a d ≤ 2 * (c3 a b + c3 b d) := by
  unfold c3
  have h1 := dc_tri a.1 b.1 d.1
  have h2 := ofReal_sq_tri a.2.1 b.2.1 d.2.1
  have h3 := ofReal_sq_tri a.2.2 b.2.2 d.2.2
  have h1' : dc a.1 d.1 ≤ 2 * (dc a.1 b.1 + dc b.1 d.1) := h1.trans (le_mul_of_one_le_left' one_le_two)
  refine (add_le_add (add_le_add h1' h2) h3).trans (le_of_eq ?_)
  ring

theorem Cl.mono {μ ν : Measure (S × ℝ × ℝ)} (h : Cl μ ν ε) (he : ε ≤ τ) : Cl μ ν τ := by
  obtain ⟨Γ, a, b, d, e⟩ := h
  exact ⟨Γ, a, b, d, e.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem Cl.symm [MeasurableEq S] {μ ν : Measure (S × ℝ × ℝ)} (h : Cl μ ν ε) : Cl ν μ ε := by
  obtain ⟨Γ, a, b, d, e⟩ := h
  refine ⟨Γ.map Prod.swap, Measure.isProbabilityMeasure_map (by fun_prop), ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) (by fun_prop), show Prod.fst ∘ Prod.swap = (Prod.snd : (S × ℝ × ℝ) × (S × ℝ × ℝ) → _) from rfl]; exact d
  · rw [Measure.map_map (by fun_prop) (by fun_prop), show Prod.snd ∘ Prod.swap = (Prod.fst : (S × ℝ × ℝ) × (S × ℝ × ℝ) → _) from rfl]; exact b
  · rw [lintegral_map c3_meas (by fun_prop)]
    refine le_trans (le_of_eq (lintegral_congr fun q => ?_)) e
    unfold c3
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [dc_comm q.2.1 q.1.1]; congr 2 <;> ring_nf

theorem Cl.trans [MeasurableEq S] [StandardBorelSpace S] {μ ν ρ : Measure (S × ℝ × ℝ)} (h : Cl μ ν ε) (h' : Cl ν ρ τ) (h0 : 0 ≤ ε) (h0' : 0 ≤ τ) : Cl μ ρ (2 * (ε + τ)) := by
  obtain ⟨Γ, a, b, d, e⟩ := h
  obtain ⟨Δ, a', b', d', e'⟩ := h'
  have : Nonempty (S × ℝ × ℝ) := by
    obtain ⟨x⟩ : Nonempty ((S × ℝ × ℝ) × (S × ℝ × ℝ)) := nonempty_of_isProbabilityMeasure Γ
    exact ⟨x.1⟩
  obtain ⟨Θ, t0, t1, t2⟩ := glue (d.trans b'.symm)
  have m : Measurable fun q : ((S × ℝ × ℝ) × (S × ℝ × ℝ)) × (S × ℝ × ℝ) => (q.1.1, q.2) := by fun_prop
  have m2 : Measurable fun q : ((S × ℝ × ℝ) × (S × ℝ × ℝ)) × (S × ℝ × ℝ) => (q.1.2, q.2) := by fun_prop
  refine ⟨Θ.map fun q => (q.1.1, q.2), Measure.isProbabilityMeasure_map m.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst m, ← b, ← t1, Measure.map_map measurable_fst measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd m, ← d', ← t2, Measure.map_map measurable_snd m2]; rfl
  · rw [lintegral_map c3_meas m]
    have x1 : ∫⁻ q, c3 q.1.1 q.1.2 ∂Θ = ∫⁻ q, c3 q.1 q.2 ∂Γ := by rw [← t1, lintegral_map c3_meas measurable_fst]
    have x2 : ∫⁻ q, c3 q.1.2 q.2 ∂Θ = ∫⁻ q, c3 q.1 q.2 ∂Δ := by rw [← t2, lintegral_map c3_meas m2]
    calc _ ≤ ∫⁻ q, 2 * (c3 q.1.1 q.1.2 + c3 q.1.2 q.2) ∂Θ := lintegral_mono fun q => c3_tri _ _ _
      _ = 2 * (∫⁻ q, c3 q.1.1 q.1.2 ∂Θ + ∫⁻ q, c3 q.1.2 q.2 ∂Θ) := by
        have mm : Measurable fun q : ((S × ℝ × ℝ) × (S × ℝ × ℝ)) × (S × ℝ × ℝ) => c3 q.1.1 q.1.2 := c3_meas.comp measurable_fst
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left mm]
      _ ≤ 2 * (ENNReal.ofReal ε + ENNReal.ofReal τ) := by rw [x1, x2]; gcongr
      _ = _ := by rw [← ENNReal.ofReal_add h0 h0', show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]

/-- Mark and score as a function of the coordinate and independent noise. -/
theorem lw_eq (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ((markLaw π h).prod g1).map (fun q : (S × ℝ) × ℝ => (q.1.1, √p * q.1.2 - √(1 - p) * q.2)) = lw π h p := by
  have := ch.prob
  have := mark_prob ch
  have hm : Measurable fun q : S × ℝ => h q.1 q.2 := ch.meas
  have s1 := Real.sq_sqrt h0
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have mB : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, √p * q.1.2 - √(1 - p) * q.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun G mG => ?_
  have mG' : Measurable fun q : (S × ℝ) × ℝ => G (q.1.1, √p * q.1.2 - √(1 - p) * q.2) := mG.comp mB
  have mP : Measurable fun q : (S × ℝ) × ℝ => ENNReal.ofReal (h q.1.1 q.1.2) * G (q.1.1, √p * q.1.2 - √(1 - p) * q.2) := (hm.comp measurable_fst).ennreal_ofReal.mul mG'
  rw [lintegral_map mG mB, lintegral_prod _ mG'.aemeasurable, mark_lint ch mG'.lintegral_prod_right', lw_lint ch.meas mG]
  have e1 : ∫⁻ q : S × ℝ, ENNReal.ofReal (h q.1 q.2) * ∫⁻ z, G (q.1, √p * q.2 - √(1 - p) * z) ∂g1 ∂(π.prod g1) =
      ∫⁻ q : (S × ℝ) × ℝ, ENNReal.ofReal (h q.1.1 q.1.2) * G (q.1.1, √p * q.1.2 - √(1 - p) * q.2) ∂((π.prod g1).prod g1) := by
    rw [lintegral_prod _ mP.aemeasurable]
    refine lintegral_congr fun q => ?_
    have : Measurable fun z => G (q.1, √p * q.2 - √(1 - p) * z) := mG.comp (by fun_prop)
    exact (lintegral_const_mul _ this).symm
  have R := rot_pair (π := π) h0 h1
  rw [e1, ← R.lintegral_comp mP]
  have mQ : Measurable fun q : (S × ℝ) × ℝ => ENNReal.ofReal (h q.1.1 (√p * q.1.2 + √(1 - p) * q.2)) * G q.1 :=
    (hm.comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, √p * q.1.2 + √(1 - p) * q.2))).ennreal_ofReal.mul (mG.comp measurable_fst)
  have e2 (q : (S × ℝ) × ℝ) : ENNReal.ofReal (h q.1.1 (√p * q.1.2 + √(1 - p) * q.2)) * G (q.1.1, √p * (√p * q.1.2 + √(1 - p) * q.2) - √(1 - p) * (-√(1 - p) * q.1.2 + √p * q.2)) =
      ENNReal.ofReal (h q.1.1 (√p * q.1.2 + √(1 - p) * q.2)) * G q.1 := by
    have : √p * (√p * q.1.2 + √(1 - p) * q.2) - √(1 - p) * (-√(1 - p) * q.1.2 + √p * q.2) = q.1.2 := by
      have : √p * (√p * q.1.2 + √(1 - p) * q.2) - √(1 - p) * (-√(1 - p) * q.1.2 + √p * q.2) = (√p ^ 2 + √(1 - p) ^ 2) * q.1.2 := by ring
      rw [this, s1, s2]; ring
    rw [this]
  simp only [e2]
  rw [lintegral_prod _ mQ.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [(sm_ib ch.meas ch.int h0 h1).1] with q hq
  have mz : Measurable fun z => ENNReal.ofReal (h q.1 (√p * q.2 + √(1 - p) * z)) := (hm.comp (by fun_prop : Measurable fun z : ℝ => (q.1, √p * q.2 + √(1 - p) * z))).ennreal_ofReal
  rw [lintegral_mul_const _ mz, ← ofReal_integral_eq_lintegral_ofReal hq (Eventually.of_forall fun z => ch.nn _ _)]; rfl

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem rc_eq (hp : p ≤ 1) (m : S) (b : ℝ) : Rc h p m b = rg h h1 p m (√p * b) := by
  have e := T.rg_mean hp m (√p * b)
  have g0 : 0 < gm (h m) p (√p * b) := T.pos.trans_le (avg_lo (by
    exact Integrable.of_bound (((T.bl m).cont.measurable.comp (by fun_prop : Measurable fun z => √p * b + √(1 - p) * z)).aestronglyMeasurable) C (Eventually.of_forall fun z => (T.bl m).bd _)) fun z => T.lo _ _)
  have : Rc h p m b = (rg h h1 p m (√p * b) * gm (h m) p (√p * b)) / gm (h m) p (√p * b) := by rw [← e]; rfl
  rw [this, mul_div_assoc, div_self g0.ne', mul_one]

theorem vt_eq (h0 : 0 < p) (hp : p < 1) (q : S × ℝ) : Vt h p q = (q.1, q.2 + (1 - p) / √p * sc h h1 p q.1 (√p * q.2), √p * sc h h1 p q.1 (√p * q.2)) := by
  have s0 := Real.sqrt_pos.mpr h0
  have s2 := Real.mul_self_sqrt h0.le
  have p1 : 1 - p ≠ 0 := by linarith
  have e : Rc h p q.1 q.2 / √p = q.2 + (1 - p) / √p * sc h h1 p q.1 (√p * q.2) := by rw [T.rc_eq hp.le, rg]; field_simp
  rw [Vt, e]
  congr 2
  have : p / (1 - p) * ((1 - p) / √p) = √p := by
    rw [div_mul_div_comm, mul_comm p, mul_div_mul_left _ _ p1, div_eq_iff s0.ne', s2]
  rw [add_sub_cancel_left, ← mul_assoc, this]

omit T in
/-- Continuity of smoothed functions along a path. -/
theorem gm_path {f : ℝ → ℝ} (hf : BL f C Λ) (x z : ℝ) : Continuous fun p : ℝ => gm f p (√p * (√p * x - √(1 - p) * z)) := by
  refine continuous_of_dominated (bound := fun _ => C) (fun p => (hf.cont.comp (by fun_prop)).aestronglyMeasurable) (fun p => Eventually.of_forall fun y => hf.bd _) (integrable_const _) (Eventually.of_forall fun y => hf.cont.comp (by fun_prop))

/-- **The scalar law of a smooth channel depends continuously on `p`.** -/
theorem nv_cont [MeasurableEq S] (ch : Chan π h) (h0 : 0 < p) (hp : p < 1) (hε : 0 < ε) : ∃ η > 0, ∀ p', |p' - p| ≤ η → 0 < p' ∧ p' < 1 ∧ Cl (nv π h p) (nv π h p') ε := by
  have := ch.prob
  have := mark_prob ch
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  let B : ℝ → (S × ℝ) × ℝ → S × ℝ := fun p q => (q.1.1, √p * q.1.2 - √(1 - p) * q.2)
  have mB (p) : Measurable (B p) := by fun_prop
  let s : ℝ → (S × ℝ) × ℝ → ℝ := fun p q => sc h h1 p q.1.1 (√p * (√p * q.1.2 - √(1 - p) * q.2))
  have ms (p) : Measurable (s p) := (T.sc_meas p).comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, √p * (√p * q.1.2 - √(1 - p) * q.2)))
  let a : ℝ → (S × ℝ) × ℝ → ℝ := fun p q => (√p * q.1.2 - √(1 - p) * q.2) + (1 - p) / √p * s p q
  let b : ℝ → (S × ℝ) × ℝ → ℝ := fun p q => √p * s p q
  have ma (p) : Measurable (a p) := by have := ms p; fun_prop
  have mb (p) : Measurable (b p) := by have := ms p; fun_prop
  have sb (p q) : |s p q| ≤ K := (hK p q.1.1).1.bd _
  have cs (q) : Continuous fun p => s p q := by
    refine (gm_path (T.b1 q.1.1) q.1.2 q.2).div (gm_path (T.bl q.1.1) q.1.2 q.2) fun p => ne_of_gt (T.pos.trans_le (avg_lo ?_ fun z => T.lo _ _))
    exact Integrable.of_bound (((T.bl q.1.1).cont.comp (by fun_prop)).aestronglyMeasurable) C (Eventually.of_forall fun z => (T.bl q.1.1).bd _)
  have s0 := Real.sqrt_pos.mpr h0
  -- the cost tends to zero
  set P := (markLaw π h).prod g1 with hP
  let k : ℝ → (S × ℝ) × ℝ → ℝ := fun p' q => (a p q - a p' q) ^ 2 + (b p q - b p' q) ^ 2
  have mk' (p') : Measurable (k p') := (((ma p).sub (ma p')).pow_const 2).add (((mb p).sub (mb p')).pow_const 2)
  have nb : Ioo (p / 2) 1 ∈ 𝓝 p := Ioo_mem_nhds (by linarith) hp
  set A := 1 / √(p / 2) * K with hA
  have sh := Real.sqrt_pos.mpr (half_pos h0)
  have A0 : 0 ≤ A := by positivity
  have gx : Integrable (fun q : (S × ℝ) × ℝ => q.1.2 ^ 2) P := by
    have i : Integrable (fun q : S × ℝ => q.2 ^ 2) (markLaw π h) := (mark_intble ch).mpr ch.sq_int
    exact i.comp_fst g1
  have gz : Integrable (fun q : (S × ℝ) × ℝ => q.2 ^ 2) P := g1_sq_int.comp_snd _
  have bd {p' : ℝ} (h' : p' ∈ Ioo (p / 2) 1) (q : (S × ℝ) × ℝ) : a p' q ^ 2 ≤ 4 * (q.1.2 ^ 2 + q.2 ^ 2) + 2 * A ^ 2 ∧ b p' q ^ 2 ≤ K ^ 2 := by
    have r0 : 0 < p' := by linarith [h'.1]
    have r1 : √p' ≤ 1 := Real.sqrt_le_one.mpr h'.2.le
    have r2 : √(1 - p') ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have r3 := Real.sqrt_nonneg p'
    have r4 := Real.sqrt_nonneg (1 - p')
    have t1 : |(1 - p') / √p' * s p' q| ≤ A := by
      have r5 : 0 < √p' := Real.sqrt_pos.mpr r0
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith [h'.2]) r3)]
      refine mul_le_mul ?_ (sb _ _) (abs_nonneg _) (by positivity)
      exact div_le_div₀ zero_le_one (by linarith) sh (Real.sqrt_le_sqrt h'.1.le)
    have t2 : ((1 - p') / √p' * s p' q) ^ 2 ≤ A ^ 2 := sq_le_sq' (by linarith [(abs_le.mp t1).1]) (abs_le.mp t1).2
    have t3 : (√p' * q.1.2 - √(1 - p') * q.2) ^ 2 ≤ 2 * (q.1.2 ^ 2 + q.2 ^ 2) := by
      have x1 : (√p' * q.1.2) ^ 2 ≤ q.1.2 ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ r3 r1)
      have x2 : (√(1 - p') * q.2) ^ 2 ≤ q.2 ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ r4 r2)
      nlinarith [sq_nonneg (√p' * q.1.2 + √(1 - p') * q.2)]
    constructor
    · simp only [a]
      nlinarith [sq_nonneg ((√p' * q.1.2 - √(1 - p') * q.2) - (1 - p') / √p' * s p' q)]
    · simp only [b, mul_pow]
      have : s p' q ^ 2 ≤ K ^ 2 := sq_le_sq' (by linarith [(abs_le.mp (sb p' q)).1]) (abs_le.mp (sb p' q)).2
      calc _ ≤ 1 * K ^ 2 := mul_le_mul (pow_le_one₀ r3 r1) this (sq_nonneg _) zero_le_one
        _ = _ := one_mul _
  have t : Tendsto (fun p' => ∫ q, k p' q ∂P) (𝓝 p) (𝓝 (∫ _q, (0:ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => 16 * (q.1.2 ^ 2 + q.2 ^ 2) + 8 * A ^ 2 + 4 * K ^ 2) (Eventually.of_forall fun p' => (mk' p').aestronglyMeasurable) ?_ ((((gx.add gz).const_mul 16).add (integrable_const _)).add (integrable_const _)) (Eventually.of_forall fun q => ?_)
    · filter_upwards [nb] with p' h'
      refine Eventually.of_forall fun q => ?_
      obtain ⟨u1, u2⟩ := bd ⟨by linarith, hp⟩ q
      obtain ⟨u3, u4⟩ := bd h' q
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (a p q + a p' q), sq_nonneg (b p q + b p' q)]
    · have ca : ContinuousAt (fun p' => a p' q) p := by
        have := (cs q).continuousAt (x := p)
        exact ((by fun_prop : Continuous fun p' : ℝ => √p' * q.1.2 - √(1 - p') * q.2).continuousAt).add (((continuousAt_const.sub continuousAt_id).div Real.continuous_sqrt.continuousAt s0.ne').mul this)
      have cb : ContinuousAt (fun p' => b p' q) p := (Real.continuous_sqrt.mul (cs q)).continuousAt
      have x1 := (((tendsto_const_nhds (x := a p q)).sub ca.tendsto).pow 2).add (((tendsto_const_nhds (x := b p q)).sub cb.tendsto).pow 2)
      simpa using x1
  rw [integral_zero] at t
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.mp ((t.eventually (eventually_lt_nhds hε)).and nb)
  refine ⟨η / 2, by positivity, fun p' h' => ?_⟩
  obtain ⟨e1, e2⟩ := hη (y := p') (by rw [Real.dist_eq]; linarith)
  have r0 : 0 < p' := by linarith [e2.1]
  have mJ : Measurable fun q => (Vt h p (B p q), Vt h p' (B p' q)) := ((Vt_meas ch.meas p).comp (mB p)).prodMk ((Vt_meas ch.meas p').comp (mB p'))
  refine ⟨r0, e2.2, P.map fun q => (Vt h p (B p q), Vt h p' (B p' q)), Measure.isProbabilityMeasure_map mJ.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mJ, nv, ← lw_eq ch h0.le hp.le, Measure.map_map (Vt_meas ch.meas p) (mB p)]; rfl
  · rw [Measure.map_map measurable_snd mJ, nv, ← lw_eq ch r0.le e2.2.le, Measure.map_map (Vt_meas ch.meas p') (mB p')]; rfl
  · rw [lintegral_map c3_meas mJ]
    have ik : Integrable (k p') P := by
      refine Integrable.mono' ((((gx.add gz).const_mul 16).add (integrable_const (8 * A ^ 2))).add (integrable_const (4 * K ^ 2))) (mk' p').aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      obtain ⟨u1, u2⟩ := bd ⟨by linarith, hp⟩ q
      obtain ⟨u3, u4⟩ := bd e2 q
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (a p q + a p' q), sq_nonneg (b p q + b p' q)]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal e1.le)
    rw [ofReal_integral_eq_lintegral_ofReal ik (Eventually.of_forall fun q => add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine lintegral_congr fun q => ?_
    simp only [T.vt_eq h0 hp, T.vt_eq r0 e2.2, c3, B, dc_self, zero_add]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
end Smo

/-- **Continuity of the scalar law in the channel and in `p`.** -/
theorem nv_near [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (h0 : 0 < p) (hp : p < 1) (hε : 0 < ε) : ∃ κ > 0, ∀ (g : S → ℝ → ℝ) (p' θ : ℝ) (f1 f2 f3 : S → ℝ → ℝ) (M2 M3 : ℝ),
    Dc π h g θ f1 f2 f3 κ M2 M3 → |p' - p| ≤ κ → 0 < p' ∧ p' < 1 ∧ Cl (nv π h p) (nv π g p') ε := by
  have := ch.prob
  set L := 2 / p + 2 / (1 - p) with hL
  have q0 : 0 < 1 - p := by linarith
  have L0 : 0 < L := by positivity
  have L1 {p' : ℝ} (hh : |p' - p| ≤ min p (1 - p) / 2) : 0 < p' ∧ p' < 1 ∧ 1 / p' ≤ L ∧ 1 / (1 - p') ≤ L := by
    have a1 := abs_le.mp hh
    have a2 := min_le_left p (1 - p)
    have a3 := min_le_right p (1 - p)
    have b1 : p / 2 ≤ p' := by linarith [a1.1]
    have b2 : (1 - p) / 2 ≤ 1 - p' := by linarith [a1.2]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · calc 1 / p' ≤ 1 / (p / 2) := one_div_le_one_div_of_le (by positivity) b1
        _ = 2 / p := by field_simp
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · calc 1 / (1 - p') ≤ 1 / ((1 - p) / 2) := one_div_le_one_div_of_le (by positivity) b2
        _ = 2 / (1 - p) := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  set ε0 := ε / 32 with hε0
  have e0 : 0 < ε0 := by positivity
  -- choice of the truncation
  have t : Tendsto (fun k : ℕ => ∫ q : S × ℝ, tlf (k:ℝ) h q.1 q.2 ∂(π.prod g1)) atTop (𝓝 (∫ _q : S × ℝ, (0:ℝ) ∂(π.prod g1))) := by
    refine tendsto_integral_of_dominated_convergence (fun q => m2f h q.1 q.2) (fun k => (tlf_meas ch.meas _).aestronglyMeasurable) ch.m2_int (fun k => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
    · rw [Real.norm_of_nonneg (tlf_nn ch.nn _ _ _)]; exact tlf_le ch.nn _ _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈q.2 ^ 2⌉₊] with k hk
      rw [tlf, if_neg (not_lt.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hk)))]
  rw [integral_zero] at t
  obtain ⟨K, hK⟩ := (t.eventually (eventually_lt_nhds (show 0 < ε0 / (150 * L ^ 2) by positivity))).exists
  have K0 : (0:ℝ) ≤ K := K.cast_nonneg
  have hτ : Mb (π.prod g1) (fun q : S × ℝ => tlf K h q.1 q.2) (ε0 / (150 * L ^ 2)) := ⟨ch.tl_int _, hK.le⟩
  set δ := ε0 / (150 * L ^ 2 * (K + 1)) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : 50 * L ^ 2 * (δ + K * δ + ε0 / (150 * L ^ 2)) ≤ ε0 := by
    have : δ + K * δ = ε0 / (150 * L ^ 2) := by rw [hδ]; field_simp; ring
    rw [this]
    have : 50 * L ^ 2 * (ε0 / (150 * L ^ 2) + ε0 / (150 * L ^ 2)) = 2 / 3 * ε0 := by field_simp; ring
    linarith
  -- a fixed smooth channel
  obtain ⟨κ1, k1, hd⟩ := dec_lim ch d0
  obtain ⟨g', g1', g2', c, C, Λ, -, C', T, cg, hC, -, D1, D2⟩ := apx ch one_pos k1
  obtain ⟨θ, f1, f2, f3, M2, M3, Dg⟩ := hd g' C' cg hC D1 D2
  obtain ⟨η, η0, hη⟩ := T.nv_cont cg h0 hp e0
  refine ⟨min (min δ η) (min p (1 - p) / 2), by positivity, fun g p' θ' f1' f2' f3' M2' M3' D hp' => ?_⟩
  have z1 := hp'.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨r0, r1, r2, r3⟩ := L1 (hp'.trans (min_le_right _ _))
  obtain ⟨-, -, s2, s3⟩ := L1 (p' := p) (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨-, -, B2⟩ := hη p' z1
  have B1 := (nv_same Dg h0 hp s2 s3 ch K0 hτ).mono d1
  have B3 := (nv_same Dg r0 r1 r2 r3 ch K0 hτ).mono d1
  have dle : min (min δ η) (min p (1 - p) / 2) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have B4 : Cl (nv π h p') (nv π g p') ε0 := (nv_same D r0 r1 r2 r3 ch K0 hτ).mono (le_trans (by gcongr) d1)
  refine ⟨r0, r1, (((B1.trans B2 e0.le e0.le).trans (B3.symm.trans B4 e0.le e0.le) (by positivity) (by positivity))).mono (by linarith)⟩
end Full
