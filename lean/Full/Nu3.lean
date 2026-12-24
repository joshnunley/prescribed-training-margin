import Full.Nu2
/-! Couplings of the scalar laws of two nearby channels, second part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {F f f1 f2 f3 g h : S → ℝ → ℝ} {p θ K M M2 M3 ε τ : ℝ}

theorem Chan.m2_mb (ch : Chan π f) (b : Mb (markLaw π f) (fun q => q.2 ^ 2) M) : Mb (π.prod g1) (fun q : S × ℝ => m2f f q.1 q.2) M :=
  ⟨ch.m2_int, by
    have := mark_int ch fun q => q.2 ^ 2
    refine le_trans (le_of_eq ?_) (this.symm.le.trans b.2)
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)⟩

theorem mx_mk (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) {V : S × ℝ → S × ℝ × ℝ} (mV : Measurable V) :
    (lw π (mx θ f1 f2) p).map V = ENNReal.ofReal (1 - θ) • (lw π f1 p).map V + ENNReal.ofReal θ • (lw π f2 p).map V := by
  rw [lw_mx c1 c2 h0 h1 t0 t1, Measure.map_add _ _ mV, Measure.map_smul, Measure.map_smul]

/-- **Two channels with a large common part have close scalar laws.** -/
theorem nv_same [MeasurableEq S] (D : Dc π h g θ f1 f2 f3 ε M2 M3) (p0 : 0 < p) (p1 : p < 1) {L : ℝ} (hL : 1 / p ≤ L) (hL' : 1 / (1 - p) ≤ L) (ch : Chan π h) (hK : 0 ≤ K)
    (hτ : Mb (π.prod g1) (fun q : S × ℝ => tlf K h q.1 q.2) τ) : Cl (nv π h p) (nv π g p) (50 * L ^ 2 * (ε + K * ε + τ)) := by
  have := ch.prob
  obtain ⟨c1, c2, c3', t0, t1, te, -, rfl, rfl, -, -, b2, b3, m2, m3, mb⟩ := D
  have u0 : 0 < 1 - θ := by linarith
  have L1 : 1 ≤ L := le_trans (by rw [le_div_iff₀ p0]; linarith) hL
  have cg := mx_chan c1 c3' t0.le t1.le
  have τ0 : 0 ≤ τ := (integral_nonneg fun q => tlf_nn ch.nn K _ _).trans hτ.2
  have ε0 : 0 < ε := t0.trans_le te
  have mVh := Vt_meas ch.meas p
  have mVg := Vt_meas cg.meas p
  have q1 := lw_prob c1 p0.le p1.le
  have q2 := lw_prob c2 p0.le p1.le
  have q3 := lw_prob c3' p0.le p1.le
  have mR := Rc_meas ch.meas p
  have mR' := Rc_meas cg.meas p
  have mR1 := Rc_meas c1.meas p
  set H := mx θ f1 f2 with hH
  set G := mx θ f1 f3 with hG
  have s : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by rw [← ENNReal.ofReal_add u0.le t0.le, sub_add_cancel, ENNReal.ofReal_one]
  have mD : Measurable fun q : S × ℝ => (Vt H p q, Vt G p q) := mVh.prodMk mVg
  have p2 : IsProbabilityMeasure ((lw π f2 p).map (Vt H p)) := Measure.isProbabilityMeasure_map mVh.aemeasurable
  have p3 : IsProbabilityMeasure ((lw π f3 p).map (Vt G p)) := Measure.isProbabilityMeasure_map mVg.aemeasurable
  have p4 : IsProbabilityMeasure ((lw π f1 p).map fun q => (Vt H p q, Vt G p q)) := Measure.isProbabilityMeasure_map mD.aemeasurable
  -- tails of the common part
  have tl1 : Mb (π.prod g1) (fun q : S × ℝ => (1 - θ) * tlf K f1 q.1 q.2) τ := by
    refine Mb.mono hτ ((tlf_meas c1.meas K).const_mul _).aestronglyMeasurable (Eventually.of_forall fun q => mul_nonneg u0.le (tlf_nn c1.nn _ _ _)) (Eventually.of_forall fun q => ?_)
    have := mul_nonneg (mul_nonneg t0.le (sq_nonneg q.2)) (c2.nn q.1 q.2)
    simp only [tlf, hH, mx]
    split_ifs
    · linarith
    · simp
  have tlG : Mb (π.prod g1) (fun q : S × ℝ => tlf K G q.1 q.2) (τ + θ * M3) := by
    refine Mb.mono (tl1.add ((c3'.m2_mb b3).cmul t0.le)) (tlf_meas cg.meas K).aestronglyMeasurable (Eventually.of_forall fun q => tlf_nn cg.nn _ _ _) (Eventually.of_forall fun q => ?_)
    have := mul_nonneg (mul_nonneg t0.le (sq_nonneg q.2)) (c3'.nn q.1 q.2)
    simp only [tlf, m2f, hG, mx]
    split_ifs
    · linarith
    · linarith
  have s1 : Mb (π.prod g1) (fun q : S × ℝ => (1 - θ) * sm (tlf K f1) p q.1 q.2) τ := by
    have e : (fun q : S × ℝ => (1 - θ) * sm (tlf K f1) p q.1 q.2) = fun q : S × ℝ => sm (fun m x => (1 - θ) * tlf K f1 m x) p q.1 q.2 := by funext q; exact (integral_const_mul _ _).symm
    rw [e]; exact sm_mb ((tlf_meas c1.meas K).const_mul _) tl1 p0.le p1.le
  have o {f : S → ℝ → ℝ} (c : Chan π f) : Mb (π.prod g1) (fun q : S × ℝ => θ * sm f p q.1 q.2) (θ * 1) := (sm_mb c.meas ⟨c.int, c.one.le⟩ p0.le p1.le).cmul t0.le
  -- common part
  have part1 {f : S → ℝ → ℝ} {M : ℝ} (c : Chan π f) (b : Mb (markLaw π f) (fun p => p.2 ^ 2) M) :
      ENNReal.ofReal (1 - θ) * ∫⁻ q, ENNReal.ofReal (4 * L ^ 2 * (Rc (mx θ f1 f) p q.1 q.2 - Rc f1 p q.1 q.2) ^ 2) ∂(lw π f1 p) ≤ ENNReal.ofReal (4 * L ^ 2 * (2 * (θ * M) + 2 * (K * (θ * 1) + τ))) := by
    have mm := Rc_meas (mx_chan c1 c t0.le t1.le).meas p
    refine lw_le c1.meas c1.nn u0.le (((mm.sub mR1).pow_const 2).const_mul _) ?_
      (((((sm_mb (m2f_meas c.meas) (c.m2_mb b) p0.le p1.le).cmul t0.le).cmul (a := 2) (by norm_num)).add ((((o c).cmul hK).add s1).cmul (a := 2) (by norm_num))).cmul (a := 4 * L ^ 2) (by positivity)) fun q => by positivity
    filter_upwards [c1.gp K p0.le p1.le, c.gp K p0.le p1.le] with q a a'
    have := mul_le_mul_of_nonneg_left (rc_diff a a' c1.nn c.nn hK t0.le t1) (by positivity : 0 ≤ 4 * L ^ 2)
    linarith
  -- remainder
  have part2 {f k : S → ℝ → ℝ} {M τ' : ℝ} (c : Chan π f) (ck : Chan π k) (b : Mb (markLaw π f) (fun p => p.2 ^ 2) M) (hk : ∀ᵐ q : S × ℝ ∂(π.prod g1), θ * sm f p q.1 q.2 ≤ sm k p q.1 q.2)
      (hτ' : Mb (π.prod g1) (fun q : S × ℝ => tlf K k q.1 q.2) τ') :
      ENNReal.ofReal θ * ∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc k p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f p) ≤ ENNReal.ofReal (6 * L ^ 2 * ((K * (θ * 1) + τ') + θ * (2 * M + 2))) := by
    have mm := Rc_meas ck.meas p
    refine lw_le c.meas c.nn t0.le (((mm.pow_const 2).add (measurable_snd.pow_const 2)).const_mul _) ?_
      (((((o c).cmul hK).add (sm_mb (tlf_meas ck.meas K) hτ' p0.le p1.le)).add ((score_sq c p0.le p1.le b).cmul t0.le)).cmul (a := 6 * L ^ 2) (by positivity)) fun q => by positivity
    filter_upwards [ck.gp K p0.le p1.le, hk] with q a a'
    have := mul_le_mul_of_nonneg_left (a.sq ck.nn hK (mul_nonneg t0.le (sm_nn c.nn _ _ _)) a') (by positivity : 0 ≤ 6 * L ^ 2)
    linarith
  have dom {f : S → ℝ → ℝ} (c : Chan π f) : ∀ᵐ q : S × ℝ ∂(π.prod g1), θ * sm f p q.1 q.2 ≤ sm (mx θ f1 f) p q.1 q.2 := by
    filter_upwards [c1.gp K p0.le p1.le, c.gp K p0.le p1.le] with q a a'
    rw [(a.smx a').1]; exact le_add_of_nonneg_left (mul_nonneg u0.le (sm_nn c1.nn _ _ _))
  have A1 := part1 c2 b2
  have A2 := part1 c3' b3
  have A3 := part2 c2 ch b2 (dom c2) hτ
  have A4 := part2 c3' cg b3 (dom c3') tlG
  -- the coupling
  refine ⟨ENNReal.ofReal (1 - θ) • (lw π f1 p).map (fun q => (Vt H p q, Vt G p q)) + ENNReal.ofReal θ • ((lw π f2 p).map (Vt H p)).prod ((lw π f3 p).map (Vt G p)), ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact s
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, Measure.map_map measurable_fst mD, Measure.map_fst_prod, measure_univ, one_smul, nv, mx_mk c1 c2 p0.le p1.le t0.le t1.le mVh]; rfl
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, Measure.map_map measurable_snd mD, Measure.map_snd_prod, measure_univ, one_smul, nv, mx_mk c1 c3' p0.le p1.le t0.le t1.le mVg]; rfl
  have mc := c3_meas (S := S)
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  have B1 : ENNReal.ofReal (1 - θ) * ∫⁻ q, c3 q.1 q.2 ∂((lw π f1 p).map fun q => (Vt H p q, Vt G p q)) ≤
      ENNReal.ofReal (4 * L ^ 2 * (2 * (θ * M2) + 2 * (K * (θ * 1) + τ))) + ENNReal.ofReal (4 * L ^ 2 * (2 * (θ * M3) + 2 * (K * (θ * 1) + τ))) := by
    refine le_trans ?_ (add_le_add A1 A2)
    have mA : Measurable fun q : S × ℝ => ENNReal.ofReal (4 * L ^ 2 * (Rc H p q.1 q.2 - Rc f1 p q.1 q.2) ^ 2) := (((mR.sub mR1).pow_const 2).const_mul _).ennreal_ofReal
    rw [← mul_add, ← lintegral_add_left mA, lintegral_map mc mD]
    refine mul_le_mul_right (lintegral_mono fun q => ?_) _
    refine (c3_diag p0 p1 hL hL' q (Rc f1 p q.1 q.2)).trans (le_of_eq ?_)
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  have B2 : ENNReal.ofReal θ * ∫⁻ q, c3 q.1 q.2 ∂(((lw π f2 p).map (Vt H p)).prod ((lw π f3 p).map (Vt G p))) ≤
      ENNReal.ofReal θ + (ENNReal.ofReal (6 * L ^ 2 * ((K * (θ * 1) + τ) + θ * (2 * M2 + 2))) + ENNReal.ofReal (6 * L ^ 2 * ((K * (θ * 1) + (τ + θ * M3)) + θ * (2 * M3 + 2)))) := by
    refine le_trans ?_ (add_le_add le_rfl (add_le_add A3 A4))
    have mA : Measurable fun q : S × ℝ => ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1 q.2 ^ 2 + q.2 ^ 2)) := (((mR.pow_const 2).add (measurable_snd.pow_const 2)).const_mul _).ennreal_ofReal
    have mB : Measurable fun q : S × ℝ => ENNReal.ofReal (6 * L ^ 2 * (Rc G p q.1 q.2 ^ 2 + q.2 ^ 2)) := (((mR'.pow_const 2).add (measurable_snd.pow_const 2)).const_mul _).ennreal_ofReal
    rw [Measure.map_prod_map _ _ mVh mVg, lintegral_map mc (mVh.prodMap mVg)]
    have e : ∫⁻ q : (S × ℝ) × (S × ℝ), (1 + (ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1.1 q.1.2 ^ 2 + q.1.2 ^ 2)) + ENNReal.ofReal (6 * L ^ 2 * (Rc G p q.2.1 q.2.2 ^ 2 + q.2.2 ^ 2)))) ∂((lw π f2 p).prod (lw π f3 p)) =
        1 + (∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f2 p) + ∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc G p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f3 p)) := by
      have mA' : Measurable fun q : (S × ℝ) × (S × ℝ) => ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1.1 q.1.2 ^ 2 + q.1.2 ^ 2)) := mA.comp measurable_fst
      rw [lintegral_add_left measurable_const, lintegral_add_left mA', lintegral_const, measure_univ, mul_one]
      have x1 := (measurePreserving_fst (μ := lw π f2 p) (ν := lw π f3 p)).lintegral_comp mA
      have x2 := (measurePreserving_snd (μ := lw π f2 p) (ν := lw π f3 p)).lintegral_comp mB
      rw [x1, x2]
    have e' : ENNReal.ofReal θ + (ENNReal.ofReal θ * ∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f2 p) + ENNReal.ofReal θ * ∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc G p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f3 p)) =
        ENNReal.ofReal θ * (1 + (∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc H p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f2 p) + ∫⁻ q, ENNReal.ofReal (6 * L ^ 2 * (Rc G p q.1 q.2 ^ 2 + q.2 ^ 2)) ∂(lw π f3 p))) := by ring
    rw [e', ← e]
    refine mul_le_mul_right (lintegral_mono fun q => ?_) _
    refine (c3_off p0 p1 hL hL' q.1 q.2).trans (le_of_eq ?_)
    rw [mul_add, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
  refine (add_le_add B1 B2).trans ?_
  have x0 := mul_nonneg hK t0.le
  have x2 := mul_nonneg t0.le m2
  have x3 := mul_nonneg t0.le m3
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add t0.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have l2 : 1 ≤ L ^ 2 := one_le_pow₀ L1
  have k1 : K * θ ≤ K * ε := mul_le_mul_of_nonneg_left te hK
  have r1 : θ ≤ L ^ 2 * ε := by nlinarith
  have r2 : 4 * (2 * (θ * M2) + 2 * (K * (θ * 1) + τ)) + 4 * (2 * (θ * M3) + 2 * (K * (θ * 1) + τ)) + (6 * ((K * (θ * 1) + τ) + θ * (2 * M2 + 2)) + 6 * ((K * (θ * 1) + (τ + θ * M3)) + θ * (2 * M3 + 2))) ≤ 49 * (ε + K * ε + τ) := by
    nlinarith
  have r3 := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ L ^ 2)
  have : L ^ 2 * ε ≤ L ^ 2 * (ε + K * ε + τ) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hK ε0.le]) (by positivity)
  linarith
end Full
