import Full.Nu1
import Full.Glue
/-! Couplings of the scalar laws of two nearby channels. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {F f f1 f2 f3 g h : S → ℝ → ℝ} {p θ K M ε : ℝ}

/-- Law of mark and score. -/
def lw (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measure (S × ℝ) := (π.prod g1).withDensity fun q => ENNReal.ofReal (sm h p q.1 q.2)
/-- Mark, fitted value `ζ = E[G | M, B] / √p` and `F = p / (1 - p) (ζ - B)`. -/
def Vt (h : S → ℝ → ℝ) (p : ℝ) (q : S × ℝ) : S × ℝ × ℝ := (q.1, Rc h p q.1 q.2 / √p, p / (1 - p) * (Rc h p q.1 q.2 / √p - q.2))
/-- Law of `(M, ζ, F)`. -/
def nv (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measure (S × ℝ × ℝ) := (lw π h p).map (Vt h p)
/-- Cost of a pair of triples. -/
def c3 (a b : S × ℝ × ℝ) : ℝ≥0∞ := dc a.1 b.1 + ENNReal.ofReal ((a.2.1 - b.2.1) ^ 2) + ENNReal.ofReal ((a.2.2 - b.2.2) ^ 2)
/-- Two laws of triples are close. -/
def Cl (μ ν : Measure (S × ℝ × ℝ)) (ε : ℝ) : Prop :=
  ∃ Γ : Measure ((S × ℝ × ℝ) × (S × ℝ × ℝ)), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = μ ∧ Γ.map Prod.snd = ν ∧ ∫⁻ q, c3 q.1 q.2 ∂Γ ≤ ENNReal.ofReal ε

theorem sm_meas' (mF : Measurable (Function.uncurry F)) (p : ℝ) : Measurable fun q : S × ℝ => sm F p q.1 q.2 := sm_meas mF p
theorem Rc_meas (mh : Measurable (Function.uncurry h)) (p : ℝ) : Measurable fun q : S × ℝ => Rc h p q.1 q.2 := (sm_meas' (m1f_meas mh) p).div (sm_meas' mh p)
theorem Vt_meas (mh : Measurable (Function.uncurry h)) (p : ℝ) : Measurable (Vt h p) := by
  have := Rc_meas mh p
  exact measurable_fst.prodMk ((this.div_const _).prodMk (((this.div_const _).sub measurable_snd).const_mul _))

theorem lw_lint (mh : Measurable (Function.uncurry h)) {G : S × ℝ → ℝ≥0∞} (mG : Measurable G) : ∫⁻ q, G q ∂(lw π h p) = ∫⁻ q : S × ℝ, ENNReal.ofReal (sm h p q.1 q.2) * G q ∂(π.prod g1) :=
  lintegral_withDensity_eq_lintegral_mul _ (sm_meas' mh p).ennreal_ofReal mG

theorem lw_prob (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (lw π h p) := by
  have := ch.prob
  obtain ⟨-, i, e⟩ := sm_ib ch.meas ch.int h0 h1
  refine ⟨?_⟩
  rw [lw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun q => sm_nn ch.nn p q.1 q.2), e,
    show ∫ q : S × ℝ, h q.1 q.2 ∂(π.prod g1) = 1 from ch.one, ENNReal.ofReal_one]

theorem lw_mx (c1 : Chan π f1) (c2 : Chan π f2) (h0 : 0 ≤ p) (h1 : p ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    lw π (mx θ f1 f2) p = ENNReal.ofReal (1 - θ) • lw π f1 p + ENNReal.ofReal θ • lw π f2 p := by
  have e : lw π (mx θ f1 f2) p = (π.prod g1).withDensity fun q => ENNReal.ofReal (1 - θ) * ENNReal.ofReal (sm f1 p q.1 q.2) + ENNReal.ofReal θ * ENNReal.ofReal (sm f2 p q.1 q.2) := by
    refine withDensity_congr_ae ?_
    filter_upwards [c1.gp 0 h0 h1, c2.gp 0 h0 h1] with q a b
    rw [(a.smx b).1, ENNReal.ofReal_add (mul_nonneg (by linarith) (sm_nn c1.nn _ _ _)) (mul_nonneg t0 (sm_nn c2.nn _ _ _)), ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul t0]
  rw [e]
  have a1 := (sm_meas' c1.meas p).ennreal_ofReal
  have a2 := (sm_meas' c2.meas p).ennreal_ofReal
  have := withDensity_add_left (μ := π.prod g1) (a1.const_mul (ENNReal.ofReal (1 - θ))) (fun q : S × ℝ => ENNReal.ofReal θ * ENNReal.ofReal (sm f2 p q.1 q.2))
  refine this.trans ?_
  have b1 := withDensity_smul (μ := π.prod g1) (ENNReal.ofReal (1 - θ)) a1
  have b2 := withDensity_smul (μ := π.prod g1) (ENNReal.ofReal θ) a2
  exact congrArg₂ (· + ·) b1 b2

theorem lw_le (mh : Measurable (Function.uncurry h)) (n0 : ∀ m x, 0 ≤ h m x) {G Φ : S × ℝ → ℝ} {B a : ℝ} (ha : 0 ≤ a) (mG : Measurable G) (hG : ∀ᵐ q : S × ℝ ∂(π.prod g1), a * sm h p q.1 q.2 * G q ≤ Φ q)
    (hΦ : Mb (π.prod g1) Φ B) (G0 : ∀ q, 0 ≤ G q) : ENNReal.ofReal a * ∫⁻ q, ENNReal.ofReal (G q) ∂(lw π h p) ≤ ENNReal.ofReal B := by
  have Φ0 : ∀ᵐ q ∂(π.prod g1), 0 ≤ Φ q := by filter_upwards [hG] with q hq; exact (mul_nonneg (mul_nonneg ha (sm_nn n0 _ _ _)) (G0 q)).trans hq
  have m : Measurable fun q : S × ℝ => ENNReal.ofReal (sm h p q.1 q.2) * ENNReal.ofReal (G q) := (sm_meas' mh p).ennreal_ofReal.mul mG.ennreal_ofReal
  rw [lw_lint mh mG.ennreal_ofReal, ← lintegral_const_mul _ m]
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (Φ q) ∂(π.prod g1) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG] with q hq
        rw [← ENNReal.ofReal_mul (sm_nn n0 _ _ _), ← ENNReal.ofReal_mul ha, ← mul_assoc]; exact ENNReal.ofReal_le_ofReal hq
    _ = ENNReal.ofReal (∫ q, Φ q ∂(π.prod g1)) := (ofReal_integral_eq_lintegral_ofReal hΦ.1 Φ0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hΦ.2

/-- Averages of smoothed functions. -/
theorem sm_mb [IsProbabilityMeasure π] (mF : Measurable (Function.uncurry F)) {B : ℝ} (hF : Mb (π.prod g1) (fun q : S × ℝ => F q.1 q.2) B) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Mb (π.prod g1) (fun q : S × ℝ => sm F p q.1 q.2) B := by
  obtain ⟨-, i, e⟩ := sm_ib mF hF.1 h0 h1
  exact ⟨i, e.le.trans hF.2⟩

/-- Cost on the common part. -/
theorem c3_diag {L : ℝ} (p0 : 0 < p) (p1 : p < 1) (hL : 1 / p ≤ L) (hL' : 1 / (1 - p) ≤ L) (q : S × ℝ) (r : ℝ) :
    c3 (Vt h p q) (Vt g p q) ≤ ENNReal.ofReal (4 * L ^ 2 * ((Rc h p q.1 q.2 - r) ^ 2 + (Rc g p q.1 q.2 - r) ^ 2)) := by
  have q0 : 0 < 1 - p := by linarith
  have L1 : 1 ≤ L := le_trans (by rw [le_div_iff₀ p0]; linarith) hL
  have s0 := Real.sqrt_pos.mpr p0
  have s2 := Real.sq_sqrt p0.le
  simp only [c3, Vt, dc_self, zero_add]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := Rc h p q.1 q.2
  set b := Rc g p q.1 q.2
  have e1 : (a / √p - b / √p) ^ 2 = 1 / p * (a - b) ^ 2 := by rw [← sub_div, div_pow, s2]; ring
  have e2 : (p / (1 - p) * (a / √p - q.2) - p / (1 - p) * (b / √p - q.2)) ^ 2 = p * (1 / (1 - p)) ^ 2 * (a - b) ^ 2 := by
    have : p / (1 - p) * (a / √p - q.2) - p / (1 - p) * (b / √p - q.2) = p / (1 - p) * (a / √p - b / √p) := by ring
    rw [this, mul_pow, e1]; field_simp
  rw [e1, e2, ← add_mul]
  have c1 : 1 / p + p * (1 / (1 - p)) ^ 2 ≤ 2 * L ^ 2 := by
    have a1 : (1 / (1 - p)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL' 2
    have a2 : p * (1 / (1 - p)) ^ 2 ≤ 1 * L ^ 2 := mul_le_mul p1.le a1 (by positivity) zero_le_one
    nlinarith
  have c2 : (a - b) ^ 2 ≤ 2 * ((a - r) ^ 2 + (b - r) ^ 2) := by nlinarith [sq_nonneg (a - r + (b - r))]
  calc _ ≤ 2 * L ^ 2 * (2 * ((a - r) ^ 2 + (b - r) ^ 2)) := mul_le_mul c1 c2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Cost of two arbitrary points. -/
theorem c3_off {L : ℝ} (p0 : 0 < p) (p1 : p < 1) (hL : 1 / p ≤ L) (hL' : 1 / (1 - p) ≤ L) (q q' : S × ℝ) :
    c3 (Vt h p q) (Vt g p q') ≤ ENNReal.ofReal (1 + 6 * L ^ 2 * ((Rc h p q.1 q.2 ^ 2 + q.2 ^ 2) + (Rc g p q'.1 q'.2 ^ 2 + q'.2 ^ 2))) := by
  have q0 : 0 < 1 - p := by linarith
  have L1 : 1 ≤ L := le_trans (by rw [le_div_iff₀ p0]; linarith) hL
  have s2 := Real.sq_sqrt p0.le
  have key (a b : ℝ) : 2 * (a / √p) ^ 2 + 2 * (p / (1 - p) * (a / √p - b)) ^ 2 ≤ 6 * L ^ 2 * (a ^ 2 + b ^ 2) := by
    have e1 : (a / √p) ^ 2 = 1 / p * a ^ 2 := by rw [div_pow, s2]; ring
    have a1 : 1 / p * a ^ 2 ≤ L ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a)
    have a0 : (1 / (1 - p)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL' 2
    have a2 : (p / (1 - p) * (a / √p - b)) ^ 2 ≤ L ^ 2 * (2 * a ^ 2 + 2 * b ^ 2) := by
      have e2 : (p / (1 - p) * (a / √p - b)) ^ 2 = (1 / (1 - p)) ^ 2 * (p ^ 2 * (a / √p - b) ^ 2) := by ring
      rw [e2]
      refine mul_le_mul a0 ?_ (by positivity) (by positivity)
      have : p ^ 2 * (a / √p - b) ^ 2 ≤ p ^ 2 * (2 * (a / √p) ^ 2 + 2 * b ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a / √p + b)]) (sq_nonneg p)
      have e3 : p ^ 2 * (2 * (a / √p) ^ 2 + 2 * b ^ 2) = p * (2 * a ^ 2) + p ^ 2 * (2 * b ^ 2) := by rw [e1]; field_simp
      have b1 : p * (2 * a ^ 2) ≤ 2 * a ^ 2 := mul_le_of_le_one_left (by positivity) p1.le
      have b2 : p ^ 2 * (2 * b ^ 2) ≤ 2 * b ^ 2 := mul_le_of_le_one_left (by positivity) (by nlinarith)
      linarith
    rw [e1]; nlinarith
  have k1 := key (Rc h p q.1 q.2) q.2
  have k2 := key (Rc g p q'.1 q'.2) q'.2
  unfold c3
  refine (add_le_add (add_le_add (dc_le _ _) le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Vt]
  set a := Rc h p q.1 q.2 / √p
  set b := Rc g p q'.1 q'.2 / √p
  set a' := p / (1 - p) * (a - q.2)
  set b' := p / (1 - p) * (b - q'.2)
  nlinarith [sq_nonneg (a + b), sq_nonneg (a' + b')]

theorem c3_meas [MeasurableEq S] : Measurable fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => c3 q.1 q.2 := by
  have : Measurable fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => dc q.1.1 q.2.1 := dc_meas.comp (by fun_prop : Measurable fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => (q.1.1, q.2.1))
  exact (this.add (by fun_prop)).add (by fun_prop)
end Full
