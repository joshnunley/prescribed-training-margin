import Full.Tau
/-! The law of the marks of the determinant and the logarithm of the density of the conditional mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Law of `(1 - p) S'`. -/
def tau (π : Measure S) (h h1 h2 : S → ℝ → ℝ) (p : ℝ) : Measure ℝ := (noisyLaw π h p).map fun q => (1 - p) * sc1 h h1 h2 p q.1 (√p * q.2)

/-- Mean of `log (1 + (1 - p) S')`. -/
def lgx (π : Measure S) (h h1 h2 : S → ℝ → ℝ) (p : ℝ) : ℝ := lm π h p fun m u => Real.log (1 + (1 - p) * sc1 h h1 h2 p m u)

/-- Logarithm of the density of the conditional mean, in the scale of the hidden coordinate. -/
def lr (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (m : S) (w : ℝ) : ℝ :=
  Real.log (gm (h m) p (ri h h1 p m w)) + (w ^ 2 - ri h h1 p m w ^ 2) / (2 * p) - Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w))

theorem log_abs {c C x : ℝ} (c0 : 0 < c) (h1 : c ≤ x) (h2 : x ≤ C) : |Real.log x| ≤ lk c C := by
  have a1 := Real.log_le_log c0 h1
  have a2 := Real.log_le_log (c0.trans_le h1) h2
  unfold lk
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem xm_meas : Measurable fun q : S × ℝ => (1 - p) * sc1 h h1 h2 p q.1 (√p * q.2) :=
  ((T.sc1_meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, √p * q.2))).const_mul _

theorem tau_prob (ch : Chan π h) : IsProbabilityMeasure (tau π h h1 h2 p) := by
  have := noisy_prob ch p
  exact Measure.isProbabilityMeasure_map T.xm_meas.aemeasurable

theorem tau_int (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {φ : ℝ → ℝ} (mφ : Measurable φ) : ∫ x, φ x ∂(tau π h h1 h2 p) = lm π h p fun m u => φ ((1 - p) * sc1 h h1 h2 p m u) := by
  rw [tau, integral_map T.xm_meas.aemeasurable mφ.aestronglyMeasurable, lm_mean ch h0 hp]

/-- Range of the marks. -/
theorem x_rng (hp : p < 1) (h0 : 0 ≤ p) : ∃ K, 0 < K ∧ ∀ m u, c / C ≤ 1 + (1 - p) * sc1 h h1 h2 p m u ∧ |(1 - p) * sc1 h h1 h2 p m u| ≤ K := by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  refine ⟨K + 1, by linarith, fun m u => ⟨T.rg_slope hp m u, ?_⟩⟩
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  have := (hK p m).2.bd u
  nlinarith [abs_nonneg (sc1 h h1 h2 p m u)]

theorem tau_rng {K : ℝ} (hK : ∀ m u, c / C ≤ 1 + (1 - p) * sc1 h h1 h2 p m u ∧ |(1 - p) * sc1 h h1 h2 p m u| ≤ K) :
    ∀ᵐ x ∂(tau π h h1 h2 p), c / C ≤ 1 + x ∧ |x| ≤ K := by
  rw [tau, ae_map_iff T.xm_meas.aemeasurable (by measurability)]
  exact Eventually.of_forall fun q => hK _ _

theorem ratio_pos [Nonempty S] : 0 < c / C := by
  obtain ⟨m⟩ := ‹Nonempty S›
  exact div_pos T.pos (T.pos.trans_le ((T.lo m 0).trans ((le_abs_self _).trans ((T.bl m).bd 0))))

theorem tau_sq (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) : ∫ x, x ^ 2 ∂(tau π h h1 h2 p) ≤ l := by
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  have := (T.order ch hl hu hp).2
  rw [T.tau_int ch hp.le p1.le (by fun_prop)]
  have e : (lm π h p fun m u => ((1 - p) * sc1 h h1 h2 p m u) ^ 2) = (1 - p) ^ 2 * lm π h p fun m u => sc1 h h1 h2 p m u ^ 2 := by
    rw [lm, lm, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)
  rw [e]
  calc _ ≤ (1 - p) ^ 2 * (l / (1 - p) ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = l := by field_simp

/-- **First identity.** The constant in the limit equation of the posterior mean. -/
theorem kap (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) :
    (1 - p) * (lm π h p fun m u => sc h h1 p m u * rg h h1 p m u) = p * (l + ∫ x, x ∂(tau π h h1 h2 p)) := by
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  have b1 (m : S) (u : ℝ) := (hK p m).1.bd u
  have i1 := T.nl_int ch hp.le p1.le (ψ := fun m u => u * sc h h1 p m u) (B := K) (measurable_snd.mul (T.sc_meas p)) fun m u => by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (b1 m u) (abs_nonneg u)
    nlinarith [mul_nonneg K0 (sq_nonneg (|u| - 1)), sq_abs u, mul_nonneg K0 (sq_nonneg u)]
  have i2 := T.nl_int ch hp.le p1.le (ψ := fun m u => sc h h1 p m u ^ 2) ((T.sc_meas p).pow_const 2) (B := K ^ 2) (fun m u => by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (b1 m u) 2).trans (by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg u)]))
  have e1 : (lm π h p fun m u => sc h h1 p m u * rg h h1 p m u) = lm π h p (fun m u => u * sc h h1 p m u) + (1 - p) * lm π h p (fun m u => sc h h1 p m u ^ 2) := by
    rw [lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, ← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only [rg]; ring)
  have e2 : (lm π h p fun m u => (1 - p) * sc1 h h1 h2 p m u) = (1 - p) * lm π h p fun m u => sc1 h h1 h2 p m u := by
    rw [lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, ← integral_const_mul]
  rw [e1, T.lm_u ch hp.le p1.le, (T.order ch hl hu hp).1, T.tau_int ch hp.le p1.le (φ := fun x => x) measurable_id, e2]
  field_simp; ring

/-- **Second identity.** Mean of the logarithm of the density of the conditional mean. -/
theorem lr_mean (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) :
    (lm π h p fun m u => lr h h1 h2 p m (rg h h1 p m u)) = Psi π h p + l * (1 + p) / 2 + ∫ x, x ∂(tau π h h1 h2 p) - ∫ x, Real.log (1 + x) ∂(tau π h h1 h2 p) := by
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  have := ch.prob
  have pn := noisy_prob ch p
  obtain ⟨m₀⟩ := mark_nonempty π
  have : Nonempty S := ⟨m₀⟩
  have r0 := T.ratio_pos
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  obtain ⟨X, X0, hX⟩ := T.x_rng p1 hp.le
  have b1 (m : S) (u : ℝ) := (hK p m).1.bd u
  have i1 := T.nl_int ch hp.le p1.le (ψ := fun m u => u * sc h h1 p m u) (B := K) (measurable_snd.mul (T.sc_meas p)) fun m u => by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (b1 m u) (abs_nonneg u)
    nlinarith [mul_nonneg K0 (sq_nonneg (|u| - 1)), sq_abs u, mul_nonneg K0 (sq_nonneg u)]
  have i2 := T.nl_int ch hp.le p1.le (ψ := fun m u => sc h h1 p m u ^ 2) ((T.sc_meas p).pow_const 2) (B := K ^ 2) (fun m u => by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (b1 m u) 2).trans (by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg u)]))
  have mg := gmm_meas T.m0 p
  have i3 := T.nl_int ch hp.le p1.le (ψ := fun m u => Real.log (gm (h m) p u)) (Real.measurable_log.comp mg) (B := lk c C) (fun m u => by
    have := log_abs T.pos (T.gm_rng m p u).1 (T.gm_rng m p u).2
    nlinarith [mul_nonneg (lk_nn c C) (sq_nonneg u)])
  have i4 := T.nl_int ch hp.le p1.le (ψ := fun m u => Real.log (1 + (1 - p) * sc1 h h1 h2 p m u)) (Real.measurable_log.comp (((T.sc1_meas p).const_mul _).const_add 1)) (B := |Real.log (c / C)| + X) (fun m u => by
    have x1 := hX m u
    have p0 := r0.trans_le x1.1
    have a1 := Real.log_le_log r0 x1.1
    have a2 := Real.log_le_sub_one_of_pos p0
    have a3 := (abs_le.mp x1.2).2
    have : |Real.log (1 + (1 - p) * sc1 h h1 h2 p m u)| ≤ |Real.log (c / C)| + X := by
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log (c / C)); linarith
      · have := abs_nonneg (Real.log (c / C)); linarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ |Real.log (c / C)| + X) (sq_nonneg u)])
  have e0 : (lm π h p fun m u => Real.log (gm (h m) p u)) = Psi π h p := by
    have g0 (q : S × ℝ) := T.gm_pos p q.1 (√p * q.2)
    have mt : Measurable fun q : S × ℝ => (q.1, √p * q.2) := by fun_prop
    have j1 : Integrable (fun q : S × ℝ => gm (h q.1) p (√p * q.2)) (π.prod g1) := Integrable.of_bound (mg.comp mt).aestronglyMeasurable C (Eventually.of_forall fun q => (gm_bl (T.bl q.1) p).bd _)
    have o1 : ∫ q : S × ℝ, gm (h q.1) p (√p * q.2) ∂(π.prod g1) = 1 := by
      have := lm_mean ch hp.le p1.le (fun _ _ => 1)
      simpa [lm] using this
    have j3 := ch.psi_int hp.le p1.le
    have j4 : Integrable (fun q : S × ℝ => gm (h q.1) p (√p * q.2) - 1) (π.prod g1) := j1.sub (integrable_const 1)
    rw [ch.psi_eq hp.le p1.le, lm]
    have : ∀ q : S × ℝ, gm (h q.1) p (√p * q.2) * Real.log (gm (h q.1) p (√p * q.2)) = klFun (gm (h q.1) p (√p * q.2)) + (gm (h q.1) p (√p * q.2) - 1) := fun q => by rw [klFun]; ring
    rw [integral_congr_ae (Eventually.of_forall this), integral_add j3 j4, integral_sub j1 (integrable_const 1), o1]
    simp
  have e1 : (lm π h p fun m u => lr h h1 h2 p m (rg h h1 p m u)) = Psi π h p + ((1 - p) / p * lm π h p (fun m u => u * sc h h1 p m u) + (1 - p) ^ 2 / (2 * p) * lm π h p (fun m u => sc h h1 p m u ^ 2)) - lgx π h h1 h2 p := by
    rw [← e0, lgx, lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _), ← integral_add i3 ((i1.const_mul _).fun_add (i2.const_mul _)), ← integral_sub (i3.fun_add ((i1.const_mul _).fun_add (i2.const_mul _))) i4]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [lr, T.ri_rg p1]
    simp only [rg]
    field_simp; ring
  have e2 : (lm π h p fun m u => (1 - p) * sc1 h h1 h2 p m u) = (1 - p) * lm π h p fun m u => sc1 h h1 h2 p m u := by
    rw [lm_mean ch hp.le p1.le, lm_mean ch hp.le p1.le, ← integral_const_mul]
  rw [e1, T.lm_u ch hp.le p1.le, (T.order ch hl hu hp).1, T.tau_int ch hp.le p1.le (φ := fun x => x) measurable_id, T.tau_int ch hp.le p1.le (φ := fun x => Real.log (1 + x)) (by fun_prop), e2, lgx]
  field_simp; ring

/-- **The constants cancel.** -/
theorem const_zero (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) :
    Jp (Psi π h) l 0 p - (lm π h p fun m u => lr h h1 h2 p m (rg h h1 p m u)) + Vl (tau π h h1 h2 p) l + l / 2 * (1 + Real.log (p / (l ^ 2 * p * (1 - p)))) = 0 := by
  have q0 : 0 < 1 - p := by linarith [hu.mem.2]
  rw [T.lr_mean ch hl hu hp, Jp, Vl, Real.log_div hp.ne' (by positivity), Real.log_mul (by positivity) q0.ne', Real.log_mul (by positivity) hp.ne', Real.log_pow]
  push_cast; ring

end Smo
end Full
