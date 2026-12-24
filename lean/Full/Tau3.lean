import Full.Tau2
/-! Regularity of the density of the conditional mean, and the change of variables behind it. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem log_lip {a x y : ℝ} (a0 : 0 < a) (hx : a ≤ x) (hy : a ≤ y) : |Real.log x - Real.log y| ≤ a⁻¹ * |x - y| := by
  have key {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) : Real.log x - Real.log y ≤ a⁻¹ * |x - y| := by
    have x0 := a0.trans_le hx
    have y0 := a0.trans_le hy
    rw [← Real.log_div x0.ne' y0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
    have : x / y - 1 = y⁻¹ * (x - y) := by field_simp
    rw [this]
    calc y⁻¹ * (x - y) ≤ y⁻¹ * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr y0).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ a0 hy) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := key hy hx; rw [abs_sub_comm] at this; linarith
  · exact key hx hy

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem ri_abs (hp : p < 1) (h0 : 0 ≤ p) : ∃ K, 0 ≤ K ∧ ∀ m w, |ri h h1 p m w| ≤ |w| + K := by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  refine ⟨K, K0, fun m w => ?_⟩
  have a1 := T.rg_ri (p := p) m w
  unfold rg at a1
  have a2 := (hK p m).1.bd (ri h h1 p m w)
  have h3 : ri h h1 p m w = w - (1 - p) * sc h h1 p m (ri h h1 p m w) := by linarith
  rw [h3]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
  nlinarith [abs_nonneg (sc h h1 p m (ri h h1 p m w))]

/-- The logarithm of the density grows at most quadratically. -/
theorem lr_qd (hp : p < 1) (h0 : 0 < p) : ∃ K L, Qd (lr h h1 h2 p) K L := by
  by_cases hS : Nonempty S
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, fun m => (hS ⟨m⟩).elim, fun m => (hS ⟨m⟩).elim, by
      have : IsEmpty S := not_nonempty_iff.mp hS
      exact measurable_of_empty _⟩
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  obtain ⟨R, R0, hR⟩ := T.ri_abs hp h0.le
  obtain ⟨X, X0, hX⟩ := T.x_rng hp h0.le
  have r0 := T.ratio_pos
  have c0 := T.pos
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨m₀⟩ := hS
  have Λ0 := (T.bl m₀).nn'
  obtain ⟨a, ha⟩ : ∃ a, a = C / c := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha, ← inv_div]; exact (inv_pos.mpr r0).le
  have lip (m : S) (w w' : ℝ) : |ri h h1 p m w - ri h h1 p m w'| ≤ a * |w - w'| := by rw [ha]; exact T.ri_lip hp m w w'
  have mr := T.ri_meas hp
  have ms := T.sc1_meas p
  have mg := gmm_meas T.m0 p
  have mpair : Measurable fun q : S × ℝ => (q.1, ri h h1 p q.1 q.2) := measurable_fst.prodMk mr
  refine ⟨lk c C + R ^ 2 / (2 * p) + (|Real.log (c / C)| + X), c⁻¹ * (Λ * a) + (2 * p)⁻¹ * (1 + a * (1 + 2 * R)) + (c / C)⁻¹ * (K * a), by have := lk_nn c C; positivity, by positivity, fun m => ?_, fun m u w => ?_, ?_⟩
  · have x1 := hX m (ri h h1 p m 0)
    have p0 := r0.trans_le x1.1
    have a1 := Real.log_le_log r0 x1.1
    have a2 := Real.log_le_sub_one_of_pos p0
    have a3 := (abs_le.mp x1.2).2
    have b1 : |Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m 0))| ≤ |Real.log (c / C)| + X := by
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log (c / C)); linarith
      · have := abs_nonneg (Real.log (c / C)); linarith
    have b2 := log_abs T.pos (T.gm_rng m p (ri h h1 p m 0)).1 (T.gm_rng m p (ri h h1 p m 0)).2
    have b3 : |(0 ^ 2 - ri h h1 p m 0 ^ 2) / (2 * p)| ≤ R ^ 2 / (2 * p) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * p)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := hR m 0
      rw [abs_zero, zero_add] at this
      rw [zero_pow two_ne_zero, zero_sub, abs_neg, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    unfold lr
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b2 b3)) b1)
  · have b1 : |Real.log (gm (h m) p (ri h h1 p m u)) - Real.log (gm (h m) p (ri h h1 p m w))| ≤ c⁻¹ * (Λ * a) * |u - w| := by
      refine (log_lip c0 (T.gm_rng m p _).1 (T.gm_rng m p _).1).trans ?_
      have := ((gm_bl (T.bl m) p).lip (ri h h1 p m u) (ri h h1 p m w)).trans (mul_le_mul_of_nonneg_left (lip m u w) Λ0)
      calc _ ≤ c⁻¹ * (Λ * (a * |u - w|)) := mul_le_mul_of_nonneg_left this (inv_pos.mpr c0).le
        _ = _ := by ring
    have b2 : |Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m u)) - Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w))| ≤ (c / C)⁻¹ * (K * a) * |u - w| := by
      refine (log_lip r0 (hX m _).1 (hX m _).1).trans ?_
      have := ((hK p m).2.lip (ri h h1 p m u) (ri h h1 p m w)).trans (mul_le_mul_of_nonneg_left (lip m u w) K0)
      have e : 1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m u) - (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w)) = (1 - p) * (sc1 h h1 h2 p m (ri h h1 p m u) - sc1 h h1 h2 p m (ri h h1 p m w)) := by ring
      rw [e, abs_mul, abs_of_pos q0]
      have h3 : (1 - p) * |sc1 h h1 h2 p m (ri h h1 p m u) - sc1 h h1 h2 p m (ri h h1 p m w)| ≤ K * (a * |u - w|) := by
        nlinarith [abs_nonneg (sc1 h h1 h2 p m (ri h h1 p m u) - sc1 h h1 h2 p m (ri h h1 p m w))]
      calc _ ≤ (c / C)⁻¹ * (K * (a * |u - w|)) := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr r0).le
        _ = _ := by ring
    have b3 : |(u ^ 2 - ri h h1 p m u ^ 2) / (2 * p) - (w ^ 2 - ri h h1 p m w ^ 2) / (2 * p)| ≤ (2 * p)⁻¹ * (1 + a * (1 + 2 * R)) * ((1 + |u| + |w|) * |u - w|) := by
      have e : (u ^ 2 - ri h h1 p m u ^ 2) / (2 * p) - (w ^ 2 - ri h h1 p m w ^ 2) / (2 * p) = (2 * p)⁻¹ * ((u + w) * (u - w) - (ri h h1 p m u + ri h h1 p m w) * (ri h h1 p m u - ri h h1 p m w)) := by field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < (2 * p)⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      rw [abs_mul, abs_mul]
      have d0 := abs_nonneg (u - w)
      have t1 := mul_le_mul_of_nonneg_right (abs_add_le u w) d0
      have t2 : |ri h h1 p m u + ri h h1 p m w| ≤ (1 + 2 * R) * (1 + |u| + |w|) := by
        have := (abs_add_le _ _).trans (add_le_add (hR m u) (hR m w))
        nlinarith [mul_nonneg R0 (abs_nonneg u), mul_nonneg R0 (abs_nonneg w)]
      have t3 := mul_le_mul t2 (lip m u w) (abs_nonneg _) (by positivity)
      calc _ ≤ (|u| + |w|) * |u - w| + (1 + 2 * R) * (1 + |u| + |w|) * (a * |u - w|) := add_le_add t1 t3
        _ ≤ (1 + |u| + |w|) * |u - w| + (1 + 2 * R) * (1 + |u| + |w|) * (a * |u - w|) := by gcongr; linarith
        _ = _ := by ring
    have e : lr h h1 h2 p m u - lr h h1 h2 p m w = (Real.log (gm (h m) p (ri h h1 p m u)) - Real.log (gm (h m) p (ri h h1 p m w))) +
        ((u ^ 2 - ri h h1 p m u ^ 2) / (2 * p) - (w ^ 2 - ri h h1 p m w ^ 2) / (2 * p)) -
        (Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m u)) - Real.log (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w))) := by unfold lr; ring
    rw [e]
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b3)) b2)).trans ?_
    have d0 := abs_nonneg (u - w)
    have w1 : |u - w| ≤ (1 + |u| + |w|) * |u - w| := by nlinarith [mul_nonneg (abs_nonneg u) d0, mul_nonneg (abs_nonneg w) d0]
    have g1 := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ c⁻¹ * (Λ * a))
    have g2 := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ (c / C)⁻¹ * (K * a))
    calc _ ≤ c⁻¹ * (Λ * a) * ((1 + |u| + |w|) * |u - w|) + (2 * p)⁻¹ * (1 + a * (1 + 2 * R)) * ((1 + |u| + |w|) * |u - w|) + (c / C)⁻¹ * (K * a) * ((1 + |u| + |w|) * |u - w|) := add_le_add (add_le_add g1 le_rfl) g2
      _ = _ := by ring
  · have m1 : Measurable fun q : S × ℝ => Real.log (gm (h q.1) p (ri h h1 p q.1 q.2)) := Real.measurable_log.comp (mg.comp mpair)
    have m2 : Measurable fun q : S × ℝ => (q.2 ^ 2 - ri h h1 p q.1 q.2 ^ 2) / (2 * p) := ((measurable_snd.pow_const 2).sub (mr.pow_const 2)).div_const _
    have m3 : Measurable fun q : S × ℝ => Real.log (1 + (1 - p) * sc1 h h1 h2 p q.1 (ri h h1 p q.1 q.2)) := Real.measurable_log.comp (((ms.comp mpair).const_mul _).const_add 1)
    exact (m1.add m2).sub m3

/-- **Change of variables.** The density of the conditional mean. -/
theorem lr_cv (hp : p < 1) (h0 : 0 < p) (m : S) {G : ℝ → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lr h h1 h2 p m (√p * z))) * G z ∂g1 = ∫⁻ B, ENNReal.ofReal (gm (h m) p (√p * B)) * G ((√p)⁻¹ * rg h h1 p m (√p * B)) ∂g1 := by
  have : Nonempty S := ⟨m⟩
  have r0 := T.ratio_pos
  have s0 : 0 < √p := Real.sqrt_pos.mpr h0
  have s2 : √p ^ 2 = p := Real.sq_sqrt h0.le
  have hd (B : ℝ) : HasDerivAt (fun B => (√p)⁻¹ * rg h h1 p m (√p * B)) (1 + (1 - p) * sc1 h h1 h2 p m (√p * B)) B := by
    have := ((T.rg_deriv p m (√p * B)).comp B ((hasDerivAt_id B).const_mul √p)).const_mul (√p)⁻¹
    convert! this using 1; field_simp
  have dpos (B : ℝ) : 0 < 1 + (1 - p) * sc1 h h1 h2 p m (√p * B) := r0.trans_le (T.rg_slope hp m _)
  have inj : InjOn (fun B => (√p)⁻¹ * rg h h1 p m (√p * B)) univ := fun x _ y _ hxy => by
    have h1 := mul_left_cancel₀ (inv_pos.mpr s0).ne' hxy
    exact mul_left_cancel₀ s0.ne' ((T.rg_mono hp m).injective h1)
  have im : (fun B => (√p)⁻¹ * rg h h1 p m (√p * B)) '' univ = univ := by
    rw [image_univ]
    refine Function.Surjective.range_eq fun z => ?_
    obtain ⟨u, hu⟩ := T.rg_surj (p := p) m (√p * z)
    refine ⟨(√p)⁻¹ * u, ?_⟩
    rw [mul_inv_cancel_left₀ s0.ne', hu, inv_mul_cancel_left₀ s0.ne']
  have lg {F : ℝ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ z, F z ∂g1 = ∫⁻ z, ENNReal.ofReal (ph z) * F z := by
    rw [g1_mp, mp, lintegral_withDensity_eq_lintegral_mul _ ph_cont.measurable.ennreal_ofReal mF]; rfl
  obtain ⟨K, L, q⟩ := T.lr_qd hp h0
  have mm : Measurable fun z : ℝ => (m, √p * z) := by fun_prop
  have ml : Measurable fun z => ENNReal.ofReal (Real.exp (lr h h1 h2 p m (√p * z))) := (Real.measurable_exp.comp (q.meas.comp mm)).ennreal_ofReal
  have mg : Measurable fun B => ENNReal.ofReal (gm (h m) p (√p * B)) := ((gmm_meas T.m0 p).comp mm).ennreal_ofReal
  have mR : Measurable fun z => ENNReal.ofReal (Real.exp (lr h h1 h2 p m (√p * z))) * G z := ml.mul mG
  have mrg : Measurable fun B => (√p)⁻¹ * rg h h1 p m (√p * B) := ((T.rg_meas p).comp mm).const_mul _
  have mQ : Measurable fun B => ENNReal.ofReal (gm (h m) p (√p * B)) * G ((√p)⁻¹ * rg h h1 p m (√p * B)) := mg.mul (mG.comp mrg)
  rw [lg mR, lg mQ, ← setLIntegral_univ, ← im, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun B _ => (hd B).hasDerivWithinAt) inj, setLIntegral_univ]
  refine lintegral_congr fun B => ?_
  simp only [mul_inv_cancel_left₀ s0.ne']
  rw [abs_of_pos (dpos B), ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (dpos B).le, ← ENNReal.ofReal_mul (mul_pos (dpos B) (ph_pos _)).le, ← ENNReal.ofReal_mul (ph_pos _).le]
  congr 2
  have g0 := T.gm_pos p m (√p * B)
  rw [lr, T.ri_rg hp, Real.exp_sub, Real.exp_add, Real.exp_log g0, Real.exp_log (dpos B), ph_eq, ph_eq]
  have e : Real.exp (-((√p)⁻¹ * rg h h1 p m (√p * B)) ^ 2 / 2) * Real.exp ((rg h h1 p m (√p * B) ^ 2 - (√p * B) ^ 2) / (2 * p)) = Real.exp (-B ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1
    rw [mul_pow, inv_pow, mul_pow, s2]; field_simp; ring
  rw [← e]
  have := (dpos B).ne'
  field_simp

end Smo
end Full
