import Full.Sec
/-! The second order condition at the maximizer. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ : ℝ}

theorem tr_gm (f : ℝ → ℝ) {θ : ℝ} (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) (B : ℝ) : tr f θ B = gm f (Real.cos θ ^ 2) (√(Real.cos θ ^ 2) * B) := by
  rw [gm, Real.sqrt_sq hc, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hs]
  rfl

theorem tr_meas2 {f : S → ℝ → ℝ} (mf : Measurable (Function.uncurry f)) (θ : ℝ) : Measurable fun q : S × ℝ => tr (f q.1) θ q.2 := by
  have : StronglyMeasurable fun p : (S × ℝ) × ℝ => f p.1.1 (Real.cos θ * p.1.2 + Real.sin θ * p.2) :=
    (mf.comp (by fun_prop : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, Real.cos θ * p.1.2 + Real.sin θ * p.2))).stronglyMeasurable
  exact (this.integral_prod_right' (ν := g1)).measurable

/-- A derivative under a second average with uniform bounds. -/
theorem avg_deriv [IsProbabilityMeasure π] {G G' : ℝ → S → ℝ → ℝ} (mG : ∀ θ, Measurable (Function.uncurry (G θ))) (mG' : ∀ θ, Measurable (Function.uncurry (G' θ)))
    {K K' : ℝ} (b : ∀ θ m B, |G θ m B| ≤ K) (b' : ∀ θ m B, |G' θ m B| ≤ K') {a : ℝ → ℝ} (ha : ∀ θ, |a θ| ≤ 1)
    (hd : ∀ m θ, HasDerivAt (fun θ => ∫ B, G θ m B ∂g1) (a θ * ∫ B, G' θ m B ∂g1) θ) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ m, ∫ B, G θ m B ∂g1 ∂π) (a θ * ∫ m, ∫ B, G' θ m B ∂g1 ∂π) θ := by
  have m1 (θ : ℝ) : Measurable fun m => ∫ B, G θ m B ∂g1 := ((mG θ).stronglyMeasurable.integral_prod_right' (ν := g1)).measurable
  have m2 (θ : ℝ) : Measurable fun m => ∫ B, G' θ m B ∂g1 := ((mG' θ).stronglyMeasurable.integral_prod_right' (ν := g1)).measurable
  have c1 (θ : ℝ) (m : S) : |∫ B, G θ m B ∂g1| ≤ K := avg_bd (b θ m)
  have c2 (θ : ℝ) (m : S) : |∫ B, G' θ m B ∂g1| ≤ K' := avg_bd (b' θ m)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π) (x₀ := θ) (F := fun θ m => ∫ B, G θ m B ∂g1) (F' := fun θ m => a θ * ∫ B, G' θ m B ∂g1)
    (bound := fun _ => 1 * K') (s := univ) univ_mem (Eventually.of_forall fun w => (m1 w).aestronglyMeasurable)
    (Integrable.of_bound (m1 θ).aestronglyMeasurable K (Eventually.of_forall (c1 θ))) ((m2 θ).const_mul _).aestronglyMeasurable
    (Eventually.of_forall fun m w _ => by rw [norm_mul]; exact mul_le_mul (ha w) (c2 w m) (abs_nonneg _) zero_le_one) (integrable_const _) (Eventually.of_forall fun m w _ => hd m w)).2
  rwa [integral_const_mul] at this

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem ts_meas2 (θ : ℝ) : Measurable fun q : S × ℝ => ts h h1 θ q.1 q.2 := (tr_meas2 T.m1 θ).div (tr_meas2 T.m0 θ)
theorem ts1_meas2 (θ : ℝ) : Measurable fun q : S × ℝ => ts1 h h1 h2 θ q.1 q.2 := ((tr_meas2 T.m2 θ).div (tr_meas2 T.m0 θ)).sub ((T.ts_meas2 θ).pow_const 2)

theorem ang_ent (ch : Chan π h) (θ : ℝ) : HasDerivAt (fun θ => ∫ m, ∫ B, klFun (tr (h m) θ B) ∂g1 ∂π)
    (-Real.sin θ * Real.cos θ * ∫ m, ∫ B, ts h h1 θ m B * tr (h1 m) θ B ∂g1 ∂π) θ := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have L0 : 0 ≤ Λ := (T.b1 m₀).nn
  have c0 := T.pos
  refine avg_deriv (G := fun θ m B => klFun (tr (h m) θ B)) (G' := fun θ m B => ts h h1 θ m B * tr (h1 m) θ B) (fun θ => measurable_klFun.comp (tr_meas2 T.m0 θ))
    (fun θ => (T.ts_meas2 θ).mul (tr_meas2 T.m1 θ)) (fun θ m B => T.kl_bd (T.tr_rng m θ B).1 (T.tr_rng m θ B).2)
    (K' := Λ / c * Λ) (fun θ m B => by rw [abs_mul]; exact mul_le_mul (T.ts_bd m θ B) (tr_bd (T.b1 m) θ B) (abs_nonneg _) (by positivity))
    (a := fun θ => -Real.sin θ * Real.cos θ) (fun θ => by rw [abs_mul, abs_neg]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)) (fun m θ => ?_) θ
  have := T.d_ent m θ
  simp_rw [mul_assoc (Real.cos θ), integral_const_mul] at this
  rwa [← mul_assoc] at this

theorem ang_scr (ch : Chan π h) (θ : ℝ) : HasDerivAt (fun θ => ∫ m, ∫ B, ts h h1 θ m B * tr (h1 m) θ B ∂g1 ∂π)
    (-Real.sin θ * Real.cos θ * ∫ m, ∫ B, 2 * (ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B) ∂g1 ∂π) θ := by
  have := ch.prob
  obtain ⟨m₀⟩ := mark_nonempty π
  have L0 : 0 ≤ Λ := (T.b1 m₀).nn
  have C0 : 0 ≤ C := (T.bl m₀).nn
  have c0 := T.pos
  refine avg_deriv (G := fun θ m B => ts h h1 θ m B * tr (h1 m) θ B) (G' := fun θ m B => 2 * (ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B))
    (fun θ => (T.ts_meas2 θ).mul (tr_meas2 T.m1 θ))
    (fun θ => by
      have : Measurable fun q : S × ℝ => 2 * (ts1 h h1 h2 θ q.1 q.2 ^ 2 * tr (h q.1) θ q.2) := (((T.ts1_meas2 θ).pow_const 2).mul (tr_meas2 T.m0 θ)).const_mul 2
      exact this)
    (K := Λ / c * Λ) (fun θ m B => by rw [abs_mul]; exact mul_le_mul (T.ts_bd m θ B) (tr_bd (T.b1 m) θ B) (abs_nonneg _) (by positivity))
    (K' := 2 * ((Λ / c + (Λ / c) ^ 2) ^ 2 * C)) (fun θ m B => by
      rw [abs_mul, abs_two, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (T.ts1_bd m θ B) 2) (tr_bd (T.bl m) θ B) (abs_nonneg _) (by positivity)) zero_le_two)
    (a := fun θ => -Real.sin θ * Real.cos θ) (fun θ => by rw [abs_mul, abs_neg]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)) (fun m θ => ?_) θ
  have := T.d_scr m θ
  have e (B : ℝ) : 2 * Real.cos θ * ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B = Real.cos θ * (2 * (ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B)) := by ring
  simp_rw [e] at this
  rw [integral_const_mul (Real.cos θ)] at this
  rwa [← mul_assoc] at this

/-- **First and second order conditions at the maximizer.** -/
theorem order (ch : Chan π h) {l p : ℝ} (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) :
    lm π h p (fun m u => sc h h1 p m u ^ 2) = l * p / (1 - p) ∧ lm π h p (fun m u => sc1 h h1 h2 p m u ^ 2) ≤ l / (1 - p) ^ 2 := by
  have := ch.prob
  have p1 := hu.mem.2
  obtain ⟨m₀⟩ := mark_nonempty π
  have L0 : 0 ≤ Λ := (T.b1 m₀).nn
  have C0 : 0 ≤ C := (T.bl m₀).nn
  have c0 := T.pos
  -- the angle
  set α := Real.arccos √p with hα
  have sp0 : 0 < √p := Real.sqrt_pos.mpr hp
  have sp1 : √p < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have ca : Real.cos α = √p := Real.cos_arccos (by linarith) sp1.le
  have ca2 : Real.cos α ^ 2 = p := by rw [ca, Real.sq_sqrt hp.le]
  have α0 : 0 < α := Real.arccos_pos.mpr sp1
  have α1 : α < Real.pi / 2 := by rw [hα, Real.arccos_lt_pi_div_two]; exact sp0
  have rng {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ ∧ 0 < Real.cos θ :=
    ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]), Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩
  have nb : Ioo 0 (Real.pi / 2) ∈ 𝓝 α := Ioo_mem_nhds α0 α1
  obtain ⟨sa, -⟩ := rng ⟨α0, α1⟩
  have sa2 : Real.sin α ^ 2 = 1 - p := by linarith [Real.sin_sq_add_cos_sq α]
  set R : ℝ → ℝ := fun θ => ∫ m, ∫ B, ts h h1 θ m B * tr (h1 m) θ B ∂g1 ∂π with hR
  set Q : ℝ → ℝ := fun θ => ∫ m, ∫ B, 2 * (ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B) ∂g1 ∂π with hQ
  set J : ℝ → ℝ := fun θ => (∫ m, ∫ B, klFun (tr (h m) θ B) ∂g1 ∂π) + l / 2 * (Real.cos θ ^ 2 + Real.log (Real.sin θ ^ 2)) with hJ
  have eJ {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : J θ = Jp (Psi π h) l 0 (Real.cos θ ^ 2) := by
    obtain ⟨a, b⟩ := rng hθ
    simp only [hJ, Jp, Psi, zero_mul, add_zero]
    simp_rw [tr_gm _ b.le a.le]
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  set W : ℝ → ℝ := fun θ => R θ - l * (Real.cos θ ^ 2 / Real.sin θ ^ 2) with hW
  have dJ {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : HasDerivAt J (-(Real.sin θ * Real.cos θ) * W θ) θ := by
    obtain ⟨a, b⟩ := rng hθ
    have h3 := (T.ang_ent ch θ).add ((((Real.hasDerivAt_cos θ).pow 2).add (((Real.hasDerivAt_sin θ).pow 2).log (pow_pos a 2).ne')).const_mul (l / 2))
    convert! h3 using 1
    simp only [hW, hR, Pi.pow_apply]
    have sc := Real.sin_sq_add_cos_sq θ
    have : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    field_simp
    rw [this]; push_cast; ring
  have dW {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : HasDerivAt W (-(Real.sin θ * Real.cos θ) * Q θ + 2 * l * (Real.cos θ / Real.sin θ ^ 3)) θ := by
    obtain ⟨a, b⟩ := rng hθ
    have h3 := (T.ang_scr ch θ).sub ((((Real.hasDerivAt_cos θ).pow 2).div ((Real.hasDerivAt_sin θ).pow 2) (pow_pos a 2).ne').const_mul l)
    convert! h3 using 1
    have sc := Real.sin_sq_add_cos_sq θ
    simp only [hQ, Pi.pow_apply]
    have e1 : ((2 : ℕ) * Real.cos θ ^ (2 - 1) * -Real.sin θ * Real.sin θ ^ 2 - Real.cos θ ^ 2 * ((2 : ℕ) * Real.sin θ ^ (2 - 1) * Real.cos θ)) / (Real.sin θ ^ 2) ^ 2 =
        -(2 * (Real.cos θ / Real.sin θ ^ 3)) := by
      rw [div_eq_iff (by positivity)]
      have : -(2 * (Real.cos θ / Real.sin θ ^ 3)) * (Real.sin θ ^ 2) ^ 2 = -(2 * Real.cos θ * Real.sin θ) := by field_simp
      rw [this]; push_cast
      linear_combination -(2 * Real.cos θ * Real.sin θ) * sc
    rw [e1]; ring
  -- the first condition
  have hmax : IsLocalMax J α := by
    filter_upwards [nb] with θ hθ
    obtain ⟨a, b⟩ := rng hθ
    rw [eJ hθ, eJ ⟨α0, α1⟩, ca2]
    exact hu.max ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq θ, pow_pos a 2]⟩
  have z1 := hmax.hasDerivAt_eq_zero (dJ ⟨α0, α1⟩)
  have ca0 : 0 < Real.cos α := by rw [ca]; exact sp0
  have W0 : W α = 0 := (mul_eq_zero.mp z1).resolve_left (neg_ne_zero.mpr (mul_pos sa ca0).ne')
  -- transfer to the scalar law
  have tg (f : S → ℝ → ℝ) (m : S) (B : ℝ) : tr (f m) α B = gm (f m) p (√p * B) := by rw [tr_gm _ ca0.le sa.le, ca2]
  have eS (m : S) (B : ℝ) : ts h h1 α m B = sc h h1 p m (√p * B) := by rw [ts, sc, tg, tg]
  have eS1 (m : S) (B : ℝ) : ts1 h h1 h2 α m B = sc1 h h1 h2 p m (√p * B) := by rw [ts1, sc1, tg, tg, eS]
  have lR : lm π h p (fun m u => sc h h1 p m u ^ 2) = R α := by
    have i : Integrable (fun q : S × ℝ => ts h h1 α q.1 q.2 * tr (h1 q.1) α q.2) (π.prod g1) :=
      Integrable.of_bound ((T.ts_meas2 α).mul (tr_meas2 T.m1 α)).aestronglyMeasurable (Λ / c * Λ) (Eventually.of_forall fun q => by
        rw [norm_mul]; exact mul_le_mul (T.ts_bd _ _ _) (tr_bd (T.b1 _) _ _) (abs_nonneg _) (by positivity))
    simp only [hR]
    rw [← integral_prod _ i, lm]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := (T.gm_pos p q.1 (√p * q.2)).ne'
    simp only [eS, tg]; unfold sc; field_simp
  have lQ : 2 * lm π h p (fun m u => sc1 h h1 h2 p m u ^ 2) = Q α := by
    have i : Integrable (fun q : S × ℝ => 2 * (ts1 h h1 h2 α q.1 q.2 ^ 2 * tr (h q.1) α q.2)) (π.prod g1) :=
      Integrable.of_bound ((((T.ts1_meas2 α).pow_const 2).mul (tr_meas2 T.m0 α)).const_mul 2).aestronglyMeasurable (2 * ((Λ / c + (Λ / c) ^ 2) ^ 2 * C)) (Eventually.of_forall fun q => by
        rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (T.ts1_bd _ _ _) 2) (tr_bd (T.bl _) _ _) (abs_nonneg _) (by positivity)) zero_le_two)
    simp only [hQ]
    rw [← integral_prod _ i, lm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [eS1, tg]; ring
  have p2 : 0 < 1 - p := by linarith
  refine ⟨?_, ?_⟩
  · rw [lR]
    have : R α = l * (Real.cos α ^ 2 / Real.sin α ^ 2) := by simp only [hW] at W0; linarith
    rw [this, ca2, sa2, mul_div_assoc]
  · by_contra! hc
    have hQ1 : 2 * (l / (1 - p) ^ 2) < Q α := by rw [← lQ]; linarith
    have hneg : -(Real.sin α * Real.cos α) * Q α + 2 * l * (Real.cos α / Real.sin α ^ 3) < 0 := by
      have : 2 * l * (Real.cos α / Real.sin α ^ 3) = Real.sin α * Real.cos α * (2 * (l / (1 - p) ^ 2)) := by
        rw [← sa2]; field_simp
      rw [this]
      have := mul_lt_mul_of_pos_left hQ1 (mul_pos sa ca0)
      linarith
    have hd1 : deriv J =ᶠ[𝓝 α] fun θ => -(Real.sin θ * Real.cos θ) * W θ := by
      filter_upwards [nb] with θ hθ using (dJ hθ).deriv
    have hd2 : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ) * W θ) (-(Real.sin α * Real.cos α) * (-(Real.sin α * Real.cos α) * Q α + 2 * l * (Real.cos α / Real.sin α ^ 3))) α := by
      have := (((Real.hasDerivAt_sin α).mul (Real.hasDerivAt_cos α)).neg).mul (dW ⟨α0, α1⟩)
      convert! this using 1
      rw [W0, mul_zero, zero_add]; rfl
    have hpos : 0 < deriv (deriv J) α := by
      rw [hd1.deriv_eq, hd2.deriv]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos sa ca0)) hneg
    have hmin := isLocalMin_of_deriv_deriv_pos hpos (by rw [(dJ ⟨α0, α1⟩).deriv]; exact z1) (dJ ⟨α0, α1⟩).continuousAt
    -- near the maximizer the function is constant
    have h5 : ∀ᶠ θ in 𝓝 α, θ = α := by
      filter_upwards [nb, hmin] with θ hθ h6
      by_contra hne
      obtain ⟨a, b⟩ := rng hθ
      have q1 : Real.cos θ ^ 2 ∈ Ico (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [Real.sin_sq_add_cos_sq θ, pow_pos a 2]⟩
      have q2 : Real.cos θ ^ 2 ≠ p := by
        intro h7
        rw [← ca2] at h7
        have h8 := (pow_left_inj₀ b.le ca0.le two_ne_zero).mp h7
        exact hne (Real.injOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ ⟨α0.le, by linarith [Real.pi_pos]⟩ h8)
      have := hu.lt _ q1 q2
      rw [eJ hθ, eJ ⟨α0, α1⟩, ca2] at h6
      linarith
    have h7 : ∀ᶠ θ in 𝓝[>] α, θ = α := h5.filter_mono nhdsWithin_le_nhds
    obtain ⟨θ, h8, h9⟩ := (h7.and self_mem_nhdsWithin).exists
    exact (mem_Ioi.mp h9).ne' h8

end Smo
end Full
