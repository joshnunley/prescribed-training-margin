import Full.Ref3
/-! **The relative entropy with respect to the reference law is of smaller order than the number of rows.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Scale of the combination of rows along the scores. -/
def sg (l p : ℝ) (z : ℝ × ℝ × (ℕ × ℕ)) : ℝ := z.1 / √(l ^ 2 * p * (1 - p))

theorem log_ratio (l Q : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, (k.1 : ℝ) / 2 * Q ≤ (l / 2 * Q + ε) * k.2 := by
  have t1 : Tendsto (fun k : ℕ × ℕ => (k.1 : ℝ) / k.2 * (Q / 2)) (Rg l) (𝓝 (l * (Q / 2))) := Rg.ratio.mul_const _
  filter_upwards [t1.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), Rg.pos] with k h1 h2
  have h3 := mul_le_mul_of_nonneg_right h1.le h2.le
  have e : (k.1 : ℝ) / k.2 * (Q / 2) * k.2 = k.1 / 2 * Q := by field_simp
  rw [e] at h3
  refine h3.trans (le_of_eq (by ring))

theorem log_const (l A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, A ≤ ε * k.2 := by
  filter_upwards [Rg.rows.eventually_ge_atTop (A / ε)] with k hk
  rw [div_le_iff₀ hε] at hk; linarith

/-- `r |log r|` is small. -/
theorem r_log {κ : ℝ} (hκ : 0 < κ) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) : ∀ᶠ z in Ft l, A * (|Real.log (z.1 / √κ)| * z.1) ≤ ε := by
  refine Ft_r (P := fun r => A * (|Real.log (r / √κ)| * r) ≤ ε) ?_
  have t1 : Tendsto (fun r : ℝ => |Real.log r * r| + |Real.log √κ| * r) (𝓝[>] 0) (𝓝 (|0| + |Real.log √κ| * 0)) := by
    refine Tendsto.add ?_ (((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds)
    have := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    simp only [Real.rpow_one] at this
    exact this.abs
  have t2 := t1.const_mul A
  rw [abs_zero, mul_zero, add_zero, mul_zero] at t2
  filter_upwards [t2.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with r hr r0
  have r0' : 0 < r := r0
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) hr.le
  rw [Real.log_div r0'.ne' (Real.sqrt_pos.mpr hκ).ne', abs_mul, abs_of_pos r0', ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) r0'.le

/-- The deterministic part of the bound. -/
theorem g2_num {d n r p κ J I Q V ℓ ε : ℝ} (d0 : 0 < d) (r0 : 0 < r) (p0 : 0 < p) (κ0 : 0 < κ) (hc : J - ℓ + V + l / 2 * (1 + Real.log (p / κ)) = 0)
    (hI : I ≤ (J + ε) * n) (hQ : Q ≤ (V + ε) * n) (h1 : d / 2 * Real.log (p / κ) ≤ (l / 2 * Real.log (p / κ) + ε) * n) (h2 : -Real.log (r / √κ) ≤ ε * n) :
    I + Q + (-(d * Real.log (r / √d)) + d * Real.log √(p / d) + (d - 1) * Real.log (r / √κ) - n * ℓ) ≤ (4 * ε - l / 2) * n := by
  have e1 : Real.log (r / √d) = Real.log r - Real.log d / 2 := by rw [Real.log_div r0.ne' (Real.sqrt_pos.mpr d0).ne', Real.log_sqrt d0.le]
  have e2 : Real.log √(p / d) = (Real.log p - Real.log d) / 2 := by rw [Real.log_sqrt (by positivity), Real.log_div p0.ne' d0.ne']
  have e3 : Real.log (r / √κ) = Real.log r - Real.log κ / 2 := by rw [Real.log_div r0.ne' (Real.sqrt_pos.mpr κ0).ne', Real.log_sqrt κ0.le]
  have e4 : Real.log (p / κ) = Real.log p - Real.log κ := Real.log_div p0.ne' κ0.ne'
  have e5 : -(d * Real.log (r / √d)) + d * Real.log √(p / d) + (d - 1) * Real.log (r / √κ) = d / 2 * Real.log (p / κ) - Real.log (r / √κ) := by
    rw [e1, e2, e3, e4]; ring
  rw [e5]
  have e6 : ℓ = J + V + l / 2 * (1 + Real.log (p / κ)) := by linarith
  rw [e6]
  nlinarith

theorem fin_x {d n p l ε1 : ℝ} (d0 : 0 < d) (p0 : 0 < p) (hl : 0 < l) (e10 : 0 < ε1) (up : d ≤ 2 * l * n) : -(d / 2) + (2 * √(p / d) ^ 2)⁻¹ * (p + ε1 * p / l) ≤ ε1 * n := by
  rw [Real.sq_sqrt (by positivity)]
  have e : -(d / 2) + (2 * (p / d))⁻¹ * (p + ε1 * p / l) = d * ε1 / (2 * l) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem fin_a {d n l ε1 x y Q r : ℝ} (n0 : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hQ : 0 ≤ Q) (r0 : 0 < r) (up : d ≤ 2 * l * n) (h8 : 2 * l * y * Q * (x * r) ≤ ε1) : (d - 1) * x * y * (Q * r) ≤ ε1 * n := by
  have k0 : 0 ≤ x * y * (Q * r) := by positivity
  calc _ = (d - 1) * (x * y * (Q * r)) := by ring
    _ ≤ (2 * l * n) * (x * y * (Q * r)) := mul_le_mul_of_nonneg_right (by linarith) k0
    _ = (2 * l * y * Q * (x * r)) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h8 n0.le

theorem fin_g {n r p l κ a0 ε1 ε2 θ : ℝ} (n0 : 0 < n) (r0 : 0 < r) (p0 : 0 < p) (q0 : 0 < 1 - p) (hl : 0 < l) (hκ : κ = l ^ 2 * p * (1 - p)) (ha : a0 = l * p / (1 - p)) (e20 : 0 < ε2) (e21 : ε2 ≤ 1)
    (h2 : l * ε2 * 3 / 2 ≤ ε1) (hθ : θ = (1 + ε2)⁻¹) : ((r / √κ) ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ((1 + ε2) * (n ^ 2 * (r ^ 2 / (1 - p) ^ 2))) ≤ (l / 2 + ε1) * n := by
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have e : ((r / √κ) ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ((1 + ε2) * (n ^ 2 * (r ^ 2 / (1 - p) ^ 2))) = l * (1 + ε2) ^ 2 / 2 * n := by
    rw [div_pow, Real.sq_sqrt κ0.le, hκ, ha, hθ]; field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ n0.le
  have : l * ε2 ^ 2 ≤ l * ε2 := mul_le_mul_of_nonneg_left (by nlinarith) hl.le
  nlinarith

theorem g2_fin {d n r p l κ a0 J V ℓ ε ε1 ε2 b θ Q : ℝ} (d0 : 0 < d) (n0 : 0 < n) (r0 : 0 < r) (p0 : 0 < p) (q0 : 0 < 1 - p) (hl : 0 < l) (hκ : κ = l ^ 2 * p * (1 - p)) (ha : a0 = l * p / (1 - p))
    (hc : J - ℓ + V + l / 2 * (1 + Real.log (p / κ)) = 0) (e10 : 0 < ε1) (e20 : 0 < ε2) (e21 : ε2 ≤ 1) (hQ : 0 ≤ Q) (hb : 2 * b ≤ ε1) (h2 : l * ε2 * 3 / 2 ≤ ε1) (hθ : θ = (1 + ε2)⁻¹) (up : d ≤ 2 * l * n)
    (h7 : d / 2 * Real.log (p / κ) ≤ (l / 2 * Real.log (p / κ) + ε1) * n) (h8 : 2 * l * ((1 - θ) * a0)⁻¹ * Q * (|Real.log (r / √κ)| * r) ≤ ε1) (h9 : -Real.log (r / √κ) ≤ ε1 * n) (he : 16 * ε1 = ε) :
    (J + ε1) * n + (V + 2 * b + ε1) * n + (-(d * Real.log (r / √d)) + d * Real.log √(p / d) + (d - 1) * Real.log (r / √κ) - n * ℓ) + -(d / 2) + (2 * √(p / d) ^ 2)⁻¹ * (p + ε1 * p / l) + n * ε1
      + (d - 1) * |Real.log (r / √κ)| * ((1 - θ) * a0)⁻¹ * (Q * r) + ((r / √κ) ^ 2)⁻¹ / (2 * (θ * a0 * n)) * ((1 + ε2) * (n ^ 2 * (r ^ 2 / (1 - p) ^ 2))) ≤ ε * n := by
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have a00 : 0 < a0 := by rw [ha]; positivity
  have θ1 : θ < 1 := by rw [hθ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have θ0 : 0 < 1 - θ := by linarith
  have s1 := g2_num (Q := (V + 2 * b + ε1) * n) (I := (J + ε1) * n) (ε := 2 * ε1) d0 r0 p0 κ0 hc (by gcongr; linarith) (mul_le_mul_of_nonneg_right (by linarith) n0.le)
    (h7.trans (by gcongr; linarith)) (h9.trans (by gcongr; linarith))
  have s2 := fin_x d0 p0 hl e10 up
  have s4 := fin_a n0 (abs_nonneg (Real.log (r / √κ))) (by positivity : 0 ≤ ((1 - θ) * a0)⁻¹) hQ r0 up h8
  have s5 := fin_g n0 r0 p0 q0 hl hκ ha e20 e21 h2 hθ
  rw [← he]
  linarith [mul_pos e10 n0]

theorem Mb.neg_of_abs {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F : Z → ℝ} {ℓ e : ℝ} (mF : Measurable F) (hF : Mb μ (fun q => |F q - ℓ|) e) : Mb μ (fun q => -F q) (-ℓ + e) := by
  have i1 : Integrable (fun q => F q - ℓ) μ := (integrable_norm_iff (mF.sub_const ℓ).aestronglyMeasurable).mp hF.1
  have i2 : Mb μ (fun q => -(F q - ℓ)) e := ⟨i1.neg, (integral_mono i1.neg hF.1 fun q => neg_le_abs _).trans hF.2⟩
  have i3 := (Mb.const (μ := μ) (-ℓ)).add i2
  have e1 : (fun q => -ℓ + -(F q - ℓ)) = fun q => -F q := by funext q; ring
  rwa [e1] at i3

theorem Mb.eight {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {F F1 F2 F3 F4 F5 F6 F7 : Z → ℝ} {B1 B2 B3 B4 B5 B6 B7 : ℝ} (h1 : Mb μ F1 B1) (h2 : Mb μ F2 B2)
    (h3 : Mb μ F3 B3) (h4 : Mb μ F4 B4) (h5 : Mb μ F5 B5) (h6 : Mb μ F6 B6) (h7 : Mb μ F7 B7) (k : ℝ) {s n u v : ℝ} (hs : 0 ≤ s) (hn : 0 ≤ n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ z, F z = F1 z + F2 z + k + F3 z + s * F4 z + n * F5 z + u * F6 z + v * F7 z) : Mb μ F (B1 + B2 + k + B3 + s * B4 + n * B5 + u * B6 + v * B7) := by
  have e : F = fun z => F1 z + F2 z + k + F3 z + s * F4 z + n * F5 z + u * F6 z + v * F7 z := funext h
  rw [e]
  exact ((((((h1.add h2).add (Mb.const k)).add h3).add (h4.cmul hs)).add (h5.cmul hn)).add (h6.cmul hu)).add (h7.cmul hv)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

/-- Mean of the bound from the means of its terms. -/
theorem Smo.g2_mb (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (h0 : 0 < p) (hp : p < 1) (hd : 1 ≤ Module.finrank ℝ E) (L : ℝ) {b R a σ θ a0 I Q ℓ e1 e2 e3 G : ℝ} (hb : 0 < b) (hR : 0 < R)
    (θ0 : 0 < θ) (θ1 : θ < 1) (ha0 : 0 < a0) (hI : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => Real.log ((dat ch E n t).ev ρ q.1)) I)
    (hQ : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => Ph b (AA h1 h2 p ch ρ n t L q.1)) Q) (hx : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => |‖q.2‖ ^ 2 - p|) e1)
    (hl : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => |av (lr h h1 h2 p) q.1 (√p • dr q.2) - ℓ|) e2)
    (ha : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => |av (fun m w => ks h h1 p m w ^ 2) q.1 q.2 - a0|) e3)
    (hg : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖pp q.2 (kvv h h1 p q.1 q.2)‖ ^ 2) G) :
    Mb (P1 h1 h2 p ch ρ n t L b R) (g2 h1 h2 p ch ρ n t L b R a σ θ a0)
      (I + Q + (-(Module.finrank ℝ E * Real.log R) + Module.finrank ℝ E * Real.log a + ((Module.finrank ℝ E : ℝ) - 1) * Real.log σ - n * ℓ) + -(Module.finrank ℝ E / 2) + (2 * a ^ 2)⁻¹ * (p + e1) + n * e2
        + ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * ((1 - θ) * a0)⁻¹ * e3 + (σ ^ 2)⁻¹ / (2 * (θ * a0 * n)) * G) := by
  have pr := T.P1_prob (n := n) (t := t) ch hρ hp L hb hR
  have d1 : (1:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have q1 : 0 < 1 - θ := by linarith
  obtain ⟨K, M, q⟩ := T.lr_qd hp h0
  have m1 : Measurable fun q : Dt S E n × E => av (lr h h1 h2 p) q.1 (√p • dr q.2) := by
    have m2 : Measurable fun q : Dt S E n × E => √p • dr q.2 := (dr_meas.comp measurable_snd).const_smul _
    have m3 : Measurable fun q : Dt S E n × E => (q.1, √p • dr q.2) := measurable_fst.prodMk m2
    have m4 := Measurable.comp (g := fun q : Dt S E n × E => av (lr h h1 h2 p) q.1 q.2) (av_meas (n := n) q.meas) m3
    exact m4
  have i1 := hl.neg_of_abs m1
  have i2 : Mb (P1 h1 h2 p ch ρ n t L b R) (fun q => ‖q.2‖ ^ 2) (p + e1) := ((Mb.const p).add hx).mono (by fun_prop) (Eventually.of_forall fun q => sq_nonneg _) (Eventually.of_forall fun q => by linarith [le_abs_self (‖q.2‖ ^ 2 - p)])
  have i3 := (T.P1_qf (n := n) (t := t) ch hρ hp L hb hR).cmul (a := (2 * R ^ 2)⁻¹) (by positivity)
  have k1 : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * |Real.log σ| * ((1 - θ) * a0)⁻¹ := mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (by positivity)
  refine (Mb.eight hI hQ i3 i2 i1 ha hg (-(Module.finrank ℝ E * Real.log R) + Module.finrank ℝ E * Real.log a + ((Module.finrank ℝ E : ℝ) - 1) * Real.log σ) (s := (2 * a ^ 2)⁻¹) (by positivity)
    (Nat.cast_nonneg n) k1 (v := (σ ^ 2)⁻¹ / (2 * (θ * a0 * n))) (by positivity) fun q => ?_).le (le_of_eq ?_)
  · rw [g2, yl, xl, dl', div_eq_mul_inv (‖q.2‖ ^ 2) (2 * a ^ 2), div_eq_mul_inv (|_| : ℝ) ((1 - θ) * a0), div_eq_mul_inv (qf _ _ _)]
    ring
  · have : (2 * R ^ 2)⁻¹ * -(R ^ 2 * (Module.finrank ℝ E : ℝ)) = -(Module.finrank ℝ E / 2) := by field_simp
    rw [this]
    ring
end

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p)
include T hl hu hp

/-- **Entropy bound.** -/
theorem g2_z {ε : ℝ} (hε : 0 < ε) : ∃ b θ : ℝ, 0 < b ∧ 1 / 2 ≤ θ ∧ θ < 1 ∧ ∀ᶠ z in Ft l,
    Mb (Pz h1 h2 p ch (l + ∫ x, x ∂(tau π h h1 h2 p)) b z)
      (g2 h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) (l + ∫ x, x ∂(tau π h h1 h2 p)) b (rz z) √(p / z.2.2.1) (sg l p z) θ (l * p / (1 - p))) (ε * z.2.2.2) := by
  have := ch.prob
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨K, K0, hK⟩ := T.ks_bl p1
  obtain ⟨Kl, Ml, ql⟩ := T.lr_qd p1 hp
  set L := l + ∫ x, x ∂(tau π h h1 h2 p) with hL
  set κ := l ^ 2 * p * (1 - p) with hκ
  have κ0 : 0 < κ := by positivity
  set a0 := l * p / (1 - p) with ha0
  have a00 : 0 < a0 := by positivity
  obtain ⟨ε1, hε1⟩ : ∃ x, x = ε / 16 := ⟨_, rfl⟩
  have ε10 : 0 < ε1 := by rw [hε1]; positivity
  obtain ⟨ε2, ε20, ε21, hε2⟩ : ∃ x > 0, x ≤ 1 ∧ l * x * 3 / 2 ≤ ε1 := by
    refine ⟨min 1 (ε1 / (2 * l)), by positivity, min_le_left _ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε1 / (2 * l))) hl.le
    have h2 : l * (ε1 / (2 * l)) = ε1 / 2 := by field_simp
    linarith
  obtain ⟨b, hb, b1, hb2⟩ : ∃ x > 0, x ≤ 1 ∧ 2 * x ≤ ε1 := by
    refine ⟨min 1 (ε1 / 2), by positivity, min_le_left _ _, ?_⟩
    linarith [min_le_right 1 (ε1 / 2)]
  set θ := (1 + ε2)⁻¹ with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have q1 : 0 < 1 - θ := by linarith
  have bK : ∀ m, BL (fun w => ks h h1 p m w ^ 2) (K ^ 2) (2 * K * K) := fun m => by
    have bk := (hK m).1
    refine ⟨fun w => ?_, fun u w => ?_⟩
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bk.bd w) 2
    · have e : ks h h1 p m u ^ 2 - ks h h1 p m w ^ 2 = (ks h h1 p m u + ks h h1 p m w) * (ks h h1 p m u - ks h h1 p m w) := by ring
      rw [e, abs_mul, mul_assoc]
      refine mul_le_mul ?_ (bk.lip u w) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by linarith [bk.bd u, bk.bd w])
  obtain ⟨Q, Q0, hQ⟩ := T.av_rate ch hl hu (L := L) hb (ψ := fun m w => ks h h1 p m w ^ 2) bK ((T.ks_meas p1).pow_const 2) (by positivity) (by positivity)
  have ea : (lm π h p fun m u => ks h h1 p m (rg h h1 p m u) ^ 2) = a0 := by
    simp_rw [T.ks_rg p1]
    exact (T.order ch hl hu hp).1
  rw [ea] at hQ
  refine ⟨b, θ, hb, by rw [hθ, one_div]; exact inv_anti₀ (by positivity) (by linarith), θ1, ?_⟩
  have mV : ∀ᶠ z in Ft l, Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => √p • dr q.2 := Eventually.of_forall fun z => by
    have m0 : Measurable fun q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1 => dr q.2 := dr_meas.comp measurable_snd
    exact m0.const_smul √p
  have bV : ∀ᶠ z in Ft l, ∀ q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1, ‖√p • dr q.2‖ ≤ 1 := Eventually.of_forall fun z q => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_one₀ (Real.sqrt_le_one.mpr p1.le) (norm_nonneg _) (dr_le _)
  filter_upwards [Zg_ev hl, inf_lin ch hl hu ε10, T.det_lim ch hl hu hp hb b1 ε10, T.nx_z ch hl hu (L := L) hb (by positivity : 0 < ε1 * p / l),
    T.av_qd ch hl hu (L := L) hb ql (V := fun z q => √p • dr q.2) mV bV (fun ε hε => T.dx_z ch hl hu hb hp.le hε) ε10, hQ, T.tg_z ch hl hu hp hb ε20,
    Ft_k (log_ratio l (Real.log (p / κ)) ε10), r_log (l := l) κ0 ε10 (by positivity : 0 ≤ 2 * l * ((1 - θ) * a0)⁻¹ * Q),
    Ft_rs (l := l) (P := fun r _ k => -Real.log (r / √κ) ≤ ε1 * k.2) (fun r _ => Eventually.of_forall fun _ => log_const l _ ε10)] with z g a1 a2 a3 a4 a5 a6 a7 a8 a9
  have n0 := g.n0
  have d0 := g.d0
  have r0 := g.r0
  have R0 := g.R0
  have hρ := g.sph
  have pd := dl_prob ch z.2.2.2 (sst (Ed z.2.2.1) z.2.1) hρ
  have hd : 1 ≤ Module.finrank ℝ (Ed z.2.2.1) := by rw [ed_dim]; exact g.d1
  have i1 : Mb (Mz ch z) (fun ω => Real.log ((dat ch (Ed z.2.2.1) z.2.2.2 (sst (Ed z.2.2.1) z.2.1)).ev (sphU (Ed z.2.2.1)) ω)) ((Jp (Psi π h) l 0 p + ε1) * z.2.2.2) := ((dat ch _ _ _).log_mb hρ).le a1
  have i2 := T.g2_mb (n := z.2.2.2) (t := sst (Ed z.2.2.1) z.2.1) ch hρ hp p1 hd L (a := √(p / z.2.2.1)) (σ := sg l p z) hb R0 θ0 θ1 a00 (T.Pz_fst ch hl hu (L := L) hb g i1) (T.Pz_fst ch hl hu (L := L) hb g a2) a3 a4 a5 a6
  refine i2.le ?_
  rw [ed_dim]
  exact g2_fin d0 n0 r0 hp q0 hl rfl rfl (T.const_zero ch hl hu hp) ε10 ε20 ε21 Q0 hb2 hε2 hθ g.up a7 a8 a9 (by rw [hε1]; ring)
end Smo
end Full
