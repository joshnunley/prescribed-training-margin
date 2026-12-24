import Full.Prior
import Full.Path
/-! The entropy formula for bounded, positive and Lipschitz margin channels. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem near_one {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ F 1 - F θ ≤ ε ∧ 1 - θ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hc 1 ⟨zero_le_one, le_rfl⟩) ε hε
  have m0 : 0 < min (δ / 2) ε := lt_min (by linarith) hε
  have m1 := min_le_left (δ / 2) ε
  have m2 := min_le_right (δ / 2) ε
  set θ := max 0 (1 - min (δ / 2) ε) with hθ
  have a0 : 0 ≤ θ := le_max_left _ _
  have a1 : θ < 1 := max_lt zero_lt_one (by linarith)
  have a2 : 1 - min (δ / 2) ε ≤ θ := le_max_right _ _
  refine ⟨θ, a0, a1, ?_, by linarith⟩
  have := h ⟨a0, a1.le⟩ (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at this
  linarith [neg_abs_le (F θ - F 1)]

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {c C Λ : ℝ}

theorem grow (ch : Chan π h) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} (hρ : Sph ρ) : Grow (fun n t => At ch ρ n t.toNNReal) (fun n t => qt ch ρ n t.toNNReal) := by
  refine ⟨fun n t t' htt => ?_, fun n t => qt_nn ch hρ n _, fun n t => qt_le ch hρ n _, fun n t s ht hs => ?_, fun n t s ht hs => ?_⟩
  · have := qt_mono ch hρ n t.toNNReal (t'.toNNReal - t.toNNReal)
    rwa [add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal htt)] at this
  · have := At_ge ch hρ n t.toNNReal s.toNNReal
    rwa [← Real.toNNReal_add ht hs, Real.coe_toNNReal s hs] at this
  · have := At_le ch hρ n t.toNNReal s.toNNReal
    rwa [← Real.toNNReal_add ht hs, Real.coe_toNNReal s hs] at this

/-- **The entropy formula** for tame channels, uniformly in the number of rows and in the strength of a side observation. -/
theorem Tam.entropy (T : Tam h c C Λ) (ch : Chan π h) {α S₀ ε : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S₀) (hε : 0 < ε) : ∃ D : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E), Sph ρ → Ex.Rot ρ → D ≤ Module.finrank ℝ E → ∀ (N : ℕ) (t : ℝ≥0), (N:ℝ) ≤ α * Module.finrank ℝ E →
      (t:ℝ) ≤ S₀ * Module.finrank ℝ E → |At ch ρ N t - Us (Module.finrank ℝ E) (Psi π h) N t| ≤ ε * Module.finrank ℝ E := by
  have := ch.prob
  have hF := psi_convex (π := π) T ch.meas
  have hm := psi_mono (π := π) T ch.meas
  set F := Psi π h with hFd
  set ε1 := ε / (4 * (2 * α + S₀ + 1)) with hε1
  have e10 : 0 < ε1 := by positivity
  have e11 : (2 * α + S₀) * ε1 ≤ ε / 4 := by
    rw [hε1, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  obtain ⟨θ, h0, h1, hθ, hθ'⟩ := near_one (psi_cont (π := π) T ch.meas) e10
  rw [← hFd] at hθ
  obtain ⟨K, hK, st⟩ := row_step ch T e10
  set Λ' := sl F θ with hΛ
  have Λ0 : 0 ≤ Λ' := sl_nn hm h0 h1
  set η := ε / 2 with hη
  have η0 : 0 < η := by positivity
  set δ := η * ε / (4 * (α * K + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : α * (K * (δ / η)) ≤ ε / 4 := by
    have : α * (K * (δ / η)) = α * K * ε / (4 * (α * K + 1)) := by rw [hδ]; field_simp
    rw [this, div_le_iff₀ (by positivity)]; linarith
  set S₁ := S₀ + η + 2 * α * Λ' with hS1
  have S10 : 0 ≤ S₁ := by positivity
  set V := 16 * (S₁ + δ) + α * (Real.log C - Real.log c) ^ 2 with hV
  have V0 : 0 ≤ V := by positivity
  set R : ℝ → ℝ := fun d => (16 * S₁ + α * (K * (1 / η)) + α * (2 * Λ' ^ 2 / η)) * d⁻¹ + α * (K * (2 / δ * √V)) * (√d)⁻¹ with hR
  have hR0 : Tendsto (fun n : ℕ => R n) atTop (𝓝 0) := by
    have a1 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have a2 : Tendsto (fun n : ℕ => (√(n:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have a3 := (a1.const_mul (16 * S₁ + α * (K * (1 / η)) + α * (2 * Λ' ^ 2 / η))).add (a2.const_mul (α * (K * (2 / δ * √V))))
    rw [mul_zero, mul_zero, add_zero] at a3
    exact a3
  obtain ⟨D, hD⟩ := eventually_atTop.mp (hR0.eventually (gt_mem_nhds (show (0:ℝ) < ε / 4 by positivity)))
  refine ⟨max D 32, fun E _ _ _ _ _ ρ hρ hr hdim N t hN ht => ?_⟩
  have hR1 := hD (Module.finrank ℝ E) ((le_max_left _ _).trans hdim)
  have d32 : (32:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (le_max_right _ _).trans hdim
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have d0 : 0 < d := by linarith
  set s := δ * d with hs
  have s0 : 0 < s := by positivity
  set B := η * d with hB
  have B0 : 0 < B := by positivity
  set w := 2 / δ * √V * (√d)⁻¹ with hw
  have fbb (n : ℕ) (hn : (n:ℝ) ≤ α * d) {x : ℝ} (hx : x ≤ (S₁ + δ) * d) : fb c C n x ≤ √V * √d := by
    unfold fb
    rw [← Real.sqrt_mul V0]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right hn (sq_nonneg (Real.log C - Real.log c))
    rw [hV]; linarith
  have G := grow ch hρ
  have step : ∀ n < N, ∀ x, 0 ≤ x → x ≤ S₁ * d → |At ch ρ (n + 1) x.toNNReal - At ch ρ n x.toNNReal - F (qt ch ρ n x.toNNReal)| ≤
      er (fun n t => qt ch ρ n t.toNNReal) ε1 K s w n x := fun n hn x hx hxT => by
    have h2 := st E ρ hρ hr n x.toNNReal s.toNNReal (Real.toNNReal_pos.mpr s0)
    refine h2.trans ?_
    unfold er
    simp only
    rw [Real.toNNReal_add hx zero_le_one, Real.toNNReal_add hx s0.le, Real.toNNReal_one, Real.coe_toNNReal x hx, Real.coe_toNNReal s s0.le]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hK)
    have n1 : (n:ℝ) ≤ α * d := le_trans (by exact_mod_cast hn.le) hN
    have f1 := fbb n n1 (x := x + s) (by rw [hs]; linarith)
    have f2 := fbb n n1 (x := x) (by linarith [mul_nonneg δ0.le d0.le])
    have sd0 : 0 < √d := Real.sqrt_pos.mpr d0
    calc 1 / s * (fb c C n (x + s) + fb c C n x) ≤ 1 / s * (√V * √d + √V * √d) := mul_le_mul_of_nonneg_left (add_le_add f1 f2) (by positivity)
      _ = w := by
        rw [hw, hs]
        have : d = √d * √d := (Real.mul_self_sqrt d0.le).symm
        rw [show 1 / (δ * d) = 1 / (δ * (√d * √d)) by rw [← this]]
        field_simp; ring
  have b1 : ∀ x, 0 ≤ x → x ≤ S₁ * d → At ch ρ 0 x.toNNReal ≤ Us d F 0 x + 16 * S₁ := fun x hx hxT => by
    have h2 := prior_hi hρ hr hx (by have := d32; rw [hd] at this; exact_mod_cast (by linarith : (16:ℝ) < Module.finrank ℝ E))
    obtain ⟨r, hr1, hr2⟩ := psg_at (div_nonneg hx d0.le)
    have h3 := le_Us d0.le hm le_rfl hx hr1 (n := 0)
    have h4 : obj d F 0 x r = d * psg (x / d) := by rw [hr2, obj]; field_simp; ring
    rw [h4] at h3
    have h5 : 8 * x / (d - 16) ≤ 16 * S₁ := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_nonneg S10 (by linarith : 0 ≤ d - 32)]
    have h6 : At ch ρ 0 x.toNNReal = As ρ x := by
      change As ρ (x.toNNReal : ℝ) = _
      rw [Real.coe_toNNReal x hx]
    rw [h6]; linarith
  have b2 : ∀ r ∈ Icc 0 θ, ∀ x, 0 ≤ x → x ≤ S₁ * d → obj d F 0 x r ≤ At ch ρ 0 x.toNNReal := fun r hr' x hx _ => by
    have h2 := prior_lo hρ hx (by have := d32; rw [hd] at this; exact_mod_cast (by linarith : (0:ℝ) < Module.finrank ℝ E))
    have h3 := mul_le_mul_of_nonneg_left (psg_ge (hr'.2.trans_lt h1) (div_nonneg hx d0.le)) d0.le
    have h4 : obj d F 0 x r = d * ((r + Real.log (1 - r) + x / d * r) / 2) := by rw [obj]; field_simp; ring
    have h6 : At ch ρ 0 x.toNNReal = As ρ x := by
      change As ρ (x.toNNReal : ℝ) = _
      rw [Real.coe_toNNReal x hx]
    rw [h4, h6]; exact h3.trans h2
  have tT : (t:ℝ) + B + 2 * N * sl F θ ≤ S₁ * d := by
    have := mul_le_mul_of_nonneg_right hN Λ0
    rw [hS1, hB]; linarith
  obtain ⟨u1, u2⟩ := path G hF hm d0.le hK s0.le B0 step h0 h1 b1 b2 (NNReal.coe_nonneg t) tT
  rw [Real.toNNReal_coe] at u1 u2
  -- collect the errors
  have c0 : (0:ℝ) ≤ N := N.cast_nonneg
  have q0 : 0 ≤ F 1 - F θ + ε1 + K * ((1 + s) / B + w) := by
    have := hm ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1.le
    have : 0 ≤ w := by positivity
    have : 0 ≤ K * ((1 + s) / B + w) := by positivity
    linarith
  have q1 : F 1 - F θ + ε1 + K * ((1 + s) / B + w) ≤ 2 * ε1 + K * ((1 + s) / B + w) := by linarith
  have m1 := (mul_le_mul_of_nonneg_right hN q0).trans (mul_le_mul_of_nonneg_left q1 (by positivity))
  have m2 : (N:ℝ) * (2 * Λ' ^ 2 / B) ≤ α * d * (2 * Λ' ^ 2 / B) := mul_le_mul_of_nonneg_right hN (by positivity)
  have m3 : (t:ℝ) * (1 - θ) ≤ S₀ * d * ε1 := mul_le_mul ht hθ' (by linarith) (by positivity)
  have e5 : (1 + s) / B = 1 / η * d⁻¹ + δ / η := by rw [hs, hB]; field_simp
  have R1 : R d * d ≤ ε / 4 * d := mul_le_mul_of_nonneg_right hR1.le d0.le
  have R2 : R d * d = 16 * S₁ + α * d * (K * (1 / η * d⁻¹)) + α * d * (2 * Λ' ^ 2 / B) + α * d * (K * w) := by
    simp only [hR, hw, hB]; field_simp
  have E1 := mul_le_mul_of_nonneg_right e11 d0.le
  have E2 := mul_le_mul_of_nonneg_right δ1 d0.le
  have E3 : B / 2 = ε / 4 * d := by rw [hB, hη]; ring
  have p1 : 0 ≤ α * d * (2 * Λ' ^ 2 / B) := by positivity
  have p2 : 0 ≤ S₀ * ε1 * d := by positivity
  rw [e5] at m1 u1 u2
  rw [abs_le]
  constructor
  · linarith
  · linarith

end Full
