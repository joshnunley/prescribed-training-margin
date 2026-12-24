import Full.Un4
import Full.Jl
/-! **A good candidate**: the posterior mean direction of a listed model is nearly as good as any rule, for some number of rows in a window. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f s g : ℝ → ℝ} {v w : E} {ρ : Measure E}

/-- The mean under the joint law of direction and rows. -/
theorem Ex.jl_int (e : Ex E) (hρ : Sph ρ) {F : E × e.Ω → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ᵐ v ∂ρ, ∀ ω, |F (v, ω)| ≤ B) :
    Integrable (fun q : e.Ω × E => e.L q.1 q.2 * F (q.2, q.1)) (e.P.prod ρ) ∧ ∫ q, F q ∂(e.jl ρ) = ∫ ω, ∫ v, e.L ω v * F (v, ω) ∂ρ ∂e.P := by
  have := hρ.prob
  have mL := e.meas
  have mL' : Measurable fun q : e.Ω × E => e.L q.1 q.2 := mL
  have mF' : Measurable fun q : e.Ω × E => F (q.2, q.1) := mF.comp measurable_swap
  have i : Integrable (fun q : e.Ω × E => e.L q.1 q.2 * F (q.2, q.1)) (e.P.prod ρ) := by
    refine ((e.joint hρ).norm.mul_const B).mono' (mL'.mul mF').aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hF] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hq _) (norm_nonneg _)
  refine ⟨i, ?_⟩
  rw [Ex.jl, integral_withDensity_eq_integral_toReal_smul e.jl_dens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_prod (f := fun q : e.Ω × E => e.L q.1 q.2 * F (q.2, q.1)) i,
    ← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Prod.swap, ENNReal.toReal_ofReal (e.nn _ _), smul_eq_mul]

/-- The direction of the posterior mean under the working model `s`. -/
def cnd (ρ : Measure E) (s : ℝ → ℝ) {m : ℕ} (x : Fin m → E) : E := dr (m1d s • ∫ v, pfm s x v • v ∂ρ)

theorem cnd_meas [SFinite ρ] (ms : Measurable s) (m : ℕ) : Measurable (cnd ρ s (m := m)) := by
  have h : Measurable (Function.uncurry fun (x : Fin m → E) (v : E) => pfm s x v • v) := (pfm_meas ms m).smul measurable_snd
  exact dr_meas.comp ((h.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable.const_smul (m1d s))

/-- **Comparison of the candidate with any rule.** -/
theorem cnd_gain (D : Dns f) (S : Bdd s) (hρ : Sph ρ) {m : ℕ} {W : (Fin m → E) → E} (mW : Measurable W) (hW : ∀ x, ‖W x‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    m1d f * ∫ q, ⟪q.1, W q.2⟫ ∂((rxs E D m).jl ρ) ≤ m1d f * ∫ q, ⟪q.1, cnd ρ s q.2⟫ ∂((rxs E D m).jl ρ) + 4 * t * (2 + m2d f + m2d s) + (2 * t)⁻¹ * (an ρ f s (m + 1) - an ρ f s m) := by
  have := hρ.prob
  have mc := cnd_meas (ρ := ρ) S.meas m
  have c1 (x : Fin m → E) : ‖cnd ρ s x‖ ≤ 1 := dr_le _
  have bd (U : (Fin m → E) → E) (hU : ∀ x, ‖U x‖ ≤ 1) : ∀ᵐ v ∂ρ, ∀ x, |⟪v, U x⟫| ≤ 1 := hρ.nm.mono fun v hv x => (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul]; exact hU x)
  obtain ⟨i1, e1⟩ := (rxs E D m).jl_int hρ (F := fun q => ⟪q.1, W q.2⟫) (measurable_fst.inner (mW.comp measurable_snd)) (bd W hW)
  obtain ⟨i2, e2⟩ := (rxs E D m).jl_int hρ (F := fun q => ⟪q.1, cnd ρ s q.2⟫) (measurable_fst.inner (mc.comp measurable_snd)) (bd _ c1)
  obtain ⟨c, C, c0, hc⟩ := S.pfm (E := E) m
  have h := an_step D S hρ (m := m) (w := fun x => W x - cnd ρ s x) (mW.sub mc) (fun x => (norm_sub_le _ _).trans (by linarith [hW x, c1 x])) (fun x => ?_) ht
  · have e : ∫ x : Fin m → E, ∫ v, pfm f x v * ⟪v, W x - cnd ρ s x⟫ ∂ρ ∂(Measure.pi fun _ : Fin m => stdGaussian E) = ∫ q, ⟪q.1, W q.2⟫ ∂((rxs E D m).jl ρ) - ∫ q, ⟪q.1, cnd ρ s q.2⟫ ∂((rxs E D m).jl ρ) := by
      rw [e1, e2, ← integral_sub i1.integral_prod_left i2.integral_prod_left]
      refine integral_congr_ae ?_
      filter_upwards [i1.prod_right_ae, i2.prod_right_ae] with x h1 h2
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [inner_sub_right, mul_sub]; rfl
    rw [e] at h; linarith
  · have mK : Measurable (pfm s x) := (pfm_meas S.meas m).comp measurable_prodMk_left
    have iK := (mean_rng (ρ := ρ) mK (hc x)).1
    have iv : Integrable (fun v => pfm s x v • v) ρ := by
      refine iK.norm.mono' (mK.smul measurable_id).aestronglyMeasurable (hρ.nm.mono fun v hv => ?_)
      rw [norm_smul, hv, mul_one]
    set b := m1d s • ∫ v, pfm s x v • v ∂ρ with hb
    have eb (u : E) : m1d s * ∫ v, pfm s x v * ⟪v, u⟫ ∂ρ = ⟪b, u⟫ := by
      rw [hb, real_inner_smul_left, real_inner_comm, ← integral_inner iv]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only; rw [real_inner_smul_right, real_inner_comm])
    rw [eb, inner_sub_right]
    have h1 : ⟪b, W x⟫ ≤ ‖b‖ := (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hW x))
    have h2 : ⟪b, cnd ρ s x⟫ = ‖b‖ := by
      change ⟪b, dr b⟫ = ‖b‖
      nth_rewrite 1 [← norm_dr b]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      by_cases h0 : b = 0
      · simp [h0]
      · rw [dr_norm h0]; ring
    linarith

theorem an_zero (hρ : Sph ρ) (f s : ℝ → ℝ) : an ρ f s 0 = 0 := by
  have := hρ.prob
  simp [an, pfm, lrt]

/-- **A good candidate exists in every window.** The model `sfu k` is chosen from `f`, the loss `δ` and the window only. -/
theorem cand_ex (D : Dns f) (h1 : 0 < m1d f) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (e1 : ε < 1) : ∃ k N : ℕ, ∀ n ≥ N, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E), Sph ρ → ∃ m : ℕ, (1 - ε) * n ≤ m ∧ (m : ℝ) ≤ (1 - ε / 2) * n ∧ ∀ W : (Fin m → E) → E, Measurable W → (∀ x, ‖W x‖ ≤ 1) →
      ∫ q, ⟪q.1, W q.2⟫ ∂((rxs E D m).jl ρ) ≤ ∫ q, ⟪q.1, cnd ρ (sfu k) q.2⟫ ∂((rxs E D m).jl ρ) + δ := by
  obtain ⟨M, hM⟩ := sfu_dense D
  set μ := m1d f with hμ
  set K := 2 + m2d f + |M| with hK
  have K0 : 0 < K := by have := D.m2_nn; have := abs_nonneg M; positivity
  set t := δ * μ / (8 * K) with htd
  have ht : 0 < t := by positivity
  set Δ := t * δ * μ with hΔ
  have Δ0 : 0 < Δ := by positivity
  obtain ⟨k, k1, k2⟩ := hM (ε * Δ / 8) (by positivity)
  have S := sfu_bdd k
  refine ⟨k, ⌈8 / ε⌉₊ + 1, fun n hn E _ _ _ _ _ ρ hρ => ?_⟩
  have n8 : 8 ≤ ε * n := by
    have : 8 / ε ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
    rwa [div_le_iff₀ hε, mul_comm] at this
  have n0 : 0 < (n:ℝ) := by nlinarith
  set m0 := ⌈(1 - ε) * n⌉₊ with hm0
  set m1 := ⌊(1 - ε / 2) * n⌋₊ with hm1
  have a0 : (m0 : ℝ) < (1 - ε) * n + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have a1 : (1 - ε / 2) * n < m1 + 1 := Nat.lt_floor_add_one _
  have a2 : (m1 : ℝ) ≤ (1 - ε / 2) * n := Nat.floor_le (by nlinarith)
  have lt : (m0 : ℝ) + ε * n / 4 ≤ m1 := by nlinarith
  have le : m0 ≤ m1 := by have : (m0 : ℝ) ≤ m1 := by nlinarith
                          exact_mod_cast this
  have mono : Monotone (an ρ f (sfu k)) := monotone_nat_of_le_succ (an_mono D S hρ)
  obtain ⟨m, hm, dm⟩ : ∃ m ∈ Finset.Ico m0 m1, an ρ f (sfu k) (m + 1) - an ρ f (sfu k) m ≤ Δ := by
    by_contra! h
    have s1 := Finset.sum_le_sum fun m hm => (h m hm).le
    rw [Finset.sum_Ico_sub _ le, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub le] at s1
    have s2 := an_le D S hρ m1
    have s3 : 0 ≤ an ρ f (sfu k) m0 := by rw [← an_zero hρ f (sfu k)]; exact mono (Nat.zero_le _)
    have s4 : (m1 : ℝ) * rel f (sfu k) ≤ n * (ε * Δ / 8) := (mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    have s5 : ε * n / 4 * Δ ≤ (m1 - m0) * Δ := mul_le_mul_of_nonneg_right (by linarith) Δ0.le
    have : 0 < ε * n * Δ := by positivity
    nlinarith
  rw [Finset.mem_Ico] at hm
  refine ⟨m, (Nat.le_ceil _).trans (by exact_mod_cast hm.1), le_trans (by exact_mod_cast hm.2.le) a2, fun W mW hW => ?_⟩
  have g := cnd_gain D S hρ mW hW ht
  have g1 : 4 * t * (2 + m2d f + m2d (sfu k)) ≤ δ * μ / 2 := by
    have : 4 * t * (2 + m2d f + m2d (sfu k)) ≤ 4 * t * K := mul_le_mul_of_nonneg_left (by have := le_abs_self M; have : m2d (sfu k) ≤ M := k2; linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [htd]; field_simp; ring
  have g2 : (2 * t)⁻¹ * (an ρ f (sfu k) (m + 1) - an ρ f (sfu k) m) ≤ δ * μ / 2 := by
    refine (mul_le_mul_of_nonneg_left dm (by positivity)).trans (le_of_eq ?_)
    rw [hΔ]; field_simp
  have : μ * ∫ q, ⟪q.1, W q.2⟫ ∂((rxs E D m).jl ρ) ≤ μ * (∫ q, ⟪q.1, cnd ρ (sfu k) q.2⟫ ∂((rxs E D m).jl ρ) + δ) := by rw [mul_add]; linarith
  exact le_of_mul_le_mul_left this h1
end Full
