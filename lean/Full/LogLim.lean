import Full.LogLik
import Full.Limit
/-! Proposition 8: the limit of the log likelihood per row. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}

theorem cut_log {x K : ℝ} (hx : 0 ≤ x) (hK : 1 ≤ K) : 0 ≤ x * (Real.log x - Real.log (min x K)) ∧
    x * (Real.log x - Real.log (min x K)) ≤ |x * Real.log x| := by
  rcases le_total x K with h | h
  · rw [min_eq_left h, sub_self, mul_zero]; exact ⟨le_rfl, abs_nonneg _⟩
  · have x1 := hK.trans h
    rw [min_eq_right h]
    have h1 := Real.log_le_log (by linarith) h
    have h2 := Real.log_nonneg hK
    have h3 := Real.log_nonneg x1
    rw [abs_of_nonneg (mul_nonneg hx h3)]
    exact ⟨mul_nonneg hx (by linarith), mul_le_mul_of_nonneg_left (by linarith) hx⟩

/-- Approximation by bounded densities in relative entropy. -/
theorem approx_kl (ch : Chan π h) {ε : ℝ} (hε : 0 < ε) : ∃ h' c C, 0 < c ∧ (∀ m x, c ≤ h' m x) ∧ (∀ m x, h' m x ≤ C) ∧ Chan π h' ∧
    Integrable (fun p : S × ℝ => Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) (markLaw π h) ∧
    ∫ p : S × ℝ, (Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) ∂(markLaw π h) ≤ ε := by
  have := ch.prob
  set ν := π.prod g1 with hν
  set f : S × ℝ → ℝ := fun p => h p.1 p.2 with hf
  have mf : Measurable f := ch.meas
  have f0 (p) : 0 ≤ f p := ch.nn _ _
  have i1 : Integrable f ν := ch.int
  have il : Integrable (fun p => f p * Real.log (f p)) ν := by
    refine ((ch.ent.fun_add i1).sub (integrable_const 1)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, klFun, hf]; ring
  have mk (K : ℝ) : Measurable fun p => f p * (Real.log (f p) - Real.log (min (f p) K)) := by fun_prop
  have lim : Tendsto (fun k : ℕ => ∫ p, f p * (Real.log (f p) - Real.log (min (f p) (k + 1 : ℝ))) ∂ν) atTop (𝓝 (∫ _, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |f p * Real.log (f p)|) (fun k => (mk _).aestronglyMeasurable) il.abs
      (fun k => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · have := cut_log (f0 p) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)] : (1:ℝ) ≤ k + 1)
      rw [Real.norm_of_nonneg this.1]; exact this.2
    · obtain ⟨N, hN⟩ := exists_nat_ge (f p)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk => ?_)
      have : f p ≤ (k:ℝ) + 1 := hN.trans ((Nat.cast_le.mpr hk).trans (by linarith))
      change 0 = f p * (Real.log (f p) - Real.log (min (f p) (k + 1 : ℝ)))
      rw [min_eq_left this, sub_self, mul_zero]
  simp only [integral_zero] at lim
  obtain ⟨k, hk⟩ := (lim.eventually (Iio_mem_nhds (half_pos hε))).exists
  set K : ℝ := k + 1 with hKd
  have K1 : 1 ≤ K := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set δ := ε / 2 with hδ
  have δ0 : 0 < δ := half_pos hε
  have im : Integrable (fun p => min (f p) K + δ) ν := by
    refine Integrable.of_bound (by fun_prop) (K + δ) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (add_nonneg (le_min (f0 p) (by linarith)) δ0.le)]
    linarith [min_le_right (f p) K]
  set Z := ∫ p, (min (f p) K + δ) ∂ν with hZ
  have Z1 : δ ≤ Z := by
    have := integral_mono (integrable_const δ) im fun p => (by linarith [le_min (f0 p) (by linarith : 0 ≤ K)] : δ ≤ min (f p) K + δ)
    simpa using this
  have Z0 : 0 < Z := δ0.trans_le Z1
  have Z2 : Z ≤ 1 + δ := by
    have h1 := integral_mono im (i1.fun_add (integrable_const δ)) fun p => (by linarith [min_le_left (f p) K] : min (f p) K + δ ≤ f p + δ)
    have h2 : ∫ p, f p ∂ν = 1 := ch.one
    rw [integral_add i1 (integrable_const δ), h2] at h1
    simpa using h1
  set h' : S → ℝ → ℝ := fun m x => (min (h m x) K + δ) / Z with hh'
  have low (m x) : δ / Z ≤ h' m x := by
    refine div_le_div_of_nonneg_right ?_ Z0.le
    linarith [le_min (ch.nn m x) (by linarith : 0 ≤ K)]
  have high (m x) : h' m x ≤ (K + δ) / Z := div_le_div_of_nonneg_right (by linarith [min_le_right (h m x) K]) Z0.le
  have c0 : 0 < δ / Z := div_pos δ0 Z0
  have mh' : Measurable (Function.uncurry h') := ((ch.meas.min measurable_const).add_const δ).div_const Z
  have one : ∫ p : S × ℝ, h' p.1 p.2 ∂ν = 1 := by
    have : ∫ p : S × ℝ, h' p.1 p.2 ∂ν = ∫ p, (min (f p) K + δ) / Z ∂ν := rfl
    rw [this, integral_div, ← hZ, div_self Z0.ne']
  have ch' : Chan π h' := chan_bd ch.prob mh' (fun m x => c0.le.trans (low m x)) high one
  have key (p : S × ℝ) : f p * (Real.log (f p) - Real.log (h' p.1 p.2)) ≤ f p * (Real.log (f p) - Real.log (min (f p) K)) + f p * δ := by
    rcases (f0 p).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have m0 : 0 < min (f p) K := lt_min h0 (by linarith)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      have e1 : h' p.1 p.2 = (min (f p) K + δ) / Z := rfl
      rw [e1, Real.log_div (by linarith) Z0.ne']
      have h1 := Real.log_le_log m0 (by linarith : min (f p) K ≤ min (f p) K + δ)
      have h2 := Real.log_le_sub_one_of_pos Z0
      linarith
  have iψ : Integrable (fun p => f p * (Real.log (f p) - Real.log (h' p.1 p.2))) ν := by
    set B := |Real.log (δ / Z)| + |Real.log ((K + δ) / Z)| with hB
    have hb (p : S × ℝ) : |Real.log (h' p.1 p.2)| ≤ B := by
      have h1 := Real.log_le_log c0 (low p.1 p.2)
      have h2 := Real.log_le_log (c0.trans_le (low p.1 p.2)) (high p.1 p.2)
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log (δ / Z)), abs_nonneg (Real.log ((K + δ) / Z))]
      · linarith [le_abs_self (Real.log ((K + δ) / Z)), abs_nonneg (Real.log (δ / Z))]
    have ml : Measurable fun p : S × ℝ => Real.log (h' p.1 p.2) := Real.measurable_log.comp mh'
    have i2 : Integrable (fun p : S × ℝ => f p * Real.log (h' p.1 p.2)) ν := i1.mul_bdd ml.aestronglyMeasurable (Eventually.of_forall hb)
    exact (il.sub i2).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  refine ⟨h', δ / Z, (K + δ) / Z, c0, low, high, ch', (mark_intble ch).mpr iψ, ?_⟩
  rw [mark_int ch]
  have i3 : Integrable (fun p => f p * (Real.log (f p) - Real.log (min (f p) K))) ν := by
    refine il.abs.mono' (mk K).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have := cut_log (f0 p) K1
    rw [Real.norm_of_nonneg this.1]; exact this.2
  have h1 := integral_mono iψ (i3.fun_add (i1.mul_const δ)) key
  have h2 : ∫ p, f p ∂ν = 1 := ch.one
  rw [integral_add i3 (i1.mul_const δ), integral_mul_const, h2, one_mul] at h1
  have h3 : ∫ p, f p * (Real.log (f p) - Real.log (min (f p) K)) ∂ν < ε / 2 := hk
  refine h1.trans ?_
  rw [hδ]; linarith

/-- **The log likelihood is close to its mean**, uniformly in the number of rows and the side strength. -/
theorem fl_small (ch : Chan π h) {α S₀ ε : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S₀) (hε : 0 < ε) : ∃ D : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E), Sph ρ → Ex.Rot ρ → D ≤ Module.finrank ℝ E → ∀ (N : ℕ) (t : ℝ≥0), (N:ℝ) ≤ α * Module.finrank ℝ E →
      (t:ℝ) ≤ S₀ * Module.finrank ℝ E → (dat ch E N t).fl ρ ((dat ch E N t).inf ρ) ≤ ε * Module.finrank ℝ E := by
  set δ := ε / (8 * (α + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨h', c, C, c0, lo, hi, ch', hψ, hk⟩ := approx_kl ch δ0
  set o := (Real.log C - Real.log c) ^ 2 with ho
  have o0 : 0 ≤ o := sq_nonneg _
  set W := 16 * S₀ + α * o with hW
  have W0 : 0 ≤ W := by positivity
  obtain ⟨D, hD⟩ := exists_nat_ge (max (16 / ε) (64 * W / ε ^ 2))
  refine ⟨D, fun E _ _ _ _ _ ρ hρ hr hd N t hN ht => ?_⟩
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hdd
  have hd' : (D:ℝ) ≤ d := Nat.cast_le.mpr hd
  have d1 : 16 / ε ≤ d := (le_max_left _ _).trans (hD.trans hd')
  have d2 : 64 * W / ε ^ 2 ≤ d := (le_max_right _ _).trans (hD.trans hd')
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  rw [div_le_iff₀ hε] at d1
  rw [div_le_iff₀ (by positivity)] at d2
  refine (fl_cross ch N t ch' c0 lo hi hρ hr hψ).trans ?_
  have h1 : (N:ℝ) * ∫ p : S × ℝ, (Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) ∂(markLaw π h) ≤ ε / 8 * d := by
    refine (mul_le_mul_of_nonneg_left hk N.cast_nonneg).trans ((mul_le_mul_of_nonneg_right hN δ0.le).trans ?_)
    have : α * δ ≤ ε / 8 := by
      rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc α * d * δ = (α * δ) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this d0
  have h2 : √(16 * t + N * o) ≤ ε / 8 * d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have a1 : 16 * (t:ℝ) + N * o ≤ W * d := by
      have := mul_le_mul_of_nonneg_right hN o0
      rw [hW]; nlinarith
    refine a1.trans ?_
    have a2 := mul_le_mul_of_nonneg_right d2 d0
    nlinarith
  linarith

/-- **Proposition 8, log likelihood.** Under the planted law, the log likelihood ratio of the observations divided by `n` tends in
probability to the same limit as the relative entropy divided by `n`. -/
theorem loglik_limit (ch : Chan π h) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (hmax : IsMaxOn (Jp (Psi π h) (u ^ 2) s) (Ico 0 1) p) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s
      {ω | ε ≤ |llr (obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s) (nullLaw π (EuclideanSpace ℝ (Fin (d k))) (n k)) ω / n k -
        Jp (Psi π h) (u ^ 2) s p|}) atTop (𝓝 0) := by
  have := ch.prob
  have u2 : 0 < u ^ 2 := by positivity
  have n0 : ∀ᶠ k in atTop, (0:ℝ) < n k := (hn.eventually_gt_atTop 0).mono fun k hk => Nat.cast_pos.mpr hk
  have hlow : ∀ᶠ k in atTop, u ^ 2 / 2 * n k ≤ d k := by
    filter_upwards [n0, hd.eventually (Ioi_mem_nhds (half_lt_self u2))] with k hk h1
    exact ((lt_div_iff₀ hk).mp h1).le
  have hup : ∀ᶠ k in atTop, (d k : ℝ) ≤ 2 * u ^ 2 * n k := by
    filter_upwards [n0, hd.eventually (Iio_mem_nhds (by linarith : u ^ 2 < 2 * u ^ 2))] with k hk h1
    exact ((div_lt_iff₀ hk).mp h1).le
  have dinf : Tendsto d atTop atTop := by
    have h1 : Tendsto (fun k => u ^ 2 / 2 * (n k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by positivity)
    exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hlow h1)
  have lim := entropy_limit ch hu hs hp hmax hn hd
  set J := Jp (Psi π h) (u ^ 2) s p with hJ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, δ0, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
    rcases eq_or_ne η ⊤ with rfl | ht
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  obtain ⟨D, hD⟩ := fl_small ch (α := 2 / u ^ 2) (S₀ := s) (ε := δ * ε / (4 * u ^ 2)) (by positivity) hs (by positivity)
  filter_upwards [n0, hlow, hup, dinf.eventually_ge_atTop (max D 1), lim.eventually (Metric.ball_mem_nhds J (half_pos hε))] with k hk h2 h3 h4 h5
  have d1 : 1 ≤ d k := (le_max_right _ _).trans h4
  have : Nonempty (Fin (d k)) := ⟨⟨0, d1⟩⟩
  set F := EuclideanSpace ℝ (Fin (d k)) with hF
  have hf : Module.finrank ℝ F = d k := finrank_euclideanSpace_fin
  have hρ : Sph (sphU F) := sphU_sph
  have := hρ.prob
  set A := dat ch F (n k) (sst F s) with hA
  have h6 : A.fl (sphU F) (A.inf (sphU F)) ≤ δ * ε / 2 * n k := by
    refine (hD F (sphU F) hρ sphU_rot (by rw [hf]; exact (le_max_left _ _).trans h4) (n k) (sst F s)
      (by rw [hf, div_mul_eq_mul_div, le_div_iff₀ u2]; linarith) (by rw [sst_coe hs])).trans ?_
    rw [hf]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have h7 : |A.inf (sphU F) / n k - J| < ε / 2 := by
    have h0 : 0 ≤ At ch (sphU F) (n k) (sst F s) := Ex.inf_nn _ _
    rw [obs_kl ch hρ (n k) hs, ENNReal.toReal_ofReal h0, ← dat_inf ch hρ] at h5
    exact h5
  rw [obs_eq ch hρ (n k) hs]
  refine le_trans ?_ hδη
  have := A.law_prob hρ
  set G : A.Ω → ℝ := fun ω => |Real.log (A.ev (sphU F) ω) - A.inf (sphU F)| with hG
  have mG : Measurable G := ((Real.measurable_log.comp (A.ev_meas _)).sub_const _).abs
  have iG : Integrable G (A.law (sphU F)) := by
    rw [Ex.law, integrable_withDensity_iff_integrable_smul' (A.ev_meas _).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (A.fl_int hρ (A.inf (sphU F))).congr (Eventually.of_forall fun ω => ?_)
    simp only [ENNReal.toReal_ofReal (A.ev_nn _ ω), smul_eq_mul, hG]
  have eG : ∫ ω, G ω ∂(A.law (sphU F)) ≤ δ * ε / 2 * n k := (A.law_int hρ G).le.trans h6
  have hae : ∀ᵐ ω ∂(A.law (sphU F)), llr (A.law (sphU F)) A.P ω = Real.log (A.ev (sphU F) ω) := by
    refine (A.law_ac _).ae_le ((A.law_rn hρ).mono fun ω hω => ?_)
    rw [llr, hω, ENNReal.toReal_ofReal (A.ev_nn _ ω)]
  have hsub : (A.law (sphU F)) {ω | ε ≤ |llr (A.law (sphU F)) A.P ω / n k - J|} ≤ (A.law (sphU F)) {ω | ε / 2 * n k ≤ G ω} := by
    refine measure_mono_ae (hae.mono fun ω hω (h8 : ε ≤ |llr (A.law (sphU F)) A.P ω / n k - J|) => ?_)
    rw [hω] at h8
    change ε / 2 * n k ≤ |Real.log (A.ev (sphU F) ω) - A.inf (sphU F)|
    have h9 := abs_sub_le (Real.log (A.ev (sphU F) ω) / n k) (A.inf (sphU F) / n k) J
    rw [← sub_div, abs_div, abs_of_pos hk] at h9
    have h10 : ε / 2 ≤ |Real.log (A.ev (sphU F) ω) - A.inf (sphU F)| / n k := by linarith
    rwa [le_div_iff₀ hk] at h10
  refine hsub.trans ?_
  have hc : 0 < ε / 2 * n k := by positivity
  have h11 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) iG (ε / 2 * n k)
  have h12 : (A.law (sphU F)).real {ω | ε / 2 * n k ≤ G ω} ≤ δ := by
    refine le_of_mul_le_mul_left ((h11.trans eG).trans (le_of_eq ?_)) hc
    ring
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h12

end Full
