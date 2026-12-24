import Full.Over
/-! Concentration of the overlap of two posterior draws at the maximizer of the entropy objective. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {l p : ℝ}

theorem twice_nhds : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => 2 * s) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos two_pos (mem_Ioi.mp hs)

theorem qt_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ᶠ k in Rg l, |qt ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) - p| ≤ ε := by
  filter_upwards [qt_near ch hl hu hε] with s ⟨η, η0, hs⟩
  exact hs S π h ch fun q _ => by rw [sub_self, abs_zero]; exact η0.le

/-- The log likelihood has small fluctuations in the proportional limit. -/
theorem fl_lim (ch : Chan π h) (hl : 0 < l) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).fl (sphU (Ed k.1)) ((dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).inf (sphU (Ed k.1))) ≤ ε * k.1 := by
  obtain ⟨D, hD⟩ := fl_small ch (α := 2 / l) (S₀ := s) (by positivity) hs hε
  filter_upwards [Rg.low hl, (Rg.dim hl).eventually_ge_atTop (max (D:ℝ) 1)] with k h2 h4
  have d1 : 1 ≤ k.1 := by exact_mod_cast (le_max_right _ _).trans h4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hf := ed_dim k.1
  have h5 := hD (Ed k.1) (sphU _) sphU_sph sphU_rot (by rw [hf]; exact_mod_cast (le_max_left _ _).trans h4) k.2 (sst (Ed k.1) s)
    (by rw [hf, div_mul_eq_mul_div, le_div_iff₀ hl]; linarith) (by rw [sst_coe hs])
  rwa [hf] at h5

/-- **Two posterior draws have overlap close to the maximizer.** -/
theorem dv_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ᶠ k in Rg l, (dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).av (fun σ => dv σ p) (sphU (Ed k.1)) ≤ ε := by
  set δ := ε / 4 with hδ
  have δ0 : 0 < δ := by positivity
  set D := 4 * (1 / δ + 1 / δ ^ 3) with hD
  have D0 : 0 ≤ D := by positivity
  set ε1 := ε / (4 * (2 * D + 5)) with hε1
  have e10 : 0 < ε1 := by positivity
  have e11 : (2 * D + 5) * ε1 = ε / 4 := by rw [hε1]; field_simp
  filter_upwards [qt_lim ch hl hu e10, twice_nhds.eventually (qt_lim ch hl hu e10), self_mem_nhdsWithin] with s h1 h2 s0
  have s0 : 0 < s := s0
  filter_upwards [h1, h2, fl_lim ch hl s0.le (by positivity : 0 < s * ε / 32), fl_lim ch hl (by positivity : 0 ≤ 2 * s) (by positivity : 0 < s * ε / 32),
    (Rg.dim hl).eventually_ge_atTop (max (1 / s) 1)] with k k1 k2 f1 f2 k4
  have d1 : 1 ≤ k.1 := by exact_mod_cast (le_max_right _ _).trans k4
  have d2 : 1 ≤ s * k.1 := by
    have := (le_max_left _ _).trans k4
    rwa [div_le_iff₀ s0, mul_comm] at this
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hf := ed_dim k.1
  set E := Ed k.1
  have hρ : Sph (sphU E) := sphU_sph
  set t := sst E s with ht
  have tc : (t : ℝ) = s * k.1 := by rw [ht, sst_coe s0.le, hf]
  have t2 : t + t = sst E (2 * s) := by rw [ht, sst_add s0.le s0.le, two_mul]
  have t0 : 0 < t := by rw [← NNReal.coe_pos, tc]; linarith
  have e0 : (dat ch E k.2 t).av (fun σ => dv σ p) (sphU E) = (ex ch E k.2 t).av (fun σ => dv σ p) (sphU E) := (Ex.fam_iso (sd E t) (rw1 E ch) k.2).av hρ (obs_dv p)
  have ef (t : ℝ≥0) (M : ℝ) : (dat ch E k.2 t).fl (sphU E) M = (ex ch E k.2 t).fl (sphU E) M := (Ex.fam_iso (sd E t) (rw1 E ch) k.2).fl hρ M
  rw [e0]
  rw [ef] at f1 f2
  set q := qt ch (sphU E) k.2 t with hq
  rw [← t2] at k2 f2
  have a1 := overlap_of ch hρ k.2 t t0 f1 f2
  have a2 := dv_step ch hρ k.2 t δ0
  have a3 : qt ch (sphU E) k.2 (t + 1) ≤ qt ch (sphU E) k.2 (t + t) := by
    have h1t : (1:ℝ≥0) ≤ t := by rw [← NNReal.coe_le_coe, tc]; simpa using d2
    have := qt_mono ch hρ k.2 (t + 1) (t - 1)
    rwa [add_assoc, add_tsub_cancel_of_le h1t] at this
  have a4 : (ex ch E k.2 t).av (fun σ => dv σ p) (sphU E) ≤ (ex ch E k.2 t).av (fun σ => dv σ q) (sphU E) + |q - p| := by
    refine (Ex.av_mono _ hρ (obs_dv p) ((obs_dv q).add (Obs.const |q - p|)) fun σ hσ => hσ.ball.dv_tri p q).trans (le_of_eq ?_)
    rw [Ex.av_add _ hρ (obs_dv q) (Obs.const _), Ex.av_const _ hρ]
  have b1 : 2 / (t:ℝ) * (s * ε / 32 * k.1 + s * ε / 32 * k.1) = ε / 8 := by
    rw [tc]; have : (k.1:ℝ) ≠ 0 := by positivity
    field_simp; norm_num
  rw [b1] at a1
  have k1' := abs_le.mp k1
  have k2' := abs_le.mp k2
  have c1 : qt ch (sphU E) k.2 (t + t) - q ≤ 2 * ε1 := by linarith
  have c2 : D * (qt ch (sphU E) k.2 (t + 1) - q) ≤ D * (2 * ε1) := mul_le_mul_of_nonneg_left (by linarith) D0
  refine a4.trans ?_
  linarith

end Full
