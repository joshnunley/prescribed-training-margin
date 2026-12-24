import Full.Cross
/-! The log likelihood of the data is close to its mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h' : S → ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

theorem mark_int (ch : Chan π h) (F : S × ℝ → ℝ) : ∫ p, F p ∂(markLaw π h) = ∫ p, h p.1 p.2 * F p ∂(π.prod g1) := by
  have hm : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  rw [markLaw, integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (ch.nn _ _), smul_eq_mul]

theorem mark_intble (ch : Chan π h) {F : S × ℝ → ℝ} : Integrable F (markLaw π h) ↔ Integrable (fun p => h p.1 p.2 * F p) (π.prod g1) := by
  have hm : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  rw [markLaw, integrable_withDensity_iff_integrable_smul' hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (ch.nn _ _), smul_eq_mul]

/-- Mark and margin of a row. -/
theorem row_mp (ch : Chan π h) {v : E} (hv : ‖v‖ = 1) :
    MeasurePreserving (fun y : S × E => (y.1, ⟪y.2, v⟫)) ((rw1 E ch).tr v) (markLaw π h) := by
  have := ch.prob
  have mT : Measurable fun y : S × E => (y.1, ⟪y.2, v⟫) := by fun_prop
  have mh : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  refine ⟨mT, ?_⟩
  have h1 := dens_map (π.prod (stdGaussian E)) mT mh
  rw [row_law hv] at h1
  exact h1

section
variable (ch : Chan π h) (n : ℕ) (t : ℝ≥0)

theorem dat_L (ω : (Fin n → S × E) × E) (v : E) :
    (dat ch E n t).L ω v = (∏ i, h (ω.1 i).1 ⟪(ω.1 i).2, v⟫) * Real.exp (en t (√t • ω.2) v) := rfl

theorem dat_tr {v : E} (hv : ‖v‖ = 1) : (dat ch E n t).tr v = (Measure.pi fun _ : Fin n => (rw1 E ch).tr v).prod ((sd E t).tr v) :=
  Ex.fam_tr _ _ n hv

/-- Mark and margin of the `i`-th row. -/
theorem dat_mp {v : E} (hv : ‖v‖ = 1) (i : Fin n) :
    MeasurePreserving (fun ω : (Fin n → S × E) × E => ((ω.1 i).1, ⟪(ω.1 i).2, v⟫)) ((dat ch E n t).tr v) (markLaw π h) := by
  have i1 := (rw1 E ch).tr_prob hv
  have i2 := (sd E t).tr_prob hv
  rw [dat_tr ch n t hv]
  exact (row_mp ch hv).comp (fst_mp (X := S × E) (Y := E) ((rw1 E ch).tr v) ((sd E t).tr v) i1 i2 i)

/-- Rotation of all rows and the side observation. -/
def rotD (R : E ≃ₗᵢ[ℝ] E) (ω : (Fin n → S × E) × E) : (Fin n → S × E) × E := (fun i => ((ω.1 i).1, R (ω.1 i).2), R ω.2)

theorem rotD_mp [IsProbabilityMeasure π] (R : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (rotD (S := S) n R) (nullLaw π E n) (nullLaw π E n) := by
  have h1 : MeasurePreserving R (stdGaussian E) (stdGaussian E) := ⟨R.continuous.measurable, stdGaussian_map R⟩
  exact (measurePreserving_pi _ _ fun _ : Fin n => (MeasurePreserving.id π).prod h1).prod h1

theorem dat_rot (R : E ≃ₗᵢ[ℝ] E) (ω : (Fin n → S × E) × E) (v : E) :
    (dat ch E n t).L (rotD n R ω) (R v) = (dat ch E n t).L ω v := by
  rw [dat_L, dat_L]
  simp only [rotD, R.inner_map_map]
  rw [en, en, ← map_smul, R.inner_map_map, R.norm_map]

theorem dat_ev_rot (hr : Ex.Rot ρ) (R : E ≃ₗᵢ[ℝ] E) (ω : (Fin n → S × E) × E) :
    (dat ch E n t).ev ρ (rotD n R ω) = (dat ch E n t).ev ρ ω :=
  Ex.ev_rot _ hr R fun v => dat_rot ch n t R ω v

/-- Sum over the rows of a function of mark and margin. -/
def rsum (ψ : S × ℝ → ℝ) (n : ℕ) (ω : (Fin n → S × E) × E) (v : E) : ℝ := ∑ i, ψ ((ω.1 i).1, ⟪(ω.1 i).2, v⟫)

theorem rsum_meas {ψ : S × ℝ → ℝ} (mψ : Measurable ψ) : Measurable (Function.uncurry (rsum (E := E) ψ n)) := by
  have h1 (i : Fin n) : Measurable fun p : ((Fin n → S × E) × E) × E => ψ ((p.1.1 i).1, ⟪(p.1.1 i).2, p.2⟫) := mψ.comp (by fun_prop)
  exact Finset.measurable_fun_sum Finset.univ fun i _ => h1 i

theorem rsum_law {ψ : S × ℝ → ℝ} (mψ : Measurable ψ) (hψ : Integrable ψ (markLaw π h)) {v : E} (hv : ‖v‖ = 1) :
    (Integrable (fun ω => rsum ψ n ω v) ((dat ch E n t).tr v) ∧
      ∫ ω, |rsum ψ n ω v| ∂((dat ch E n t).tr v) ≤ n * ∫ p, |ψ p| ∂(markLaw π h)) ∧
      ∫ ω, rsum ψ n ω v ∂((dat ch E n t).tr v) = n * ∫ p, ψ p ∂(markLaw π h) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ((Fin n → S × E) × E), μ = (dat ch E n t).tr v := ⟨_, rfl⟩
  have mp (i : Fin n) : MeasurePreserving (fun ω : (Fin n → S × E) × E => ((ω.1 i).1, ⟪(ω.1 i).2, v⟫)) μ (markLaw π h) := by
    rw [hμ]; exact dat_mp ch n t hv i
  have wi (i : Fin n) : Integrable (fun ω : (Fin n → S × E) × E => ψ ((ω.1 i).1, ⟪(ω.1 i).2, v⟫)) μ := (mp i).integrable_comp_of_integrable hψ
  have wm (i : Fin n) (F : ℝ → ℝ) (hF : Measurable F) :
      ∫ ω : (Fin n → S × E) × E, F (ψ ((ω.1 i).1, ⟪(ω.1 i).2, v⟫)) ∂μ = ∫ p, F (ψ p) ∂(markLaw π h) := by
    have hm : Measurable fun p => F (ψ p) := hF.comp mψ
    rw [← (mp i).map_eq, integral_map (mp i).measurable.aemeasurable hm.aestronglyMeasurable]
  have key : (Integrable (fun ω => rsum ψ n ω v) μ ∧ ∫ ω, |rsum ψ n ω v| ∂μ ≤ n * ∫ p, |ψ p| ∂(markLaw π h)) ∧
      ∫ ω, rsum ψ n ω v ∂μ = n * ∫ p, ψ p ∂(markLaw π h) := by
    unfold rsum
    have i3 := integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => wi i
    refine ⟨⟨i3, (integral_mono i3.abs (integrable_finsetSum _ fun i _ => (wi i).abs) fun ω => Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)⟩, ?_⟩
    · rw [integral_finsetSum _ fun i _ => (wi i).abs]
      simp_rw [fun i => wm i (fun x => |x|) measurable_norm]
      simp
    · rw [integral_finsetSum _ fun i _ => wi i]
      simp_rw [fun i => wm i (fun x => x) measurable_id]
      simp
  rw [hμ] at key
  exact key

theorem dat_log (ch' : Chan π h') {c : ℝ} (c0 : 0 < c) (lo : ∀ m x, c ≤ h' m x) (ω : (Fin n → S × E) × E) (v : E) :
    (dat ch E n t).L ω v * (Real.log ((dat ch E n t).L ω v) - Real.log ((dat ch' E n t).L ω v)) =
      (dat ch E n t).L ω v * rsum (fun p : S × ℝ => Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) n ω v := by
  rw [dat_L, dat_L]
  by_cases h0 : (∏ i, h (ω.1 i).1 ⟪(ω.1 i).2, v⟫) * Real.exp (en t (√t • ω.2) v) = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    have h1 := left_ne_zero_of_mul h0
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), h (ω.1 i).1 ⟪(ω.1 i).2, v⟫ ≠ 0 := Finset.prod_ne_zero_iff.mp h1
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin n)), h' (ω.1 i).1 ⟪(ω.1 i).2, v⟫ ≠ 0 := fun i _ => (c0.trans_le (lo _ _)).ne'
    rw [Real.log_mul h1 (Real.exp_pos _).ne', Real.log_mul (Finset.prod_ne_zero_iff.mpr h3) (Real.exp_pos _).ne', Real.log_prod h2, Real.log_prod h3]
    simp only [rsum, Finset.sum_sub_distrib]; ring

/-- Fluctuations of a bounded likelihood when the rows come from another channel. -/
theorem dat_cot (ch' : Chan π h') {c C : ℝ} (c0 : 0 < c) (lo : ∀ m x, c ≤ h' m x) (hi : ∀ m x, h' m x ≤ C) :
    (dat ch' E n t).Cot (dat ch E n t).tr (16 * t + n * (Real.log C - Real.log c) ^ 2) := by
  have cot : (dat ch' E n t).Cot (fun v => (Measure.pi fun _ : Fin n => (rw1 E ch).tr v).prod ((sd E t).tr v)) (16 * t + n * (Real.log C - Real.log c) ^ 2) :=
    Ex.Cot.fam (r := rw1 E ch') (R := (rw1 E ch).tr) (sd_con t) (fun v hv => (rw1 E ch).tr_prob hv) (fun v hv => (sd E t).tr_prob hv) c0
      (fun (ω : S × E) v => lo ω.1 ⟪ω.2, v⟫) (fun (ω : S × E) v => hi ω.1 ⟪ω.2, v⟫) n
  refine ⟨cot.pos, fun ρ hρ v hv => ?_, fun ρ hρ v hv => ?_⟩
  · have := cot.lp ρ hρ v hv
    rw [← dat_tr ch n t hv] at this
    exact this
  · have := cot.vr ρ hρ v hv
    rw [← dat_tr ch n t hv] at this
    exact this

/-- The mean of the comparison log likelihood does not depend on the direction. -/
theorem dat_mean [IsProbabilityMeasure π] (ch' : Chan π h') [SFinite ρ] (hr : Ex.Rot ρ) {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ ω, Real.log ((dat ch' E n t).ev ρ ω) ∂((dat ch E n t).tr v) = ∫ ω, Real.log ((dat ch' E n t).ev ρ ω) ∂((dat ch E n t).tr w) := by
  obtain ⟨R, rfl⟩ := Ex.rot_to (hw.trans hv.symm)
  exact Ex.mean_rot (dat ch E n t) R (rotD_mp (S := S) (π := π) n R) (dat_rot ch n t R) (Real.measurable_log.comp ((dat ch' E n t).ev_meas ρ))
    (fun ω => congrArg Real.log (dat_ev_rot ch' n t hr R ω)) w

/-- **Fluctuations of the log likelihood**, by comparison with a channel bounded above and below. -/
theorem fl_cross (ch' : Chan π h') {c C : ℝ} (c0 : 0 < c) (lo : ∀ m x, c ≤ h' m x) (hi : ∀ m x, h' m x ≤ C) (hρ : Sph ρ) (hr : Ex.Rot ρ)
    (hψ : Integrable (fun p : S × ℝ => Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) (markLaw π h)) :
    (dat ch E n t).fl ρ ((dat ch E n t).inf ρ) ≤
      2 * (n * ∫ p : S × ℝ, (Real.log (h p.1 p.2) - Real.log (h' p.1 p.2)) ∂(markLaw π h) + 2 + √(16 * t + n * (Real.log C - Real.log c) ^ 2)) := by
  have := hρ.prob
  have := ch.prob
  have mψ : Measurable fun p : S × ℝ => Real.log (h p.1 p.2) - Real.log (h' p.1 p.2) :=
    (Real.measurable_log.comp ch.meas).sub (Real.measurable_log.comp ch'.meas)
  obtain ⟨v0, hv0⟩ := hρ.nm.exists
  have cot := dat_cot (E := E) ch n t ch' c0 lo hi
  exact (dat ch E n t).fl_gen hρ (g := (dat ch' E n t).L) (dat ch' E n t).meas (rsum_meas n mψ)
    (fun ω v => mul_pos (Finset.prod_pos fun i _ => c0.trans_le (lo _ _)) (Real.exp_pos _))
    (fun ω => (dat ch' E n t).L_int (cot.pos ρ hρ ω)) (cot.pos ρ hρ) ((dat ch' E n t).ev_int hρ) ((dat ch' E n t).ev_one hρ)
    (dat_log ch n t ch' c0 lo) (fun v hv => (rsum_law ch n t mψ hψ hv).1) (fun v hv => (rsum_law ch n t mψ hψ hv).2.le)
    (cot.lp ρ hρ) (cot.vr ρ hρ) (fun v hv => dat_mean ch n t ch' hr hv hv0)
end

end Full
