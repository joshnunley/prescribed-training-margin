import Full.Fin4
/-! **Gaussian replacement for smooth channels with a weak side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem Smo.Xr_meas (T : Smo h h1 h2 c C Λ) (hp : p < 1) (i : Fin n) : Measurable fun q : Sb S E n × (Fin n → E) => Xr h h1 p q i := by
  have mu : Measurable fun q : Sb S E n × (Fin n → E) => dr q.1.1 := dr_meas.comp (by fun_prop)
  have mk (j : Fin n) : Measurable fun q : Sb S E n × (Fin n → E) => ks h h1 p (q.1.2.1 j).1 (√p * (q.1.2.1 j).2) :=
    (T.ks_meas hp).comp (by fun_prop : Measurable fun q : Sb S E n × (Fin n → E) => ((q.1.2.1 j).1, √p * (q.1.2.1 j).2))
  have mf (j : Fin n) : Measurable fun q : Sb S E n × (Fin n → E) => unv (fun i => ks h h1 p (q.1.2.1 i).1 (√p * (q.1.2.1 i).2)) j :=
    (Finset.measurable_fun_sum _ fun i _ => (mk i).pow_const 2).sqrt.inv.mul (mk j)
  have m2 : Measurable fun q : Sb S E n × (Fin n → E) => ∑ j, unv (fun i => ks h h1 p (q.1.2.1 i).1 (√p * (q.1.2.1 i).2)) j • q.2 j :=
    Finset.measurable_fun_sum _ fun j _ => (mf j).smul (by fun_prop)
  have m3 : Measurable fun q : Sb S E n × (Fin n → E) => gv (dr q.1.1) (unv fun i => ks h h1 p (q.1.2.1 i).1 (√p * (q.1.2.1 i).2)) q.2 := m2.sub ((m2.inner mu).smul mu)
  have mw : Measurable fun q : Sb S E n × (Fin n → E) => q.2 i := by fun_prop
  have mz : Measurable fun q : Sb S E n × (Fin n → E) => (q.1.2.1 i).2 := by fun_prop
  have m4 : Measurable fun q : Sb S E n × (Fin n → E) => Th 0 (dr q.1.1) (unv fun i => ks h h1 p (q.1.2.1 i).1 (√p * (q.1.2.1 i).2)) q.2 i := mw.sub (((mf i).const_mul _).smul m3)
  exact (mz.smul mu).add (m4.sub ((m4.inner mu).smul mu))

theorem Smo.Nr_meas [MeasurableEq S] (T : Smo h h1 h2 c C Λ) (hp : p < 1) (ε : ℝ) {f : Dt S E n → E} (mf : Measurable f) :
    MeasurableSet {q : Dt S E n × (Sb S E n × (Fin n → E)) | Nr h h1 p ε q.1 (f q.1) q.2} := by
  have m1 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => ∑ i, ‖(q.1.1 i).2 - Xr h h1 p q.2 i‖ ^ 2 := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have a1 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => Xr h h1 p q.2 i := (T.Xr_meas hp i).comp measurable_snd
    have a2 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => (q.1.1 i).2 := by fun_prop
    exact (a2.sub a1).norm.pow_const 2
  have m2 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => ‖f q.1 - dr q.2.1.1‖ ^ 2 := by
    have a1 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => f q.1 := mf.comp measurable_fst
    have a2 : Measurable fun q : Dt S E n × (Sb S E n × (Fin n → E)) => dr q.2.1.1 := dr_meas.comp (by fun_prop)
    exact (a1.sub a2).norm.pow_const 2
  have m3 : MeasurableSet {q : Dt S E n × (Sb S E n × (Fin n → E)) | ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.1.1 i).1 = (q.2.1.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n} := by
    have e : {q : Dt S E n × (Sb S E n × (Fin n → E)) | ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.1.1 i).1 = (q.2.1.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n} =
        ⋃ N : Finset (Fin n), (⋂ i, {q | i ∉ N → (q.1.1 i).1 = (q.2.1.2.1 i).1}) ∩ {_q | (N.card : ℝ) ≤ ε * n} := by
      ext q; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.iUnion fun N => (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.const _)
    by_cases hi : i ∈ N
    · simp only [hi, not_true_eq_false, false_imp_iff, ofPred_true, MeasurableSet.univ]
    · simp only [hi, not_false_eq_true, true_imp_iff]
      exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have e : {q : Dt S E n × (Sb S E n × (Fin n → E)) | Nr h h1 p ε q.1 (f q.1) q.2} = ({q | ∑ i, ‖(q.1.1 i).2 - Xr h h1 p q.2 i‖ ^ 2 ≤ ε * n} ∩ {q | ‖f q.1 - dr q.2.1.1‖ ^ 2 ≤ ε}) ∩
      {q | ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.1.1 i).1 = (q.2.1.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n} := by
    ext q; exact ⟨fun H => ⟨⟨H.rows, H.axis⟩, H.marks⟩, fun H => ⟨H.1.1, H.1.2, H.2⟩⟩
  rw [e]
  exact ((measurableSet_le m1 measurable_const).inter (measurableSet_le m2 measurable_const)).inter m3

theorem Tb_fst (a σ : ℝ) (q : Sb S E n × (Fin n → E)) : (Sp (Tb h h1 p a σ q)).2 = q.1.1 := rfl
theorem Tb_mark (a σ : ℝ) (q : Sb S E n × (Fin n → E)) (i : Fin n) : ((Sp (Tb h h1 p a σ q)).1.1 i).1 = (q.1.2.1 i).1 := rfl

theorem Tb_ks (hn : 0 < n) (a σ : ℝ) (q : Sb S E n × (Fin n → E)) : ∑ i, kvb h h1 p q.1 i ^ 2 = n * av (fun m w => ks h h1 p m w ^ 2) (Sp (Tb h h1 p a σ q)).1 (Sp (Tb h h1 p a σ q)).2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [av, mul_div_cancel₀ _ n0.ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  have := mar_inner q.1 (Tb h h1 p a σ q).2 i
  have e : (Sp (Tb h h1 p a σ q)) = Sp (q.1, (Tb h h1 p a σ q).2) := rfl
  rw [e]
  have e2 : (Sp (q.1, (Tb h h1 p a σ q).2)).2 = q.1.1 := rfl
  rw [e2, this]; rfl

theorem Tb_tsq (hn : 0 < n) (a σ s T : ℝ) (q : Sb S E n × (Fin n → E)) (hx : q.1.1 ≠ 0) :
    ∑ i, tsq T (s * (q.1.2.1 i).2) = n * av (fun _ : S => tsq T) (Sp (Tb h h1 p a σ q)).1 (s • dr (Sp (Tb h h1 p a σ q)).2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [av, mul_div_cancel₀ _ n0.ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ⟪((Sp (Tb h h1 p a σ q)).1.1 i).2, dr q.1.1⟫ = (q.1.2.1 i).2 := rwz_inner (dr_norm hx) _ _
  rw [Tb_fst, real_inner_smul_right, this]
end

/-- Constants for the good event. -/
theorem tau_ex {Q : ℝ} (hp : 0 < p) (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) (hQ : 0 ≤ Q) : ∃ τ > 0, τ ≤ p / 2 ∧ τ < l / 4 ∧ Q * τ ≤ ε / 2 ∧ 16 * τ / p + 32 * τ / l ≤ ε ∧ τ ≤ ε := by
  set M := 2 / p + 8 / l + 2 * Q / ε + (16 / p + 32 / l) / ε + 1 / ε with hM
  have M0 : 0 < M := by positivity
  refine ⟨M⁻¹, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inv_le_comm₀ M0 (by positivity), inv_div, hM]
    have : 0 ≤ 8 / l + 2 * Q / ε + (16 / p + 32 / l) / ε + 1 / ε := by positivity
    linarith
  · rw [inv_lt_comm₀ M0 (by positivity), inv_div, hM]
    have h1 : 4 / l < 8 / l := by gcongr; norm_num
    have : 0 ≤ 2 / p + 2 * Q / ε + (16 / p + 32 / l) / ε + 1 / ε := by positivity
    linarith
  · rw [mul_inv_le_iff₀ M0, hM]
    have e : ε / 2 * (2 / p + 8 / l + 2 * Q / ε + (16 / p + 32 / l) / ε + 1 / ε) = Q + ε / 2 * (2 / p + 8 / l + (16 / p + 32 / l) / ε + 1 / ε) := by field_simp; ring
    rw [e]
    have : 0 ≤ ε / 2 * (2 / p + 8 / l + (16 / p + 32 / l) / ε + 1 / ε) := by positivity
    linarith
  · have e0 : 16 * M⁻¹ / p + 32 * M⁻¹ / l = (16 / p + 32 / l) * M⁻¹ := by ring
    rw [e0, mul_inv_le_iff₀ M0, hM]
    have e : ε * (2 / p + 8 / l + 2 * Q / ε + (16 / p + 32 / l) / ε + 1 / ε) = (16 / p + 32 / l) + ε * (2 / p + 8 / l + 2 * Q / ε + 1 / ε) := by field_simp; ring
    rw [e]
    have : 0 ≤ ε * (2 / p + 8 / l + 2 * Q / ε + 1 / ε) := by positivity
    linarith
  · rw [inv_le_comm₀ M0 hε, hM, ← one_div]
    have : 0 ≤ 2 / p + 8 / l + 2 * Q / ε + (16 / p + 32 / l) / ε := by positivity
    linarith

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 < p)
include T hp h0

include ch in
/-- Truncation level. -/
theorem tr_ex {δ : ℝ} (hδ : 0 < δ) : ∃ R > 0, Mb (nu π h h1 h2 p) (fun q => tsq R (√p * q.2)) δ ∧ (lm π h p fun m u => tsq R (rg h h1 p m u)) ≤ δ := by
  have := ch.prob
  obtain ⟨A, A0, hA⟩ := T.rg_four hp h0
  have hC : 0 ≤ C := (T.bl (mark_nonempty π).some).nn
  have n4 := m4_nn
  set M := C * A * (1 + m4) with hM
  have M0 : 0 ≤ M := by positivity
  refine ⟨√((M + 1) / δ), Real.sqrt_pos.mpr (by positivity), ?_⟩
  set R := √((M + 1) / δ) with hR
  have R0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have R2 : R ^ 2 = (M + 1) / δ := Real.sq_sqrt (by positivity)
  have b1 (m : S) (u : ℝ) : tsq R (rg h h1 p m u) ≤ A / R ^ 2 * (1 + u ^ 4) := by
    refine (tsq_four R0 _).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hA m u) (sq_nonneg _)
  have mt : Measurable (Function.uncurry fun _ : S => tsq R) := (tsq_qd R0.le).meas
  have m1 : Measurable (Function.uncurry fun m u => tsq R (rg h h1 p m u)) := mt.comp (measurable_fst.prodMk (T.rg_meas p))
  have i1 := (lm_int (π := π) T.toTam ch.meas (B := A / R ^ 2) m1 (fun m u => by rw [abs_of_nonneg (tsq_nn _ _)]; exact b1 m u) hp.le).2
  have i2 : (lm π h p fun m u => tsq R (rg h h1 p m u)) ≤ δ := by
    refine (le_abs_self _).trans (i1.trans ?_)
    rw [abs_of_nonneg (by positivity), R2]
    have e : C * (A / ((M + 1) / δ)) * (1 + m4) = M / (M + 1) * δ := by rw [hM]; field_simp
    rw [e]
    exact mul_le_of_le_one_left hδ.le ((div_le_one (by positivity)).mpr (by linarith))
  exact ⟨(T.nu_mb ch hp h0 (ψ := fun _ => tsq R) mt (fun _ _ => tsq_nn _ _) b1).le i2, i2⟩

include ch in
/-- Second moment of the margins of the reference law. -/
theorem sq_ex : ∃ B : ℝ, 0 ≤ B ∧ Mb (nu π h h1 h2 p) (fun q => q.2 ^ 2) B := by
  obtain ⟨A, A0, hA⟩ := T.rg_four hp h0
  have m1 : Measurable (Function.uncurry fun (_ : S) (w : ℝ) => w ^ 2) := by unfold Function.uncurry; fun_prop
  have h1 := T.nu_mb ch hp h0 (ψ := fun _ w => w ^ 2) m1 (fun _ _ => sq_nonneg _) (A := A + 1) fun m u => by
    have h2 := hA m u
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith [sq_nonneg (rg h h1 p m u ^ 2 - 1)]
  have h2 := h1.cmul (a := p⁻¹) (by positivity)
  have e : (fun q : S × ℝ => p⁻¹ * (√p * q.2) ^ 2) = fun q => q.2 ^ 2 := by
    funext q; rw [mul_pow, Real.sq_sqrt h0.le]; field_simp
  rw [e] at h2
  exact ⟨max 0 _, le_max_left _ _, h2.le (le_max_right _ _)⟩
end Smo
end Full
