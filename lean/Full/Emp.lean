import Full.Array
/-! Averages over all rows of functions of the mark and the fitted value. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ} {ψ : S → ℝ → ℝ} {K L : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- Mean spread of the overlap of two posterior draws. -/
def ov (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (p : ℝ) : ℝ := ∫ ω, dv (dp ch ρ n t ω) p ∂(dl ch ρ n t)

variable (ch : Chan π h) (n : ℕ) (t : ℝ≥0)

theorem ov_eq (hρ : Sph ρ) : ov ch ρ n t p = (dat ch E n t).av (fun σ => dv σ p) ρ := (dat ch E n t).law_int hρ _

theorem ov_int (hρ : Sph ρ) : Integrable (fun ω => dv (dp ch ρ n t ω) p) (dl ch ρ n t) := by
  have := dl_prob ch n t hρ
  obtain ⟨B, hB⟩ := (obs_dv (E := E) p).bd
  exact Integrable.of_bound ((dat ch E n t).av_meas hρ (obs_dv p)).aestronglyMeasurable B (Eventually.of_forall fun ω => hB _ (dp_sph ch n t hρ ω))

theorem ov_nn : 0 ≤ ov ch ρ n t p := integral_nonneg fun _ => dv_nonneg _ _

/-- Integrals over the data as iterated integrals over the rest and one row. -/
theorem one_row (hρ : Sph ρ) (i : Fin (n + 1)) {G : Dt S E (n + 1) → ℝ} (iG : Integrable G (dl ch ρ (n + 1) t)) {G' : Dt S E n → S × E → ℝ}
    (hG : ∀ᵐ q ∂(dl ch ρ n t ⊗ₘ rk ch hρ n t), G (ins i q) = G' q.1 q.2) :
    Integrable (fun ω => ∫ y, G' ω y ∂(rk ch hρ n t ω)) (dl ch ρ n t) ∧ ∫ ω, G ω ∂(dl ch ρ (n + 1) t) = ∫ ω, ∫ y, G' ω y ∂(rk ch hρ n t ω) ∂(dl ch ρ n t) := by
  have := rk_prob ch n t hρ
  have := dl_prob ch n t hρ
  have mp := ins_law ch n t hρ i
  have i1 : Integrable (fun q => G (ins i q)) (dl ch ρ n t ⊗ₘ rk ch hρ n t) := mp.integrable_comp_of_integrable iG
  have e1 : ∀ᵐ ω ∂(dl ch ρ n t), ∫ y, G (ins i (ω, y)) ∂(rk ch hρ n t ω) = ∫ y, G' ω y ∂(rk ch hρ n t ω) :=
    (Measure.ae_ae_of_ae_compProd hG).mono fun ω hω => integral_congr_ae hω
  have i2 : Integrable (fun ω => ∫ y, G (ins i (ω, y)) ∂(rk ch hρ n t ω)) (dl ch ρ n t) := by
    have i3 := i1
    rw [Measure.compProd] at i3
    exact i3.integral_compProd
  refine ⟨i2.congr e1, ?_⟩
  rw [← integral_congr_ae e1, ← Measure.integral_compProd i1]
  have iG' := iG
  rw [← mp.map_eq] at iG'
  conv_lhs => rw [← mp.map_eq]
  exact integral_map mp.measurable.aemeasurable iG'.aestronglyMeasurable

theorem rk_int (hρ : Sph ρ) (ω : Dt S E n) (F : S × E → ℝ) :
    ∫ y, F y ∂(rk ch hρ n t ω) = ∫ y : S × E, (rw1 E ch).ev (dp ch ρ n t ω) y * F y ∂(rw1 E ch).P := (rw1 E ch).law_int (dp_sph ch n t hρ ω) F

/-- Mark of a row and its fitted value. -/
def mw (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ψ : S → ℝ → ℝ) (i : Fin n) (ω : Dt S E n) : ℝ := ψ (ω.1 i).1 (fw ch ρ n t i ω)

theorem mw_ins (hρ : Sph ρ) (i : Fin (n + 1)) (ψ : S → ℝ → ℝ) : ∀ᵐ q ∂(dl ch ρ n t ⊗ₘ rk ch hρ n t),
    mw ch ρ (n + 1) t ψ i (ins i q) = ψ q.2.1 ⟪q.2.2, mn ((rw1 E ch).po (dp ch ρ n t q.1) q.2)⟫ :=
  (ins_po ch n t hρ i).mono fun q hq => by rw [mw, fw, ins_same, dm, hq]

theorem mw_meas (hρ : Sph ρ) (mψ : Measurable (Function.uncurry ψ)) (i : Fin n) : Measurable (mw ch ρ n t ψ i) := by
  have : Measurable fun ω : Dt S E n => ((ω.1 i).1, fw ch ρ n t i ω) := Measurable.prodMk (by fun_prop) (fw_meas ch n t hρ i)
  exact mψ.comp this

theorem mw_int (T : Tam h c C Λ) (hρ : Sph ρ) (q : Qd ψ K L) (i : Fin (n + 1)) : Integrable (mw ch ρ (n + 1) t ψ i) (dl ch ρ (n + 1) t) := by
  have := dl_prob ch (n + 1) t hρ
  have hC (m : S) (x : ℝ) : h m x ≤ C := (le_abs_self _).trans ((T.bl m).bd x)
  refine ((integrable_const K).fun_add (((integrable_const 1).fun_add (row_norm_int ch n t hρ hC i 2)).const_mul (2 * L))).mono'
    (mw_meas ch _ t hρ q.meas i).aestronglyMeasurable (Eventually.of_forall fun ω => (q.bd _ _).trans ?_)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (fw_abs ch _ t hρ i ω) 2
  rw [sq_abs] at h1
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le q.L0)
  linarith

theorem fw_four (T : Tam h c C Λ) (hρ : Sph ρ) (i : Fin (n + 1)) :
    Integrable (fun ω => fw ch ρ (n + 1) t i ω ^ 4) (dl ch ρ (n + 1) t) ∧ ∫ ω, fw ch ρ (n + 1) t i ω ^ 4 ∂(dl ch ρ (n + 1) t) ≤ C * m4 := by
  have := dl_prob ch n t hρ
  have hC (m : S) (x : ℝ) : h m x ≤ C := (le_abs_self _).trans ((T.bl m).bd x)
  have i4 : Integrable (fun ω => fw ch ρ (n + 1) t i ω ^ 4) (dl ch ρ (n + 1) t) :=
    (row_norm_int ch n t hρ hC i 4).mono' ((fw_meas ch _ t hρ i).pow_const 4).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (fw_abs ch _ t hρ i ω) 4)
  refine ⟨i4, ?_⟩
  obtain ⟨i5, e⟩ := one_row ch n t hρ i i4 (G' := fun ω y => ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫ ^ 4)
    ((mw_ins ch n t hρ i fun _ u => u ^ 4).mono fun q hq => hq)
  rw [e]
  refine (integral_mono i5 (integrable_const (C * m4)) fun ω => ?_).trans (by simp)
  simp only
  rw [rk_int]
  exact (T.row_four ch (dp_sph ch n t hρ ω)).2

end

/-- **One row in the array**, tested with functions of quadratic growth. -/
theorem Smo.emp_one (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) (q : Qd ψ K L) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (i : Fin (n + 1)),
      (∀ ω : Dt S E n, |∫ y : S × E, ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫ ∂(rk ch hρ n t ω) - lm π h p fun m u => ψ m (rg h h1 p m u)| ≤
        ε + A * dv (dp ch ρ n t ω) p) ∧
      |∫ ω, mw ch ρ (n + 1) t ψ i ω ∂(dl ch ρ (n + 1) t) - lm π h p fun m u => ψ m (rg h h1 p m u)| ≤ ε + A * ov ch ρ n t p := by
  obtain ⟨A, hA, H⟩ := T.row_quad ch h0 hp q hε
  refine ⟨A, hA, fun E _ _ _ _ _ ρ hρ n t i => ?_⟩
  have := dl_prob ch n t hρ
  set l := lm π h p fun m u => ψ m (rg h h1 p m u) with hl
  have H1 (ω : Dt S E n) : |∫ y : S × E, ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫ ∂(rk ch hρ n t ω) - l| ≤ ε + A * dv (dp ch ρ n t ω) p := by
    rw [rk_int]; exact H E _ (dp_sph ch n t hρ ω)
  refine ⟨H1, ?_⟩
  obtain ⟨i5, e⟩ := one_row ch n t hρ i (mw_int ch n t T.toTam hρ q i) (G' := fun ω y => ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫)
    (mw_ins ch n t hρ i ψ)
  rw [e]
  have e2 : ∫ ω, ∫ y : S × E, ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫ ∂(rk ch hρ n t ω) ∂(dl ch ρ n t) - l =
      ∫ ω, (∫ y : S × E, ψ y.1 ⟪y.2, mn ((rw1 E ch).po (dp ch ρ n t ω) y)⟫ ∂(rk ch hρ n t ω) - l) ∂(dl ch ρ n t) := by
    rw [integral_sub i5 (integrable_const l)]; simp
  rw [e2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const ε).fun_add ((ov_int ch n t hρ (p := p)).const_mul A)) (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (H1 ω))).trans (le_of_eq ?_)
  rw [integral_add (integrable_const ε) ((ov_int ch n t hρ (p := p)).const_mul A), integral_const_mul, ov]
  simp

theorem sq_qd : Qd (fun (_ : S) (u : ℝ) => u ^ 2) 0 1 := ⟨le_rfl, zero_le_one, fun _ => by simp, fun _ u w => by
  have e : u ^ 2 - w ^ 2 = (u + w) * (u - w) := by ring
  rw [e, abs_mul, one_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  linarith, by fun_prop⟩

/-- **The fitted value of a row hardly moves** when another row is added. -/
theorem Smo.emp_inc (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (h0 : 0 ≤ p) (hp : p ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (j : Fin (n + 2)) (i : Fin (n + 1)),
      Integrable (fun q => (fw ch ρ (n + 2) t (j.succAbove i) (ins j q) - fw ch ρ (n + 1) t i q.1) ^ 2) (dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t) ∧
      ∫ q, (fw ch ρ (n + 2) t (j.succAbove i) (ins j q) - fw ch ρ (n + 1) t i q.1) ^ 2 ∂(dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t) ≤
        ε + A * (ov ch ρ n t p + ov ch ρ (n + 1) t p) := by
  obtain ⟨A, hA, H⟩ := T.emp_one ch h0 hp (sq_qd (S := S)) (half_pos hε)
  refine ⟨A, hA, fun E _ _ _ _ _ ρ hρ n t j i => ?_⟩
  have := dl_prob ch (n + 1) t hρ
  have := rk_prob ch (n + 1) t hρ
  have hC (m : S) (x : ℝ) : h m x ≤ C := (le_abs_self _).trans ((T.bl m).bd x)
  set l := lm π h p fun m u => rg h h1 p m u ^ 2 with hl
  have a1 := (H E ρ hρ n t i).2
  have a2 := (H E ρ hρ (n + 1) t (j.succAbove i)).2
  have mX : Measurable fun ω : Dt S E (n + 1) => (ω.1 i).2 := by fun_prop
  have epo (q : Dt S E (n + 1) × (S × E)) : dp ch ρ (n + 2) t (ins j q) = ((dat ch E (n + 1) t).mul (rw1 E ch)).po ρ q :=
    Ex.po_of (e := (dat ch E (n + 1) t).mul (rw1 E ch)) (e' := dat ch E (n + 2) t) (T := ins j) (ins_L ch (n + 1) t j) ρ q
  have efw (q : Dt S E (n + 1) × (S × E)) : fw ch ρ (n + 2) t (j.succAbove i) (ins j q) = ⟪(q.1.1 i).2, mn (((dat ch E (n + 1) t).mul (rw1 E ch)).po ρ q)⟫ := by
    rw [fw, ins_other, dm, epo]
  obtain ⟨b1, b2⟩ := (dat ch E (n + 1) t).mart (rw1 E ch) hρ mX (row_norm_int ch n t hρ hC i 2)
  rw [Ex.law_comp _ _ hρ] at b1 b2
  have mp := ins_law ch (n + 1) t hρ j
  have m2 : Measurable fun ω => fw ch ρ (n + 2) t (j.succAbove i) ω ^ 2 := (fw_meas ch _ t hρ _).pow_const 2
  have e3 : ∫ q, ⟪(q.1.1 i).2, mn (((dat ch E (n + 1) t).mul (rw1 E ch)).po ρ q)⟫ ^ 2 ∂(dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t) =
      ∫ ω, fw ch ρ (n + 2) t (j.succAbove i) ω ^ 2 ∂(dl ch ρ (n + 2) t) := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m2.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only [efw])
  have e4 : ∫ q, (fw ch ρ (n + 2) t (j.succAbove i) (ins j q) - fw ch ρ (n + 1) t i q.1) ^ 2 ∂(dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t) =
      ∫ ω, fw ch ρ (n + 2) t (j.succAbove i) ω ^ 2 ∂(dl ch ρ (n + 2) t) - ∫ ω, fw ch ρ (n + 1) t i ω ^ 2 ∂(dl ch ρ (n + 1) t) := by
    rw [← e3]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)) b2
    simp only [efw]; rfl
  have m3 : Measurable fun q : Dt S E (n + 1) × (S × E) => fw ch ρ (n + 2) t (j.succAbove i) (ins j q) - fw ch ρ (n + 1) t i q.1 :=
    ((fw_meas ch _ t hρ _).comp mp.measurable).sub ((fw_meas ch _ t hρ _).comp measurable_fst)
  have fst_mp : MeasurePreserving (fun q : Dt S E (n + 1) × (S × E) => q.1) (dl ch ρ (n + 1) t ⊗ₘ rk ch hρ (n + 1) t) (dl ch ρ (n + 1) t) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  constructor
  · refine ((fst_mp.integrable_comp_of_integrable (row_norm_int ch n t hρ hC i 2)).const_mul 4).mono' (m3.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    have c1 := fw_abs ch _ t hρ (j.succAbove i) (ins j q)
    have c2 := fw_abs ch _ t hρ i q.1
    rw [ins_other] at c1
    rw [norm_pow]
    have := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add c1 c2)) 2
    refine this.trans (le_of_eq ?_)
    simp only [Function.comp]; ring
  · rw [e4]
    have a1' : |∫ ω, fw ch ρ (n + 1) t i ω ^ 2 ∂(dl ch ρ (n + 1) t) - l| ≤ ε / 2 + A * ov ch ρ n t p := a1
    have a2' : |∫ ω, fw ch ρ (n + 2) t (j.succAbove i) ω ^ 2 ∂(dl ch ρ (n + 2) t) - l| ≤ ε / 2 + A * ov ch ρ (n + 1) t p := a2
    have := abs_le.mp a1'; have := abs_le.mp a2'
    linarith

end Full
