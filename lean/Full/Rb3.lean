import Full.Rb2
/-! **Slack of the reference matrix.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ t r η : ℝ} {d n : ℕ}

/-- Projection off `e`. -/
def pef (e a : Ed d) : Ed d := a - ⟪a, e⟫ • e

theorem pef_ip {e x : Ed d} (hx : ⟪x, e⟫ = 0) (a : Ed d) : ⟪pef e a, x⟫ = ⟪a, x⟫ := by
  rw [pef, inner_sub_left, real_inner_smul_left, real_inner_comm x e, hx, mul_zero, sub_zero]
theorem pef_e {e : Ed d} (he : ‖e‖ = 1) (a : Ed d) : ⟪pef e a, e⟫ = 0 := by
  rw [pef, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
theorem pef_le {e : Ed d} (he : ‖e‖ = 1) (a : Ed d) : ‖pef e a‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [pef, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪a, e⟫]
theorem pef_ge {e : Ed d} (he : ‖e‖ = 1) (a : Ed d) : ‖a‖ - |⟪a, e⟫| ≤ ‖pef e a‖ := by
  have := norm_sub_norm_le a (⟪a, e⟫ • e)
  rwa [norm_smul, he, mul_one, Real.norm_eq_abs] at this

/-- Slack of the rows `X_i` with axis `e` at the nonnegative vector `y`: `‖P_e^⊥ X^⊤ y‖ - y^⊤ b` with `b = κ √(1+t²) 1 - t X e`. -/
def slk (X : Fin n → Ed d) (e : Ed d) (κ t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖pef e (∑ i, y i • X i)‖ - ∑ i, y i * (κ * √(1 + t ^ 2) - t * ⟪X i, e⟫)

theorem slk_cont (X : Fin n → Ed d) (e : Ed d) (κ t : ℝ) : Continuous (slk X e κ t) := by unfold slk pef; fun_prop

theorem sv_cpt (n : ℕ) : IsCompact (Sv n) := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset (IsClosed.inter ?_ (isClosed_eq continuous_norm continuous_const)) fun y hy => by simpa using hy.2
  have : {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by ext; simp
  change IsClosed {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ y i}
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

theorem ref_e {e : Ed d} (he : ‖e‖ = 1) (z f : Fin n → ℝ) (W : Fin n → Ed d) (i : Fin n) : ⟪refRow e z f W i, e⟫ = z i := by
  rw [ref_ip, real_inner_self_eq_norm_sq, he]; simp

/-- **Gordon's inequality for the slack of the reference matrix.** -/
theorem gord2 (hd : 2 ≤ d) {e : Ed d} (he : ‖e‖ = 1) (z f : Fin n → ℝ) (hη : 0 < η) :
    (be (Ed d) n) {W | ∃ y ∈ Sv n, slk (refRow e z f W) e κ t y ≤ η} ≤
      2 * ((Gor.G (Fin n)).prod (stdGaussian (Ed d))) {q | ∃ y ∈ Sv n, gvl f q.1 (fun i => κ * √(1 + t ^ 2) - t * z i) ‖pef e q.2‖ y ≤ 2 * η} := by
  let Jx : Set (Ed d) := {x | ‖x‖ = 1 ∧ ⟪x, e⟫ = 0}
  have cJ : IsCompact Jx := by
    refine (isCompact_sphere (0 : Ed d) 1).of_isClosed_subset (IsClosed.inter (isClosed_eq continuous_norm continuous_const) (isClosed_eq (by fun_prop) continuous_const)) fun x hx => ?_
    simpa using hx.1
  have := isCompact_iff_compactSpace.mp cJ
  have := isCompact_iff_compactSpace.mp (sv_cpt n)
  have key := Gor.gordon_cpt (n := n) (I := Sv n) (J := Jx) (x := fun p => p.2.1) (y := fun p => pf f p.1.1)
    (c := fun p => -(∑ i, p.1.1 i * (κ * √(1 + t ^ 2) - t * z i)) - η) (by fun_prop) (by unfold pf; fun_prop) (by fun_prop) (fun p => p.2.2.1) (fun i j j' => Or.inr rfl) hη
  refine (measure_mono ?_).trans (key.trans (mul_le_mul_right (measure_mono ?_) 2))
  · rintro W ⟨y, hy, hs⟩
    refine ⟨⟨y, hy⟩, fun x => ?_⟩
    have a := ref_y (κ := 0) e z f W x.1 y
    rw [x.2.2, zero_smul, sub_zero] at a
    simp only [zero_mul, sub_zero, mul_zero, Finset.sum_const_zero, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_inj] at a
    have b : ∑ i, y i * ⟪refRow e z f W i, x.1⟫ ≤ ‖pef e (∑ i, y i • refRow e z f W i)‖ := by
      have := (le_abs_self _).trans (abs_real_inner_le_norm (pef e (∑ i, y i • refRow e z f W i)) x.1)
      rw [x.2.1, mul_one, pef_ip x.2.2, sum_inner] at this
      simpa only [real_inner_smul_left] using this
    unfold slk at hs
    simp only [ref_e he] at hs
    have c : Gor.bil W x.1 (pf f y) = ∑ i, pf f y i * ⟪W i, x.1⟫ := rfl
    simp only
    rw [c]; linarith
  · rintro q ⟨y, hy⟩
    refine ⟨y.1, y.2, ?_⟩
    obtain ⟨x, hx, hxe, hx2⟩ : ∃ x : Ed d, ‖x‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ ⟪q.2, x⟫ = ‖pef e q.2‖ := by
      by_cases h0 : ‖pef e q.2‖ = 0
      · obtain ⟨x, hx, hxe⟩ := perp_ex hd e
        exact ⟨x, hx, hxe, by rw [← pef_ip hxe, norm_eq_zero.mp h0]; simp⟩
      · have o : ⟪‖pef e q.2‖⁻¹ • pef e q.2, e⟫ = 0 := by rw [real_inner_smul_left, pef_e he, mul_zero]
        refine ⟨‖pef e q.2‖⁻¹ • pef e q.2, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0], o, ?_⟩
        rw [← pef_ip o, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ h0]
    have a := hy ⟨x, hx, hxe⟩
    unfold Gor.vec at a
    simp only [hx2] at a
    unfold gvl; linarith

theorem tail_e {e : Ed d} (he : ‖e‖ = 1) {M : ℝ} (hM : 0 < M) : (stdGaussian (Ed d)) {x | M < |⟪x, e⟫|} ≤ ENNReal.ofReal (1 / M ^ 2) := by
  have i1 : ∫ x : Ed d, ⟪x, e⟫ ^ 2 ∂(stdGaussian (Ed d)) = 1 := by
    rw [inner_any e (F := fun x => x ^ 2) (by fun_prop), he]; simp only [one_mul]; exact g1_sq
  have i2 : Integrable (fun x : Ed d => ⟪x, e⟫ ^ 2) (stdGaussian (Ed d)) := by
    by_contra hc
    rw [integral_undef hc] at i1; exact zero_ne_one i1
  have := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => sq_nonneg ⟪x, e⟫) i2 (M ^ 2)
  rw [i1] at this
  refine (measure_mono fun x (hx : M < |⟪x, e⟫|) => ?_).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ {x | M ^ 2 ≤ ⟪x, e⟫ ^ 2}) (by positivity)).mpr ?_)
  · change M ^ 2 ≤ ⟪x, e⟫ ^ 2
    rw [← sq_abs ⟪x, e⟫]; exact pow_le_pow_left₀ hM.le hx.le 2
  · rw [le_div_iff₀ (by positivity), mul_comm]; exact this

namespace Sc
variable (h : Sc ν)
include h

/-- **Slack of the reference matrix.** -/
theorem slack (hr : 0 < r) (hD : Dk ν κ t < ENNReal.ofReal r) (hb : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) :
    ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => rvl ν k.1 k.2) fun k => {q | ∃ y ∈ Sv k.2, slk (rfm q) q.1 κ t y ≤ η * √(k.2:ℝ)} := by
  have := h.prob
  obtain ⟨η, η0, ε, ε0, H⟩ := h.slackG hr hD hb
  refine ⟨η / 6, by positivity, ?_⟩
  set V : ∀ k : ℕ × ℕ, Set ((Fin k.2 → (ℝ × ℝ) × ℝ) × Ed k.1) := fun k => {q | ∃ ρ, ‖q.2‖ - ε * √(k.2:ℝ) ≤ ρ ∧ ρ ≤ ‖q.2‖ ∧ 0 ≤ ρ ∧ ∃ y ∈ Sv k.2, gvl (fun i => (q.1 i).1.2) (fun i => (q.1 i).2) (fun i => κ * √(1 + t ^ 2) - t * (q.1 i).1.1) ρ y < η * √(k.2:ℝ)} with hV
  have H2 := H.map (ν := fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν).prod ((Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1)))) (f := fun k q => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) (fun k => by fun_prop) (fun k => zip_mp k.1 k.2)
  have T : Tendsto (fun k : ℕ × ℕ => ENNReal.ofReal (1 / (ε * √(k.2:ℝ)) ^ 2)) (Rg r) (𝓝 0) := by
    have a : Tendsto (fun k : ℕ × ℕ => 1 / (ε * √(k.2:ℝ)) ^ 2) (Rg r) (𝓝 0) := by
      have b : Tendsto (fun x : ℝ => 1 / (ε * √x) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_sqrt_atTop.const_mul_atTop ε0))
      exact b.comp Rg.rows
    simpa using ENNReal.tendsto_ofReal a
  have B := ENNReal.Tendsto.const_mul (a := 2) (Tendsto.add H2 T) (Or.inr (by norm_num))
  rw [add_zero, mul_zero] at B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Rg.pos (l := r), (Rg.dim hr).eventually_ge_atTop 2] with k k0 k2
  have hd : 2 ≤ k.1 := by exact_mod_cast k2
  have sn := Real.sqrt_pos.mpr k0
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense (Sv k.2)
  let A : Set (Rv k.1 k.2) := ⋃ y ∈ D, {q | slk (rfm q) q.1 κ t y.1 < η / 3 * √(k.2:ℝ)}
  have mA : MeasurableSet A := MeasurableSet.biUnion cD fun y _ => by
    refine measurableSet_lt ?_ measurable_const
    have := rfm_meas k.1 k.2
    have m (i : Fin k.2) : Measurable fun q : Rv k.1 k.2 => rfm q i := (measurable_pi_apply i).comp this
    unfold slk pef; fun_prop
  have sA : {q : Rv k.1 k.2 | ∃ y ∈ Sv k.2, slk (rfm q) q.1 κ t y ≤ η / 6 * √(k.2:ℝ)} ⊆ A := by
    rintro q ⟨y, hy, hs⟩
    have oU : IsOpen {y : Sv k.2 | slk (rfm q) q.1 κ t y.1 < η / 3 * √(k.2:ℝ)} := isOpen_lt ((slk_cont _ _ _ _).comp continuous_subtype_val) continuous_const
    obtain ⟨y', hy', hD'⟩ := dD.exists_mem_open oU ⟨⟨y, hy⟩, lt_of_le_of_lt hs (by nlinarith)⟩
    exact mem_biUnion hy' hD'
  refine (measure_mono sA).trans ?_
  have : Nontrivial (Ed k.1) := by
    have : Nontrivial (Fin k.1) := Fin.nontrivial_iff_two_le.mpr hd
    infer_instance
  have sp := sphU_sph (E := Ed k.1)
  have := sp.prob
  refine sec_le mA ?_
  filter_upwards [sp.nm] with e he
  let Be : Set ((Fin k.2 → ℝ × ℝ) × ((Fin k.2 → ℝ) × Ed k.1)) := {q | ∃ y ∈ Sv k.2, gvl (fun i => (q.1 i).2) q.2.1 (fun i => κ * √(1 + t ^ 2) - t * (q.1 i).1) ‖pef e q.2.2‖ y ≤ 2 * (η / 3 * √(k.2:ℝ))}
  refine (fub_two (ρ := (Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1))) (B := Be) (measurable_prodMk_left mA) fun x => ?_).trans (mul_le_mul_right ?_ 2)
  · have g := gord2 (κ := κ) (t := t) hd he (fun i => (x i).1) (fun i => (x i).2) (show 0 < η / 3 * √(k.2:ℝ) by positivity)
    refine le_trans (measure_mono ?_) g
    intro W hW
    obtain ⟨y, -, a⟩ := mem_iUnion₂.mp hW
    exact ⟨y.1, y.2, le_of_lt a⟩
  · have sub : Be ⊆ ((fun q : (Fin k.2 → ℝ × ℝ) × ((Fin k.2 → ℝ) × Ed k.1) => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) ⁻¹' V k) ∪ (univ ×ˢ (univ ×ˢ {x | ε * √(k.2:ℝ) < |⟪x, e⟫|})) := by
      rintro q ⟨y, hy, a⟩
      by_cases hq : ε * √(k.2:ℝ) < |⟪q.2.2, e⟫|
      · exact Or.inr ⟨mem_univ _, mem_univ _, hq⟩
      · refine Or.inl ⟨‖pef e q.2.2‖, by linarith [pef_ge he q.2.2, not_lt.mp hq], pef_le he _, norm_nonneg _, y, hy, lt_of_le_of_lt a (by nlinarith)⟩
    refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    exact tail_e he (by positivity)
end Sc
end Full
