import Full.Ra2
import Full.Thm1
/-! **Excluded inner products**, for the reference matrix with fixed axis and fixed scalars. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ c r η : ℝ} {d n : ℕ}

/-- Norm of the deficits `(κ - ⟪X_i, w⟫)₊`. -/
def dfn (κ : ℝ) (X : Fin n → Ed d) (w : Ed d) : ℝ := √(∑ i, max 0 (κ - ⟪X i, w⟫) ^ 2)

theorem dfn_cont (κ : ℝ) (X : Fin n → Ed d) : Continuous (dfn κ X) := by unfold dfn; fun_prop

theorem dfn_ge (κ : ℝ) (X : Fin n → Ed d) (w : Ed d) {y : Fin n → ℝ} (hy : y ∈ Tv n) : ∑ i, y i * (κ - ⟪X i, w⟫) ≤ dfn κ X w := by
  calc ∑ i, y i * (κ - ⟪X i, w⟫) ≤ ∑ i, y i * max 0 (κ - ⟪X i, w⟫) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hy.1 i)
    _ ≤ √(∑ i, y i ^ 2) * √(∑ i, max 0 (κ - ⟪X i, w⟫) ^ 2) := (le_abs_self _).trans (cs_sum _ _)
    _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hy.2)

theorem ref_ip (e : Ed d) (z f : Fin n → ℝ) (W : Fin n → Ed d) (w : Ed d) (i : Fin n) :
    ⟪refRow e z f W i, w⟫ = z i * ⟪w, e⟫ + (⟪W i, w - ⟪w, e⟫ • e⟫ - f i / (∑ j, f j ^ 2) * ∑ j, f j * ⟪W j, w - ⟪w, e⟫ • e⟫) := by
  have a (j : Fin n) : ⟪W j - ⟪W j, e⟫ • e, w⟫ = ⟪W j, w - ⟪w, e⟫ • e⟫ := by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm w e]; ring
  unfold refRow
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner, a, real_inner_comm w e]
  simp only [real_inner_smul_left, a]

/-- Test vectors and the reference matrix. -/
theorem ref_y (e : Ed d) (z f : Fin n → ℝ) (W : Fin n → Ed d) (w : Ed d) (y : Fin n → ℝ) :
    ∑ i, y i * (κ - ⟪refRow e z f W i, w⟫) = ∑ i, y i * (κ - ⟪w, e⟫ * z i) - ∑ i, pf f y i * ⟪W i, w - ⟪w, e⟫ • e⟫ := by
  rw [pf_ip, Finset.sum_mul_sum]
  simp only [ref_ip]
  have : (∑ i, f i * y i) * (∑ i, f i * ⟪W i, w - ⟪w, e⟫ • e⟫) / (∑ i, f i ^ 2) = ∑ i, y i * (f i / (∑ j, f j ^ 2) * ∑ j, f j * ⟪W j, w - ⟪w, e⟫ • e⟫) := by
    rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Finset.sum_mul_sum, this, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem tv_cpt (n : ℕ) : IsCompact (Tv n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter ?_ (isClosed_le (f := fun y : Fin n → ℝ => ∑ i, y i ^ 2) (g := fun _ => 1) (by fun_prop) continuous_const)
    have : {y : Fin n → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by ext; simp
    change IsClosed {y : Fin n → ℝ | ∀ i, 0 ≤ y i}
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hy.2

theorem sq_ax {e w : Ed d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) : ‖w - ⟪w, e⟫ • e‖ ^ 2 = 1 - ⟪w, e⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hw, he, mul_one, Real.norm_eq_abs, sq_abs]; ring

theorem ip_mem {e w : Ed d} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) : ⟪w, e⟫ ∈ Icc (-1:ℝ) 1 := by
  have := abs_real_inner_le_norm w e
  rw [he, hw, one_mul] at this; exact abs_le.mp this

/-- Unit vectors orthogonal to `e`. -/
theorem perp_ex (hd : 2 ≤ d) (e : Ed d) : ∃ x : Ed d, ‖x‖ = 1 ∧ ⟪x, e⟫ = 0 := by
  have h1 : Module.finrank ℝ (ℝ ∙ e) ≤ 1 := (finrank_span_le_card ({e} : Set (Ed d))).trans (by simp)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
  rw [finrank_euclideanSpace_fin] at h2
  have : Nontrivial (ℝ ∙ e)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := exists_norm_eq ((ℝ ∙ e)ᗮ) zero_le_one
  exact ⟨x, hx, (Submodule.mem_orthogonal_singleton_iff_inner_left).mp x.2⟩

/-- **Gordon's inequality for the deficits of the reference matrix.** -/
theorem gord1 (hd : 2 ≤ d) {e : Ed d} (he : ‖e‖ = 1) (z f : Fin n → ℝ) {K : Set ℝ} (hK : IsCompact K) (hη : 0 < η) :
    (be (Ed d) n) {W | ∃ w : Ed d, ‖w‖ = 1 ∧ ⟪w, e⟫ ∈ K ∧ dfn κ (refRow e z f W) w ≤ η} ≤
      2 * ((Gor.G (Fin n)).prod (stdGaussian (Ed d))) {q | ∃ c ∈ K, ∀ y ∈ Tv n, tval κ c ‖q.2‖ (fun i => ((z i, f i), q.1 i)) y ≤ 2 * η} := by
  let Ix : Set (ℝ × Ed d) := K ×ˢ {x | ‖x‖ = 1 ∧ ⟪x, e⟫ = 0}
  have cI : IsCompact Ix := by
    refine hK.prod ((isCompact_sphere (0 : Ed d) 1).of_isClosed_subset (IsClosed.inter (isClosed_eq continuous_norm continuous_const) (isClosed_eq (by fun_prop) continuous_const)) fun x hx => ?_)
    simpa using hx.1
  have := isCompact_iff_compactSpace.mp cI
  have := isCompact_iff_compactSpace.mp (tv_cpt n)
  have key := Gor.gordon_cpt (n := n) (I := Ix) (J := Tv n) (x := fun p => p.1.1.2) (y := fun p => (-√(1 - p.1.1.1 ^ 2)) • pf f p.2.1)
    (c := fun p => ∑ i, p.2.1 i * (κ - p.1.1.1 * z i) - η) (by fun_prop) ?_ ?_ (fun p => p.1.2.2.1) (fun i j j' => Or.inl rfl) hη
  · refine (measure_mono ?_).trans (key.trans (mul_le_mul_right (measure_mono ?_) 2))
    · rintro W ⟨w, hw, hwK, hdf⟩
      set c := ⟪w, e⟫ with hc
      have sc := sq_ax he hw
      have s1 : √(1 - c ^ 2) = ‖w - c • e‖ := by rw [← sc, Real.sqrt_sq (norm_nonneg _)]
      obtain ⟨x, hx, hxe, hx2⟩ : ∃ x : Ed d, ‖x‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ w - c • e = √(1 - c ^ 2) • x := by
        by_cases h0 : ‖w - c • e‖ = 0
        · obtain ⟨x, hx, hxe⟩ := perp_ex hd e
          exact ⟨x, hx, hxe, by rw [s1, h0, zero_smul]; exact norm_eq_zero.mp h0⟩
        · refine ⟨‖w - c • e‖⁻¹ • (w - c • e), ?_, ?_, ?_⟩
          · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
          · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, ← hc]; ring
          · rw [s1, smul_smul, mul_inv_cancel₀ h0, one_smul]
      refine ⟨⟨(c, x), hwK, hx, hxe⟩, fun y => ?_⟩
      have a := (dfn_ge κ (refRow e z f W) w y.2).trans hdf
      rw [ref_y, ← hc, hx2] at a
      have b : Gor.bil W x (-√(1 - c ^ 2) • pf f y.1) = -∑ i, pf f y.1 i * ⟪W i, √(1 - c ^ 2) • x⟫ := by
        unfold Gor.bil
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, PiLp.smul_apply, smul_eq_mul]; ring
      simp only
      rw [b]; linarith
    · rintro q ⟨i, hi⟩
      refine ⟨i.1.1, i.2.1, fun y hy => ?_⟩
      have a := hi ⟨y, hy⟩
      have s0 := Real.sqrt_nonneg (1 - i.1.1 ^ 2)
      have b : Gor.vec q i.1.2 (-√(1 - i.1.1 ^ 2) • pf f y) = -(√(1 - i.1.1 ^ 2) * ∑ j, pf f y j * q.1 j) + √(1 - i.1.1 ^ 2) * ‖pf f y‖ * ⟪q.2, i.1.2⟫ := by
        unfold Gor.vec
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg s0, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul]; ring
      simp only at a
      rw [b] at a
      have c0 : -‖q.2‖ ≤ ⟪q.2, i.1.2⟫ := by
        have := (abs_le.mp (abs_real_inner_le_norm q.2 i.1.2)).1
        rwa [i.2.2.1, mul_one] at this
      have := mul_le_mul_of_nonneg_left c0 (mul_nonneg s0 (norm_nonneg (pf f y)))
      unfold tval
      simp only
      linarith
  · have : Continuous fun y : Fin n → ℝ => pf f y := by unfold pf; fun_prop
    exact (by fun_prop : Continuous fun p : Ix × Tv n => -√(1 - p.1.1.1 ^ 2)).smul (this.comp (continuous_subtype_val.comp continuous_snd))
  · have c1 : Continuous fun q : (ℝ × Ed d) × (Fin n → ℝ) => ∑ i, q.2 i * (κ - q.1.1 * z i) - η := by fun_prop
    exact c1.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
end Full
