import Full.Tr1
import Full.Fin4
/-! **Excluded and attained alignments for the sample.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p r ε κ κ' c t : ℝ} {d n : ℕ}

/-- Rows of the sample. -/
def rws (x : Fin n → S × Ed d) (i : Fin n) : Ed d := (x i).2

theorem rws_meas : Measurable (rws : (Fin n → S × Ed d) → Fin n → Ed d) := by unfold rws; fun_prop

theorem rfm_op {e : Ed d} (he : ‖e‖ = 1) (z f : Fin n → ℝ) (W : Fin n → Ed d) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    ‖∑ i, y i • refRow e z f W i‖ ≤ √(∑ i, z i ^ 2) + ‖rm W‖ := by
  set s := ∑ i, y i • refRow e z f W i with hs
  by_cases h0 : ‖s‖ = 0
  · rw [h0]; positivity
  have s0 : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have a := ref_y (κ := 0) e z f W s y
  simp only [zero_sub, mul_neg, Finset.sum_neg_distrib] at a
  have b : ‖s‖ ^ 2 = ∑ i, y i * ⟪refRow e z f W i, s⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hs]
    rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have c1 : |∑ i, y i * (⟪s, e⟫ * z i)| ≤ ‖s‖ * √(∑ i, z i ^ 2) := by
    have e1 : ∑ i, y i * (⟪s, e⟫ * z i) = ⟪s, e⟫ * ∑ i, y i * z i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, abs_mul]
    have := sum_nm y z
    rw [hy, one_mul] at this
    refine mul_le_mul ?_ this (abs_nonneg _) (norm_nonneg _)
    have := abs_real_inner_le_norm s e
    rwa [he, mul_one] at this
  have c2 : |∑ i, pf f y i * ⟪W i, s - ⟪s, e⟫ • e⟫| ≤ ‖rm W‖ * ‖s‖ := by
    refine (sum_nm _ _).trans ?_
    have e1 : √(∑ i, ⟪W i, s - ⟪s, e⟫ • e⟫ ^ 2) = ‖rm W (pef e s)‖ := by rw [← rm_sq, Real.sqrt_sq (norm_nonneg _)]; rfl
    rw [e1]
    have e2 : ‖pf f y‖ ≤ 1 := by rw [← hy]; exact pf_le' f y
    have e3 : ‖rm W (pef e s)‖ ≤ ‖rm W‖ * ‖s‖ := ((rm W).le_opNorm _).trans (mul_le_mul_of_nonneg_left (pef_le he s) (norm_nonneg _))
    calc _ ≤ 1 * ‖rm W (pef e s)‖ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact e3
  have := (abs_le.mp c1).2
  have := (abs_le.mp c2).2
  refine le_of_mul_le_mul_right (a := ‖s‖) ?_ s0
  rw [← sq, b]; linarith

/-- **Tail bound for the operator norm of the reference matrix.** -/
theorem op_tight {ν : Measure (ℝ × ℝ)} (H : Sc ν) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) : ∃ C > 0, ∀ᶠ k in Rg r,
    rvl ν k.1 k.2 {q | ∃ y : EuclideanSpace ℝ (Fin k.2), y ∈ Sv k.2 ∧ C * √(k.2:ℝ) < ‖∑ i, y i • rfm q i‖} ≤ ENNReal.ofReal δ := by
  have := H.prob
  obtain ⟨B, B0, hB⟩ := be_op hr
  set z2 := ∫ q, q.1 ^ 2 ∂ν
  have z20 : 0 ≤ z2 := integral_nonneg fun _ => sq_nonneg _
  have L := lln (μ := ν) (φ := fun q => q.1 ^ 2) (by fun_prop) (ml_sq H.z2) one_pos
  have mpx (k : ℕ × ℕ) : (rvl ν k.1 k.2).map (fun q => q.2.1) = Measure.pi fun _ : Fin k.2 => ν :=
    ((measurePreserving_fst (μ := Measure.pi fun _ : Fin k.2 => ν) (ν := be (Ed k.1) k.2)).comp (measurePreserving_snd (μ := sphU (Ed k.1)))).map_eq
  have L' := (Sm.comp L (Rg.snd (r := r))).map (fun k => (by fun_prop : Measurable fun q : Rv k.1 k.2 => q.2.1)) mpx
  set τ := 2 * (B + 1) / δ with hτ
  have τ0 : 0 < τ := by positivity
  refine ⟨√(z2 + 1) + √τ, by positivity, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp L' (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ)), Rg.up hr, Rg.pos] with k h1 h2 k0
  have n1 : 1 ≤ k.2 := by exact_mod_cast k0
  have mb := hB k.1 k.2 n1 h2
  have p2 := mb.mk (fun _ => sq_nonneg _) (show 0 < τ * k.2 by positivity)
  have e2 : B * k.2 / (τ * k.2) ≤ δ / 2 := by
    rw [mul_div_mul_right _ _ k0.ne', hτ, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have p3 : rvl ν k.1 k.2 ((fun q => q.2.2) ⁻¹' {W | τ * k.2 < ‖rm W‖ ^ 2}) ≤ ENNReal.ofReal (δ / 2) := by
    have mp : (rvl ν k.1 k.2).map (fun q => q.2.2) = be (Ed k.1) k.2 :=
      ((measurePreserving_snd (μ := Measure.pi fun _ : Fin k.2 => ν) (ν := be (Ed k.1) k.2)).comp (measurePreserving_snd (μ := sphU (Ed k.1)))).map_eq
    refine (Measure.le_map_apply (by fun_prop) _).trans ?_
    rw [mp]; exact p2.trans (ENNReal.ofReal_le_ofReal e2)
  have hd : 0 < k.1 ∨ k.1 = 0 := by omega
  have one : (rvl ν k.1 k.2) {q | ¬ (‖q.1‖ = 1 ∨ ∀ x : Ed k.1, x = 0)} = 0 := by
    rcases hd with hd | hd
    · have : Nonempty (Fin k.1) := ⟨⟨0, hd⟩⟩
      have := (sphU_sph (E := Ed k.1)).prob
      have mp : MeasurePreserving (fun q : Rv k.1 k.2 => q.1) (rvl ν k.1 k.2) (sphU (Ed k.1)) := measurePreserving_fst
      have := mp.quasiMeasurePreserving.ae (sphU_sph (E := Ed k.1)).nm
      exact ae_iff.mp (this.mono fun q hq => Or.inl hq)
    · have : ∀ x : Ed k.1, x = 0 := fun x => by ext i; exact absurd i.2 (by omega)
      simp [this]
  have sub : {q : Rv k.1 k.2 | ∃ y : EuclideanSpace ℝ (Fin k.2), y ∈ Sv k.2 ∧ (√(z2 + 1) + √τ) * √(k.2:ℝ) < ‖∑ i, y i • rfm q i‖} ⊆
      ((fun q : Rv k.1 k.2 => q.2.1) ⁻¹' {x | 1 < |avr (fun q => q.1 ^ 2) x - z2|} ∪ (fun q => q.2.2) ⁻¹' {W | τ * k.2 < ‖rm W‖ ^ 2}) ∪ {q | ¬ (‖q.1‖ = 1 ∨ ∀ x : Ed k.1, x = 0)} := by
    rintro q ⟨y, hy, a⟩
    by_contra hc
    simp only [mem_union, not_or, mem_preimage, Set.mem_ofPred_eq, not_lt, not_and, not_not] at hc
    obtain ⟨⟨x1, x2⟩, x3⟩ := hc
    refine absurd a (not_lt.mpr ?_)
    rcases or_iff_not_imp_left.mpr x3 with x3 | x3
    · refine (rfm_op x3 _ _ _ hy.2).trans ?_
      rw [add_mul, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul τ0.le]
      refine add_le_add (Real.sqrt_le_sqrt ?_) (Real.le_sqrt_of_sq_le x2)
      have := (abs_le.mp x1).2
      unfold avr at this
      rw [← div_le_iff₀ k0]; linarith
    · rw [x3 (∑ i, y i • rfm q i), norm_zero]; positivity
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [one, add_zero]
  refine (measure_union_le _ _).trans ((add_le_add h1 p3).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
end Full
