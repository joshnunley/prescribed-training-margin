import Full.Orc2
/-! **The oracle problem**: Gaussian comparison around the true direction, attainment. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {γ : Measure ℝ} {κ c r t η ρ : ℝ} {d n : ℕ}

theorem gvl0 (g b : Fin n → ℝ) (ρ : ℝ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Sv n) : ρ - √(∑ i, max 0 (b i - g i) ^ 2) ≤ gvl (fun _ => 0) g b ρ y := by
  have e : pf (fun _ => 0) y = y := pf0 _
  unfold gvl
  rw [e, hy.2, one_mul]
  have a1 : ∑ i, y i * b i - ∑ i, y i * g i ≤ ∑ i, y i * max 0 (b i - g i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hy.1 i)
  have a2 := (le_abs_self _).trans (cs_sum y fun i => max 0 (b i - g i))
  rw [← EuclideanSpace.real_norm_sq_eq, hy.2, one_pow, Real.sqrt_one, one_mul] at a2
  linarith

/-- Slack gives a unit vector that meets the margin and has alignment at least `l(t)`. -/
theorem ofeas {X : Fin n → Ed d} {e : Ed d} (he : ‖e‖ = 1) (hκ : 0 ≤ κ) (ht : 0 < t) (H : ∀ y ∈ Sv n, 0 < slk X e κ t y) : ∃ w : Ed d, ‖w‖ = 1 ∧ ell t ≤ ⟪w, e⟫ ∧ ∀ i, κ ≤ ⟪X i, w⟫ := by
  obtain ⟨x, x1, x2, x3⟩ := feas he H
  have s0 := s_pos t
  have s2 := s_sq t
  have l0 : 0 < ell t := div_pos ht s0
  set w : Ed d := (√(1 + t ^ 2))⁻¹ • (t • e + x) with hw
  have wn : ‖w‖ ≤ 1 := by
    rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg s0.le, inv_mul_le_iff₀ s0, mul_one]
    refine le_of_sq_le_sq ?_ s0.le
    rw [s2, norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm, x2]
    nlinarith [norm_nonneg x]
  have wm (i : Fin n) : κ ≤ ⟪X i, w⟫ := by
    rw [hw, real_inner_smul_right, inner_add_right, real_inner_smul_right, le_inv_mul_iff₀ s0]; linarith [x3 i]
  have we : ⟪w, e⟫ = ell t := by
    rw [hw, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, x2, ell]; ring
  have w0 : w ≠ 0 := fun h => by rw [h, inner_zero_left] at we; linarith
  have wp := norm_pos_iff.mpr w0
  have i1 : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ wp).mpr wn
  refine ⟨dr w, dr_norm w0, ?_, fun i => ?_⟩
  · rw [dr, real_inner_smul_left, we]; exact le_mul_of_one_le_left l0.le i1
  · rw [dr, real_inner_smul_right]; exact (wm i).trans (le_mul_of_one_le_left (hκ.trans (wm i)) i1)

namespace Oml
variable (h : Oml γ)
include h

/-- **Attainment**, uniformly over the direction: at a strictly feasible `l(t)` there is a classifier with margin `κ` and alignment at least `l(t)`. -/
theorem oatt (hr : 0 < r) (hκ : 0 ≤ κ) (ht : 0 < t) (hJ : orj γ r κ (ell t) < 0) : ∃ β : ℕ × ℕ → ℝ≥0∞, Tendsto β (Rg r) (𝓝 0) ∧
    ∀ᶠ k in Rg r, ∀ e : Ed k.1, ‖e‖ = 1 → orl γ k.1 k.2 {q | ¬ ∃ w : Ed k.1, ‖w‖ = 1 ∧ ell t ≤ ⟪w, e⟫ ∧ ∀ i, κ ≤ ⟪orw e q i, w⟫} ≤ β k := by
  have := h.prob; have := h.p2
  have hv := mul_neg_of_pos_of_neg (show 0 < 1 + t ^ 2 by positivity) hJ
  rw [h.orj_t] at hv
  have mm : MemLp (fun q : ℝ × ℝ => max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2)) 2 (γ.prod g1) := by
    have := h.oml (κ * √(1 + t ^ 2)) t 1
    simpa only [one_mul] using this
  have v0 : 0 ≤ ∫ q, max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2 ∂(γ.prod g1) := integral_nonneg fun _ => sq_nonneg _
  have L1 (δ : ℝ) (hδ : 0 < δ) := lln (μ := γ.prod g1) (φ := fun q => max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2) (by fun_prop) (ml_sq mm) hδ
  set v := ∫ q, max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2 ∂(γ.prod g1)
  set α := (√r - √v) / 4 with hα
  have α0 : 0 < α := by have := Real.sqrt_lt_sqrt v0 (show v < r by linarith); simp only [hα]; linarith
  have F1 := (Sm.comp (L1 (α ^ 2) (by positivity)) (Rg.snd (r := r))).map (fun k => measurable_fst)
    (fun k : ℕ × ℕ => (measurePreserving_fst (μ := Measure.pi fun _ : Fin k.2 => γ.prod g1) (ν := stdGaussian (Ed k.1))).map_eq)
  have F2 := (nmh hr α0).map (fun k => measurable_snd) (fun k : ℕ × ℕ => (measurePreserving_snd (μ := Measure.pi fun _ : Fin k.2 => γ.prod g1) (ν := stdGaussian (Ed k.1))).map_eq)
  have H := F1.union F2
  have T : Tendsto (fun k : ℕ × ℕ => ENNReal.ofReal (1 / (α * √(k.2:ℝ)) ^ 2)) (Rg r) (𝓝 0) := by
    have a : Tendsto (fun k : ℕ × ℕ => 1 / (α * √(k.2:ℝ)) ^ 2) (Rg r) (𝓝 0) := by
      have b : Tendsto (fun x : ℝ => 1 / (α * √x) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_sqrt_atTop.const_mul_atTop α0))
      exact b.comp Rg.rows
    simpa using ENNReal.tendsto_ofReal a
  have H2 := ENNReal.Tendsto.const_mul (a := 2) (Tendsto.add H T) (Or.inr (by norm_num))
  rw [add_zero, mul_zero] at H2
  refine ⟨_, H2, ?_⟩
  filter_upwards [Rg.pos (l := r), (Rg.dim hr).eventually_ge_atTop 2] with k k0 k2 e he
  have hd : 2 ≤ k.1 := by exact_mod_cast k2
  have sn := Real.sqrt_pos.mpr k0
  have mA := (cl_ex (sv_cpt k.2) (g := fun p : EuclideanSpace ℝ (Fin k.2) × ((Fin k.2 → ℝ) × (Fin k.2 → Ed k.1)) => slk (orw e p.2) e κ t p.1) (by
    have (i : Fin k.2) : Continuous fun p : EuclideanSpace ℝ (Fin k.2) × ((Fin k.2 → ℝ) × (Fin k.2 → Ed k.1)) => orw e p.2 i := (orw_cont e i).comp continuous_snd
    unfold slk pef; fun_prop) (α / 3 * √(k.2:ℝ))).measurableSet
  refine (measure_mono (t := {q | ∃ y ∈ Sv k.2, slk (orw e q) e κ t y ≤ α / 3 * √(k.2:ℝ)}) ?_).trans ?_
  · intro q hq
    by_contra hc
    refine hq (ofeas he hκ ht fun y hy => ?_)
    by_contra h0
    exact hc ⟨y, hy, (not_lt.mp h0).trans (by positivity)⟩
  set V : Set ((Fin k.2 → ℝ × ℝ) × Ed k.1) := Prod.fst ⁻¹' {x | α ^ 2 < |avr (fun q : ℝ × ℝ => max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2) x - v|} ∪ Prod.snd ⁻¹' {h | α < |‖h‖ / √(k.2:ℝ) - √r|} with hV
  refine (fub_two (μ := Measure.pi fun _ : Fin k.2 => γ) (ν := be (Ed k.1) k.2) (ρ := (Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1)))
    (B := ((fun q : (Fin k.2 → ℝ) × ((Fin k.2 → ℝ) × Ed k.1) => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) ⁻¹' V) ∪ (univ ×ˢ (univ ×ˢ {x | α * √(k.2:ℝ) < |⟪x, e⟫|}))) mA fun x => ?_).trans (mul_le_mul_right ?_ 2)
  · refine le_trans (measure_mono ?_) ((gord2 (κ := κ) (t := t) hd he x (fun _ => 0) (show 0 < α / 3 * √(k.2:ℝ) by positivity)).trans (mul_le_mul_right (measure_mono ?_) 2))
    · rintro W ⟨y, hy, a⟩; exact ⟨y, hy, a⟩
    · rintro q ⟨y, hy, a⟩
      by_contra hc
      simp only [mem_ofPred_eq, mem_union, not_or, hV] at hc
      obtain ⟨n0, n3⟩ := hc
      have n0 : (x, q) ∉ (fun q : (Fin k.2 → ℝ) × ((Fin k.2 → ℝ) × Ed k.1) => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) ⁻¹' V := n0
      have n1 : |avr (fun q : ℝ × ℝ => max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2) (fun i => (x i, q.1 i)) - v| ≤ α ^ 2 := not_lt.mp fun hh => n0 (Or.inl hh)
      have n2 : |‖q.2‖ / √(k.2:ℝ) - √r| ≤ α := not_lt.mp fun hh => n0 (Or.inr hh)
      have n3 : |⟪q.2, e⟫| ≤ α * √(k.2:ℝ) := not_lt.mp fun hh => n3 ⟨mem_univ _, mem_univ _, hh⟩
      have b0 := (gvl0 q.1 (fun i => κ * √(1 + t ^ 2) - t * x i) ‖pef e q.2‖ hy).trans a
      have b1 : √((∑ i, max 0 (κ * √(1 + t ^ 2) - t * x i - q.1 i) ^ 2) / k.2) ≤ √v + α := by
        refine (Real.sqrt_le_sqrt (show _ ≤ v + α ^ 2 by have := (abs_le.mp n1).2; unfold avr at this; linarith)).trans ?_
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have := Real.sq_sqrt v0
        nlinarith [mul_nonneg (Real.sqrt_nonneg v) α0.le]
      rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_le_iff₀ sn] at b1
      have b2 : (√r - α) * √(k.2:ℝ) ≤ ‖q.2‖ := by rw [← le_div_iff₀ sn]; linarith [(abs_le.mp n2).1]
      have b3 := pef_ge he q.2
      have b4 : √r = √v + 4 * α := by rw [hα]; ring
      rw [b4] at b2
      nlinarith [mul_pos α0 sn]
  · refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (Measure.le_map_apply (μ := (Measure.pi fun _ : Fin k.2 => γ).prod ((Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1)))) (f := fun q => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) (by fun_prop) V).trans (le_of_eq ?_)
      rw [zip1 k.1 k.2]
    · rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
      exact tail_e he (by positivity)
end Oml
end Full
