import Full.Orc1
import Full.Fs1
/-! **The oracle problem**: Gaussian comparison around the true direction, upper bound for the alignment. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {γ : Measure ℝ} {κ c r t η ρ : ℝ} {d n : ℕ}

/-- Law of the scalars `G_i` and the Gaussian matrix. -/
def orl (γ : Measure ℝ) (d n : ℕ) : Measure ((Fin n → ℝ) × (Fin n → Ed d)) := (Measure.pi fun _ : Fin n => γ).prod (be (Ed d) n)
/-- Rows `G_i e + W_i - ⟪W_i, e⟫ e`. -/
def orw (e : Ed d) (q : (Fin n → ℝ) × (Fin n → Ed d)) : Fin n → Ed d := refRow e q.1 (fun _ => 0) q.2

theorem orw_eq (e : Ed d) (q : (Fin n → ℝ) × (Fin n → Ed d)) (i : Fin n) : orw e q i = q.1 i • e + (q.2 i - ⟪q.2 i, e⟫ • e) := by
  unfold orw refRow; simp

theorem orw_cont (e : Ed d) (i : Fin n) : Continuous fun q : (Fin n → ℝ) × (Fin n → Ed d) => orw e q i := by
  simp only [orw_eq]; fun_prop

theorem zip1 [IsProbabilityMeasure γ] (d n : ℕ) : ((Measure.pi fun _ : Fin n => γ).prod ((Gor.G (Fin n)).prod (stdGaussian (Ed d)))).map (fun q => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) =
    (Measure.pi fun _ : Fin n => γ.prod g1).prod (stdGaussian (Ed d)) := by
  have h1 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => γ) (Gor.G (Fin n)) (stdGaussian (Ed d))).symm
  have h2 := ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => g1)).symm).prod (MeasurePreserving.id (stdGaussian (Ed d)))
  exact (h2.comp h1).map_eq

/-- Existence over a compact set of a point with a small value is a closed condition on the parameter. -/
theorem cl_ex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {g : X × Y → ℝ} (hg : Continuous g) (a : ℝ) : IsClosed {y | ∃ x ∈ K, g (x, y) ≤ a} := by
  have := isCompact_iff_compactSpace.mp hK
  have cT : IsClosed {p : K × Y | g (p.1.1, p.2) ≤ a} := isClosed_le (by fun_prop) continuous_const
  have := isClosedMap_snd_of_compactSpace _ cT
  convert this using 1
  ext y
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨(⟨x, hx⟩, y), h, rfl⟩
  · rintro ⟨⟨x, y'⟩, h, rfl⟩; exact ⟨x.1, x.2, h⟩

theorem pf0 (y : Fin n → ℝ) : pf (fun _ => 0) y = WithLp.toLp 2 y := by ext i; simp [pf]

/-- The list with a zero second entry. -/
def lft (x : Fin n → ℝ × ℝ) (i : Fin n) : (ℝ × ℝ) × ℝ := (((x i).1, 0), (x i).2)

/-- **Test vector** for the oracle problem. -/
theorem owit_y (κ c ρ : ℝ) (x : Fin n → ℝ × ℝ) : ∃ y ∈ Tv n, √(∑ i, max 0 (odf κ c (x i)) ^ 2) - √(1 - c ^ 2) * ρ ≤ tval κ c ρ (lft x) y ∨ 0 ≤ tval κ c ρ (lft x) y ∧ √(∑ i, max 0 (odf κ c (x i)) ^ 2) = 0 := by
  have nn : 0 ≤ ∑ i, max 0 (odf κ c (x i)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have S2 := Real.sq_sqrt nn
  set S := √(∑ i, max 0 (odf κ c (x i)) ^ 2)
  by_cases h0 : S = 0
  · refine ⟨fun _ => 0, ⟨fun _ => le_rfl, by simp⟩, Or.inr ⟨?_, h0⟩⟩
    have : pf (fun i => (lft x i).1.2) (fun _ => 0) = 0 := by ext i; simp [pf]
    unfold tval; rw [this]; simp
  have S0 : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  have e0 : ∑ i, (S⁻¹ * max 0 (odf κ c (x i))) ^ 2 = 1 := by
    simp only [mul_pow]; rw [← Finset.mul_sum, ← S2, ← mul_pow, inv_mul_cancel₀ h0, one_pow]
  refine ⟨fun i => S⁻¹ * max 0 (odf κ c (x i)), ⟨fun i => mul_nonneg (inv_nonneg.mpr S0.le) (le_max_left _ _), e0.le⟩, Or.inl (le_of_eq ?_)⟩
  have e1 : pf (fun i => (lft x i).1.2) (fun i => S⁻¹ * max 0 (odf κ c (x i))) = WithLp.toLp 2 fun i => S⁻¹ * max 0 (odf κ c (x i)) := pf0 _
  have e2 : ‖(WithLp.toLp 2 fun i => S⁻¹ * max 0 (odf κ c (x i)) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]; exact e0
  unfold tval
  rw [e1, e2, one_mul, sub_left_inj, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e3 (i : Fin n) : S⁻¹ * max 0 (odf κ c (x i)) * (κ - c * (lft x i).1.1) - √(1 - c ^ 2) * (S⁻¹ * max 0 (odf κ c (x i)) * (lft x i).2) = S⁻¹ * max 0 (odf κ c (x i)) ^ 2 := by
    have : max 0 (odf κ c (x i)) * odf κ c (x i) = max 0 (odf κ c (x i)) ^ 2 := by
      rcases le_total 0 (odf κ c (x i)) with q | q
      · rw [max_eq_right q]; ring
      · rw [max_eq_left q]; ring
    rw [← this]; unfold lft odf; ring
  simp only [e3]
  rw [← Finset.mul_sum, ← S2, sq, inv_mul_cancel_left₀ h0]

namespace Oml
variable (h : Oml γ)
include h

/-- With high probability a test vector shows a deficit of order `√n` for all alignments near `c`. -/
theorem owit (hr : 0 < r) (hc : c ∈ Icc (-1:ℝ) 1) (hJ : 0 < orj γ r κ c) : ∃ η > 0, ∃ δ > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => γ.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c', |c - c'| < δ ∧ ∀ y ∈ Tv k.2, tval κ c' ‖q.2‖ (lft q.1) y ≤ η * √(k.2:ℝ)} := by
  have := h.p2; have := h.prob
  have mm : MemLp (fun q => max 0 (odf κ c q)) 2 (γ.prod g1) := h.oml κ c _
  have L1 (δ : ℝ) (hδ : 0 < δ) := lln (μ := γ.prod g1) (φ := fun q => max 0 (odf κ c q) ^ 2) (by unfold odf; fun_prop) (ml_sq mm) hδ
  have L5 := lln (μ := γ.prod g1) (φ := fun q : ℝ × ℝ => q.1 ^ 2) (by fun_prop) (ml_sq h.gml) one_pos
  have L6 := lln (μ := γ.prod g1) (φ := fun q : ℝ × ℝ => q.2 ^ 2) (by fun_prop) (ml_sq h.nml) one_pos
  have e6 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂(γ.prod g1) = 1 := by
    have := integral_fun_snd (μ := γ) (ν := g1) (fun x : ℝ => x ^ 2)
    rw [this, g1_sq]; simp
  simp only [e6] at L6
  set s := √(1 - c ^ 2) with hs
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  unfold orj at hJ
  set A := ∫ q, max 0 (odf κ c q) ^ 2 ∂(γ.prod g1)
  set Z := ∫ q : ℝ × ℝ, q.1 ^ 2 ∂(γ.prod g1)
  have Z0 : 0 ≤ Z := integral_nonneg fun _ => sq_nonneg _
  have gap : √r * s < √A := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [mul_pow, Real.sq_sqrt hr.le, s2]; linarith
  set η := (√A - √r * s) / 5 with hη
  have η0 : 0 < η := by have : 0 < √A - √r * s := by linarith
                        positivity
  obtain ⟨δ1, δ10, hδ1⟩ := Metric.eventually_nhds_iff.mp ((Real.continuous_sqrt.tendsto A).eventually (lt_mem_nhds (show √A - η < √A by linarith)))
  have cs' : Tendsto (fun c' : ℝ => |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + (√r + 1))) (𝓝 c) (𝓝 0) := by
    have : Continuous fun c' : ℝ => |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + (√r + 1)) := by fun_prop
    simpa using this.tendsto c
  obtain ⟨δ3, δ30, hδ3⟩ := Metric.eventually_nhds_iff.mp (cs'.eventually (gt_mem_nhds η0))
  have w0 : 0 < √(Z + 1) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨η, η0, min δ3 (η / √(Z + 1)), by positivity, ?_⟩
  have mpx (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => γ.prod g1).prod (stdGaussian (Ed k.1))).map Prod.fst = Measure.pi fun _ : Fin k.2 => γ.prod g1 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin k.2 => γ.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have mpy (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => γ.prod g1).prod (stdGaussian (Ed k.1))).map Prod.snd = stdGaussian (Ed k.1) := (measurePreserving_snd (μ := Measure.pi fun _ : Fin k.2 => γ.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have F1 := (Sm.comp (L1 (δ1 / 2) (half_pos δ10)) (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F5 := (Sm.comp L5 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F6 := (Sm.comp L6 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F7 := (nmh hr (lt_min η0 one_pos)).map (fun k => measurable_snd) mpy
  refine (((F1.union F5).union F6).union F7).mono ?_
  filter_upwards [Rg.pos (l := r)] with k k0 x hx
  by_contra hn
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨⟨n1, n5⟩, n6⟩, n7⟩ := hn
  have n1 : |avr (fun q => max 0 (odf κ c q) ^ 2) x.1 - A| ≤ δ1 / 2 := not_lt.mp n1
  have n5 : |avr (fun q : ℝ × ℝ => q.1 ^ 2) x.1 - Z| ≤ 1 := not_lt.mp n5
  have n6 : |avr (fun q : ℝ × ℝ => q.2 ^ 2) x.1 - 1| ≤ 1 := not_lt.mp n6
  have n7 : |‖x.2‖ / √(k.2:ℝ) - √r| ≤ min η 1 := not_lt.mp n7
  obtain ⟨c', hc', hy⟩ := hx
  have kn : 0 < k.2 := by exact_mod_cast k0
  have sn := Real.sqrt_pos.mpr k0
  have v1 := hδ1 (y := avr (fun q => max 0 (odf κ c q) ^ 2) x.1) (by rw [Real.dist_eq]; linarith)
  have v2 : √(avr (fun q => max 0 (odf κ c q) ^ 2) x.1) = √(∑ i, max 0 (odf κ c (x.1 i)) ^ 2) / √(k.2:ℝ) := Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  rw [v2, lt_div_iff₀ sn] at v1
  have v3 : ‖x.2‖ ≤ (√r + η) * √(k.2:ℝ) := by
    rw [← div_le_iff₀ sn]; linarith [(abs_le.mp (n7.trans (min_le_left _ _))).2]
  have v4 := mul_le_mul_of_nonneg_left v3 s0
  obtain ⟨y, hyT, hv⟩ := owit_y κ c ‖x.2‖ x.1
  have v5 := wit_c (κ := κ) (c := c) (c' := c') (R := √r + 1) kn (lft x.1) η0 Z0 (norm_nonneg x.2) (show avr (fun q : ℝ × ℝ => q.1 ^ 2) x.1 ≤ Z + 1 by linarith [(abs_le.mp n5).2])
    (show avr (fun q : ℝ × ℝ => q.2 ^ 2) x.1 ≤ 2 by linarith [(abs_le.mp n6).2]) (by linarith [(abs_le.mp (n7.trans (min_le_right _ _))).2])
    (hc'.trans_le (min_le_right _ _)) (hδ3 (by rw [dist_comm, Real.dist_eq]; exact hc'.trans_le (min_le_left _ _))) hyT
  have v6 := hy y hyT
  have e5 : √A = √r * s + 5 * η := by rw [hη]; ring
  have ηn := mul_pos η0 sn
  have v7 : s * (η * √(k.2:ℝ)) ≤ η * √(k.2:ℝ) := mul_le_of_le_one_left ηn.le s1
  rw [e5] at v1
  rcases hv with hv | ⟨-, hv⟩
  · nlinarith
  · rw [hv] at v1
    have : 0 ≤ √r * s := by positivity
    nlinarith

theorem owit_K (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hJ : ∀ c ∈ K, 0 < orj γ r κ c) : ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => γ.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c ∈ K, ∀ y ∈ Tv k.2, tval κ c ‖q.2‖ (lft q.1) y ≤ η * √(k.2:ℝ)} := by
  refine hK.induction_on (p := fun K => ∃ η > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => γ.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c ∈ K, ∀ y ∈ Tv k.2, tval κ c ‖q.2‖ (lft q.1) y ≤ η * √(k.2:ℝ)}) ⟨1, one_pos, ?_⟩ ?_ ?_ ?_
  · simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, Sm, measure_empty]; exact tendsto_const_nhds
  · rintro s t hst ⟨η, η0, H⟩
    exact ⟨η, η0, H.mono (Eventually.of_forall fun k q ⟨c, hc, a⟩ => ⟨c, hst hc, a⟩)⟩
  · rintro s t ⟨η, η0, H⟩ ⟨η', η0', H'⟩
    refine ⟨min η η', lt_min η0 η0', (H.union H').mono (Eventually.of_forall fun k q ⟨c, hc, a⟩ => ?_)⟩
    rcases hc with hc | hc
    · exact Or.inl ⟨c, hc, fun y hy => (a y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))⟩
    · exact Or.inr ⟨c, hc, fun y hy => (a y hy).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))⟩
  · intro c hc
    obtain ⟨η, η0, δ, δ0, H⟩ := h.owit hr (hKi hc) (hJ c hc)
    refine ⟨Metric.ball c δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c δ0), η, η0, H.mono (Eventually.of_forall fun k q ⟨c', hc', a⟩ => ⟨c', ?_, a⟩)⟩
    rwa [Metric.mem_ball, dist_comm, Real.dist_eq] at hc'

/-- **Excluded alignments with the true direction**, uniformly over the direction. -/
theorem oexc (hr : 0 < r) {K : Set ℝ} (hK : IsCompact K) (hKi : K ⊆ Icc (-1:ℝ) 1) (hJ : ∀ c ∈ K, 0 < orj γ r κ c) : ∃ β : ℕ × ℕ → ℝ≥0∞, Tendsto β (Rg r) (𝓝 0) ∧
    ∀ᶠ k in Rg r, ∀ e : Ed k.1, ‖e‖ = 1 → orl γ k.1 k.2 {q | ∃ w : Ed k.1, ‖w‖ = 1 ∧ ⟪w, e⟫ ∈ K ∧ ∀ i, κ ≤ ⟪orw e q i, w⟫} ≤ β k := by
  have := h.prob
  obtain ⟨η, η0, H⟩ := h.owit_K hr hK hKi hJ
  have H2 := ENNReal.Tendsto.const_mul (a := 2) H (Or.inr (by norm_num))
  rw [mul_zero] at H2
  refine ⟨_, H2, ?_⟩
  filter_upwards [Rg.pos (l := r), (Rg.dim hr).eventually_ge_atTop 2] with k k0 k2 e he
  have hd : 2 ≤ k.1 := by exact_mod_cast k2
  have sn := Real.sqrt_pos.mpr k0
  let Q : Set (Ed k.1) := {w | ‖w‖ = 1 ∧ ⟪w, e⟫ ∈ K}
  have cQ : IsCompact Q := by
    refine (isCompact_sphere (0 : Ed k.1) 1).of_isClosed_subset (IsClosed.inter (isClosed_eq continuous_norm continuous_const) (hK.isClosed.preimage (by fun_prop : Continuous fun w : Ed k.1 => ⟪w, e⟫))) fun w hw => ?_
    simpa using hw.1
  have mA := (cl_ex cQ (g := fun p : Ed k.1 × ((Fin k.2 → ℝ) × (Fin k.2 → Ed k.1)) => dfn κ (orw e p.2) p.1) (by
    have (i : Fin k.2) : Continuous fun p : Ed k.1 × ((Fin k.2 → ℝ) × (Fin k.2 → Ed k.1)) => orw e p.2 i := (orw_cont e i).comp continuous_snd
    unfold dfn; fun_prop) (η / 2 * √(k.2:ℝ))).measurableSet
  refine (measure_mono (t := {q | ∃ w ∈ Q, dfn κ (orw e q) w ≤ η / 2 * √(k.2:ℝ)}) ?_).trans ?_
  · rintro q ⟨w, hw, hwK, hm⟩
    refine ⟨w, ⟨hw, hwK⟩, ?_⟩
    have : dfn κ (orw e q) w = 0 := by
      unfold dfn
      have (i : Fin k.2) : max 0 (κ - ⟪orw e q i, w⟫) = 0 := max_eq_left (by linarith [hm i])
      simp [this]
    rw [this]; positivity
  · refine (fub_two (μ := Measure.pi fun _ : Fin k.2 => γ) (ν := be (Ed k.1) k.2) (ρ := (Gor.G (Fin k.2)).prod (stdGaussian (Ed k.1)))
      (B := (fun q : (Fin k.2 → ℝ) × ((Fin k.2 → ℝ) × Ed k.1) => ((fun i => (q.1 i, q.2.1 i)), q.2.2)) ⁻¹' {q | ∃ c ∈ K, ∀ y ∈ Tv k.2, tval κ c ‖q.2‖ (lft q.1) y ≤ η * √(k.2:ℝ)}) mA fun x => ?_).trans (mul_le_mul_right ?_ 2)
    · refine le_trans (measure_mono ?_) ((gord1 (κ := κ) hd he x (fun _ => 0) hK (show 0 < η / 2 * √(k.2:ℝ) by positivity)).trans (mul_le_mul_right (measure_mono ?_) 2))
      · rintro W ⟨w, ⟨hw, hwK⟩, a⟩; exact ⟨w, hw, hwK, a⟩
      · rintro q ⟨c, hc, a⟩; exact ⟨c, hc, fun y hy => (a y hy).trans (by linarith)⟩
    · rw [← zip1 k.1 k.2]
      exact Measure.le_map_apply (by fun_prop) _
end Oml
end Full
