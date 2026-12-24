import Full.Ra1
/-! **Excluded inner products**, for the two Gaussian vectors. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ c r : ℝ}

theorem Rg.fst (hr : 0 < r) : Tendsto (fun k : ℕ × ℕ => k.1) (Rg r) atTop := tendsto_natCast_atTop_iff.mp (Rg.dim hr)
theorem Rg.snd : Tendsto (fun k : ℕ × ℕ => k.2) (Rg r) atTop := tendsto_natCast_atTop_iff.mp Rg.rows

theorem std_of (d : ℕ) : (stdGaussian (Ed d)).map (fun x : Ed d => (x : Fin d → ℝ)) = Measure.pi fun _ : Fin d => g1 := by
  have h := map_pi_eq_stdGaussian (ι := Fin d)
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- Length of a Gaussian vector. -/
theorem nmh (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) : Sm (Rg r) (fun k : ℕ × ℕ => stdGaussian (Ed k.1)) fun k => {h | ε < |‖h‖ / √(k.2:ℝ) - √r|} := by
  have ct : Tendsto (fun p : ℝ × ℝ => √(p.1 * p.2)) (𝓝 (1, r)) (𝓝 √r) := by
    have : Continuous fun p : ℝ × ℝ => √(p.1 * p.2) := by fun_prop
    simpa using this.tendsto (1, r)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp (ct.eventually (Metric.closedBall_mem_nhds _ hε))
  have L := lln (μ := g1) (φ := fun x => x ^ 2) (by fun_prop) (ml_sq g1_ml2) (half_pos δ0)
  have L2 := (Sm.comp L (Rg.fst hr)).map (ν := fun k : ℕ × ℕ => stdGaussian (Ed k.1)) (f := fun k (x : Ed k.1) => (x : Fin k.1 → ℝ)) (fun k => by fun_prop) (fun k => std_of k.1)
  refine L2.mono ?_
  filter_upwards [Rg.pos, (Rg.dim hr).eventually_gt_atTop 0, Rg.ratio.eventually (Metric.ball_mem_nhds r δ0)] with k k2 k1 kr h hh
  change δ / 2 < |avr (fun x => x ^ 2) (h : Fin k.1 → ℝ) - ∫ x, x ^ 2 ∂g1|
  by_contra hc
  have e1 : ∫ x, x ^ 2 ∂g1 = 1 := g1_sq
  rw [e1] at hc
  have := hδ (y := (avr (fun x => x ^ 2) (h : Fin k.1 → ℝ), (k.1:ℝ) / k.2)) (max_lt (by rw [Real.dist_eq]; linarith) kr)
  have e2 : √(avr (fun x => x ^ 2) (h : Fin k.1 → ℝ) * ((k.1:ℝ) / k.2)) = ‖h‖ / √(k.2:ℝ) := by
    rw [avr, ← EuclideanSpace.real_norm_sq_eq, div_mul_div_cancel₀ k1.ne', Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  simp only [e2] at this
  rw [Real.dist_eq] at this
  exact absurd hh (not_lt.mpr this)

/-- The normalized value of the test vector as a function of the averages. -/
def Phi (s l : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 + l * p.2.1 + s * (p.2.1 * p.2.2.1 / p.2.2.2.1) - s * (√(p.1 - p.2.1 ^ 2 / p.2.2.2.1) * p.2.2.2.2)

theorem Phi_cont {A B a u : ℝ} (s l : ℝ) (a0 : a ≠ 0) : ContinuousAt (Phi s l) (A, B, 0, a, u) := by
  have c1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1 * p.2.2.1 / p.2.2.2.1) (A, B, 0, a, u) := ContinuousAt.div (by fun_prop) (by fun_prop) a0
  have c2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.2.1 ^ 2 / p.2.2.2.1) (A, B, 0, a, u) := ContinuousAt.div (by fun_prop) (by fun_prop) a0
  have c3 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => √(p.1 - p.2.1 ^ 2 / p.2.2.2.1)) (A, B, 0, a, u) := (continuousAt_fst.sub c2).sqrt
  exact ((by fun_prop : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => p.1 + l * p.2.1) (A, B, 0, a, u)).add (c1.const_mul s)).sub ((c3.mul (by fun_prop)).const_mul s)

/-- The normalized test vector. -/
theorem wit_y {n : ℕ} (hn : 0 < n) {κ c l ρ V A : ℝ} (hA : 0 ≤ A) (x : Fin n → (ℝ × ℝ) × ℝ)
    (hv : V < Phi √(1 - c ^ 2) l (avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x, avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x, ρ / √n))
    (hm : avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x ≤ A + 1) : ∃ y ∈ Tv n, V / √(A + 1) * √n < tval κ c ρ x y := by
  have k0 : (0:ℝ) < n := by exact_mod_cast hn
  have q0 : 0 < √(A + 1) := Real.sqrt_pos.mpr (by linarith)
  have q2 : √(A + 1) ^ 2 = A + 1 := Real.sq_sqrt (by linarith)
  have sn := Real.sqrt_pos.mpr k0
  have ss := Real.sq_sqrt k0.le
  have v3 := tval_m (κ := κ) (c := c) (l := l) (ρ := ρ) hn x
  refine ⟨fun i => (√(A + 1) * √n)⁻¹ * max 0 (dfc κ c l (x i)), ⟨fun i => mul_nonneg (by positivity) (le_max_left _ _), ?_⟩, ?_⟩
  · have e : ∑ i, ((√(A + 1) * √n)⁻¹ * max 0 (dfc κ c l (x i))) ^ 2 = avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x / (A + 1) := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, avr, inv_pow, mul_pow, q2, ss]; field_simp
    rw [e, div_le_one (by linarith)]; exact hm
  · rw [tval_smul _ _ (by positivity), v3, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    have : V / √(A + 1) * √n * (√(A + 1) * √n) = n * V := by
      calc _ = V * (√(A + 1) / √(A + 1)) * √n ^ 2 := by ring
        _ = _ := by rw [div_self q0.ne', ss]; ring
    rw [this]
    exact mul_lt_mul_of_pos_left hv k0

/-- Bounds for the change of the value with `c`. -/
theorem wit_c {n : ℕ} (hn : 0 < n) {κ c c' ρ Z R η : ℝ} (x : Fin n → (ℝ × ℝ) × ℝ) (hη : 0 < η) (hZ : 0 ≤ Z) (hρ : 0 ≤ ρ)
    (h5 : avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) x ≤ Z + 1) (h6 : avr (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) x ≤ 2) (h7 : ρ / √n ≤ R)
    (h1 : |c - c'| < η / √(Z + 1)) (h2 : |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + R) < η) {y : Fin n → ℝ} (hy : y ∈ Tv n) :
    tval κ c ρ x y - 2 * η * √n ≤ tval κ c' ρ x y := by
  have k0 : (0:ℝ) < n := by exact_mod_cast hn
  have sn := Real.sqrt_pos.mpr k0
  have w0 : 0 < √(Z + 1) := Real.sqrt_pos.mpr (by linarith)
  have v5 := tval_lip (κ := κ) (c := c) (c' := c') hρ x hy
  have b1 : √(∑ i, (x i).1.1 ^ 2) ≤ √n * √(Z + 1) := by
    rw [← Real.sqrt_mul k0.le]
    refine Real.sqrt_le_sqrt ?_
    rw [avr, div_le_iff₀ k0] at h5; linarith
  have b2 : √(∑ i, (x i).2 ^ 2) ≤ √n * √2 := by
    rw [← Real.sqrt_mul k0.le]
    refine Real.sqrt_le_sqrt ?_
    rw [avr, div_le_iff₀ k0] at h6; linarith
  have b3 : ρ ≤ √n * R := by rw [div_le_iff₀ sn] at h7; linarith
  have b4 : |c - c'| * √(∑ i, (x i).1.1 ^ 2) ≤ η * √n := by
    calc _ ≤ η / √(Z + 1) * (√n * √(Z + 1)) := mul_le_mul h1.le b1 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by field_simp
  have b5 : |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√(∑ i, (x i).2 ^ 2) + ρ) ≤ η * √n := by
    calc _ ≤ |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√n * √2 + √n * R) := mul_le_mul_of_nonneg_left (add_le_add b2 b3) (abs_nonneg _)
      _ = |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + R) * √n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2.le sn.le
  linarith

namespace Sc
variable (h : Sc ν)
include h

theorem f2_pos : 0 < ∫ q, q.2 ^ 2 ∂ν := by
  have := h.prob
  refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (ml_sq h.f2)).mpr ?_
  have : (Function.support fun q : ℝ × ℝ => q.2 ^ 2) =ᵐ[ν] univ := by
    filter_upwards [h.pos] with q hq
    exact propext ⟨fun _ => trivial, fun _ => (pow_pos hq 2).ne'⟩
  rw [measure_congr this, measure_univ]; exact one_pos

/-- The averages of the test vector. -/
theorem cs (κ c l : ℝ) : (∫ ω, ω.1.2 * max 0 (dfc κ c l ω) ∂(ν.prod g1)) ^ 2 ≤ (∫ q, q.2 ^ 2 ∂ν) * ∫ ω, max 0 (dfc κ c l ω) ^ 2 ∂(ν.prod g1) := by
  have a0 := h.f2_pos
  have m := h.dml' κ c l
  have i1 := ml_sq m
  have i2 := ml_mul h.fml m
  have i3 := ml_sq h.fml
  set A := ∫ ω, max 0 (dfc κ c l ω) ^ 2 ∂(ν.prod g1)
  have e2 : ∫ ω, ω.1.2 * max 0 (dfc κ c l ω) ∂(ν.prod g1) = ∫ ω, Fo ω * max 0 (dfc κ c l ω) ∂(ν.prod g1) := rfl
  rw [e2]
  set B := ∫ ω, Fo ω * max 0 (dfc κ c l ω) ∂(ν.prod g1) with hB
  have e3 := h.f_sq
  set a := ∫ q, q.2 ^ 2 ∂ν
  have nn : 0 ≤ ∫ ω, (a ^ 2 * max 0 (dfc κ c l ω) ^ 2 - 2 * a * B * (Fo ω * max 0 (dfc κ c l ω)) + B ^ 2 * Fo ω ^ 2) ∂(ν.prod g1) :=
    integral_nonneg fun ω => by
      have : a ^ 2 * max 0 (dfc κ c l ω) ^ 2 - 2 * a * B * (Fo ω * max 0 (dfc κ c l ω)) + B ^ 2 * Fo ω ^ 2 = (a * max 0 (dfc κ c l ω) - B * Fo ω) ^ 2 := by ring
      simp only [this]; exact sq_nonneg _
  have j : Integrable (fun ω => a ^ 2 * max 0 (dfc κ c l ω) ^ 2 - 2 * a * B * (Fo ω * max 0 (dfc κ c l ω))) (ν.prod g1) := (i1.const_mul _).sub (i2.const_mul _)
  rw [integral_add j (i3.const_mul _), integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, e3, ← hB] at nn
  have : 0 ≤ a * (a * A - B ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right this a0]

/-- **An excluded inner product.** With high probability a test vector shows a deficit of order `√n` for all inner products near `c`. -/
theorem wit (hr : 0 < r) (hc : c ∈ Icc (-1:ℝ) 1) (hf : forb ν r κ c) : ∃ η > 0, ∃ δ > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1)))
    fun k => {q | ∃ c', |c - c'| < δ ∧ ∀ y ∈ Tv k.2, tval κ c' ‖q.2‖ q.1 y ≤ η * √(k.2:ℝ)} := by
  have := h.p2; have := h.prob
  obtain ⟨l, hl⟩ := hf
  have cs := h.cs κ c l
  have a0 := h.f2_pos
  have mm := h.dml' κ c l
  have md : Measurable fun ω => max 0 (dfc κ c l ω) := by unfold dfc; fun_prop
  have L1 (δ : ℝ) (hδ : 0 < δ) := lln (μ := ν.prod g1) (φ := fun ω => max 0 (dfc κ c l ω) ^ 2) (md.pow_const 2) (ml_sq mm) hδ
  have L2 (δ : ℝ) (hδ : 0 < δ) := lln (μ := ν.prod g1) (φ := fun ω => ω.1.2 * max 0 (dfc κ c l ω)) (by fun_prop) (ml_mul h.fml mm) hδ
  have L3 (δ : ℝ) (hδ : 0 < δ) := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) (by fun_prop) (ml_mul h.fml h.nml) hδ
  have L4 (δ : ℝ) (hδ : 0 < δ) := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) (by fun_prop) (ml_sq h.fml) hδ
  have L5 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) (by fun_prop) (ml_sq h.zml) one_pos
  have L6 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (by fun_prop) (ml_sq h.nml) one_pos
  have e3 : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.2 * ω.2 ∂(ν.prod g1) = 0 := h.f_n
  have e4 : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.2 ^ 2 ∂(ν.prod g1) = ∫ q, q.2 ^ 2 ∂ν := h.f_sq
  have e6 : ∫ ω : (ℝ × ℝ) × ℝ, ω.2 ^ 2 ∂(ν.prod g1) = 1 := by
    have := integral_map (μ := ν.prod g1) h.snd_mp.measurable.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [h.snd_mp.map_eq, g1_sq] at this; exact this.symm
  simp only [e3, sub_zero] at L3
  simp only [e4] at L4
  simp only [e6] at L6
  have sr : √r ^ 2 = r := Real.sq_sqrt hr.le
  set s := √(1 - c ^ 2) with hs
  set A := ∫ ω, max 0 (dfc κ c l ω) ^ 2 ∂(ν.prod g1)
  set B := ∫ ω, ω.1.2 * max 0 (dfc κ c l ω) ∂(ν.prod g1)
  set a := ∫ q, q.2 ^ 2 ∂ν
  set Z := ∫ ω : (ℝ × ℝ) × ℝ, ω.1.1 ^ 2 ∂(ν.prod g1)
  have A0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have Z0 : 0 ≤ Z := integral_nonneg fun _ => sq_nonneg _
  have s2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hl' : s ^ 2 * √r ^ 2 + l ^ 2 * a < A := by rw [s2, sr]; exact hl
  have V0 := lim_pos a0 cs hl'
  set V := A + l * B - s * (√(A - B ^ 2 / a) * √r) with hV
  -- closeness of the averages
  have eΦ : Phi s l (A, B, 0, a, √r) = V := by simp only [Phi, hV]; ring
  obtain ⟨δ', δ0', hδ'⟩ := Metric.eventually_nhds_iff.mp ((Phi_cont s l a0.ne').eventually (lt_mem_nhds (show V / 2 < Phi s l (A, B, 0, a, √r) by rw [eΦ]; linarith)))
  set δ := min (δ' / 2) 1 with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ < δ' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have δ2 : δ ≤ 1 := min_le_right _ _
  set q := √(A + 1) with hq
  have q0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  set η := V / (6 * q) with hη
  have η0 : 0 < η := by positivity
  -- the neighbourhood of `c`
  have cs' : Tendsto (fun c' : ℝ => |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + (√r + 1))) (𝓝 c) (𝓝 0) := by
    have : Continuous fun c' : ℝ => |√(1 - c ^ 2) - √(1 - c' ^ 2)| * (√2 + (√r + 1)) := by fun_prop
    simpa using this.tendsto c
  obtain ⟨δ3, δ30, hδ3⟩ := Metric.eventually_nhds_iff.mp (cs'.eventually (gt_mem_nhds η0))
  set w := √(Z + 1)
  have w0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
  refine ⟨η, η0, min δ3 (η / w), by positivity, ?_⟩
  have mpx (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1))).map Prod.fst = Measure.pi fun _ : Fin k.2 => ν.prod g1 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin k.2 => ν.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have mpy (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1))).map Prod.snd = stdGaussian (Ed k.1) := (measurePreserving_snd (μ := Measure.pi fun _ : Fin k.2 => ν.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have F1 := (Sm.comp (L1 δ δ0) (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F2 := (Sm.comp (L2 δ δ0) (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F3 := (Sm.comp (L3 δ δ0) (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F4 := (Sm.comp (L4 δ δ0) (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F5 := (Sm.comp L5 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F6 := (Sm.comp L6 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F7 := (nmh hr δ0).map (fun k => measurable_snd) mpy
  refine (((((F1.union F2).union F3).union F4).union F5).union F6 |>.union F7).mono ?_
  filter_upwards [Rg.pos (l := r)] with k k0 x hx
  by_contra hn
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩ := hn
  have n1 : |avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x.1 - A| ≤ δ := not_lt.mp n1
  have n2 : |avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x.1 - B| ≤ δ := not_lt.mp n2
  have n3 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x.1| ≤ δ := not_lt.mp n3
  have n4 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x.1 - a| ≤ δ := not_lt.mp n4
  have n5 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.1 ^ 2) x.1 - Z| ≤ 1 := not_lt.mp n5
  have n6 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) x.1 - 1| ≤ 1 := not_lt.mp n6
  have n7 : |‖x.2‖ / √(k.2:ℝ) - √r| ≤ δ := not_lt.mp n7
  obtain ⟨c', hc', hy⟩ := hx
  have kn : 0 < k.2 := by exact_mod_cast k0
  have v1 : V / 2 < Phi s l (avr (fun ω => max 0 (dfc κ c l ω) ^ 2) x.1, avr (fun ω => ω.1.2 * max 0 (dfc κ c l ω)) x.1, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x.1, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x.1, ‖x.2‖ / √(k.2:ℝ)) := by
    refine hδ' ?_
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero]
    exact ⟨n1.trans_lt δ1, n2.trans_lt δ1, n3.trans_lt δ1, n4.trans_lt δ1, n7.trans_lt δ1⟩
  obtain ⟨y, hyT, v4⟩ := wit_y kn A0 x.1 v1 (by linarith [(abs_le.mp n1).2])
  have v5 := wit_c (κ := κ) (c := c) (c' := c') (R := √r + 1) kn x.1 η0 Z0 (norm_nonneg x.2) (by linarith [(abs_le.mp n5).2]) (by linarith [(abs_le.mp n6).2]) (by linarith [(abs_le.mp n7).2])
    (hc'.trans_le (min_le_right _ _)) (hδ3 (by rw [dist_comm, Real.dist_eq]; exact hc'.trans_le (min_le_left _ _))) hyT
  have := hy y hyT
  have e : V / 2 / q = 3 * η := by rw [hη]; field_simp; norm_num
  rw [e] at v4
  linarith
end Sc
end Full
