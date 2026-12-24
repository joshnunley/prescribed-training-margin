import Full.Fc2
/-! **Conditional gradient steps** in a Hilbert space, and the space of transforms with the distance `Δ` of the paper. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section FW
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Type} [Fintype K]

/-- One step reduces the gap by the factor `1 - η`, up to `4 η²`. -/
theorem fw_step {φ : K → H} {z x : H} {κ : K} {η : ℝ} (h1 : ∀ k, ‖φ k‖ ≤ 1) (hx : ‖x‖ ≤ 1) (e0 : 0 ≤ η) (opt : ∀ k, ⟪x - z, φ κ⟫ ≤ ⟪x - z, φ k⟫) {w : K → ℝ} (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) :
    ‖(1 - η) • x + η • φ κ - z‖ ^ 2 - ‖∑ k, w k • φ k - z‖ ^ 2 ≤ (1 - η) * (‖x - z‖ ^ 2 - ‖∑ k, w k • φ k - z‖ ^ 2) + 4 * η ^ 2 := by
  set p := ∑ k, w k • φ k with hp
  have e1 : (1 - η) • x + η • φ κ - z = (x - z) + η • (φ κ - x) := by module
  have e2 : p - z = (x - z) + (p - x) := by abel
  have a1 : ⟪x - z, φ κ⟫ ≤ ⟪x - z, p⟫ := by
    rw [hp, inner_sum]
    calc ⟪x - z, φ κ⟫ = ∑ k, w k * ⟪x - z, φ κ⟫ := by rw [← Finset.sum_mul, w1, one_mul]
      _ ≤ ∑ k, ⟪x - z, w k • φ k⟫ := Finset.sum_le_sum fun k _ => by rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (opt k) (w0 k)
  have a2 : ‖φ κ - x‖ ^ 2 ≤ 4 := by
    have := (norm_sub_le (φ κ) x).trans (add_le_add (h1 κ) hx)
    nlinarith [norm_nonneg (φ κ - x)]
  have b1 := norm_add_sq_real (x - z) (η • (φ κ - x))
  have b2 := norm_add_sq_real (x - z) (p - x)
  rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_sub_right] at b1
  rw [inner_sub_right] at b2
  rw [e1, b1, e2, b2]
  nlinarith [mul_le_mul_of_nonneg_left a1 e0, mul_le_mul_of_nonneg_left a2 (sq_nonneg η), mul_nonneg e0 (sq_nonneg ‖p - x‖)]

/-- **The gap after `j + 1` steps** of size `2 / (j + 2)`. -/
theorem fw_gap {φ : K → H} {z : H} {x : ℕ → H} {κ : ℕ → K} (h1 : ∀ k, ‖φ k‖ ≤ 1) (h0 : ‖x 0‖ ≤ 1) (hs : ∀ j, x (j + 1) = (1 - 2 / ((j:ℝ) + 2)) • x j + (2 / ((j:ℝ) + 2)) • φ (κ j))
    (opt : ∀ j k, ⟪x j - z, φ (κ j)⟫ ≤ ⟪x j - z, φ k⟫) {w : K → ℝ} (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (j : ℕ) :
    ‖x (j + 1) - z‖ ^ 2 ≤ ‖∑ k, w k • φ k - z‖ ^ 2 + 16 / ((j:ℝ) + 3) := by
  have nx (j : ℕ) : ‖x j‖ ≤ 1 := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have p : (0:ℝ) ≤ 2 / ((j:ℝ) + 2) := by positivity
      have p' : 2 / ((j:ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg p, Real.norm_of_nonneg (sub_nonneg.mpr p')]
      nlinarith [mul_le_mul_of_nonneg_left (h1 (κ j)) p, mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p')]
  rw [← sub_le_iff_le_add']
  have st (j : ℕ) := fw_step (z := z) h1 (nx j) (show (0:ℝ) ≤ 2 / ((j:ℝ) + 2) by positivity) (opt j) w0 w1
  simp only [← hs] at st
  induction j with
  | zero =>
    refine (st 0).trans ?_
    norm_num
  | succ j ih =>
    refine (st (j + 1)).trans ?_
    have j0 := Nat.cast_nonneg (α := ℝ) j
    have p' : 0 ≤ 1 - 2 / (((j + 1 : ℕ):ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; push_cast; linarith
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih p') _).trans ?_
    push_cast
    rw [← sub_nonneg]
    have e : 16 / ((j:ℝ) + 1 + 3) - ((1 - 2 / ((j:ℝ) + 1 + 2)) * (16 / ((j:ℝ) + 3)) + 4 * (2 / ((j:ℝ) + 1 + 2)) ^ 2) = 16 / (((j:ℝ) + 4) * ((j:ℝ) + 3) ^ 2) := by
      field_simp; ring
    rw [e]; positivity
end FW

/-- The weight of the distance: a normal law of variance one half, with density proportional to `exp (- t²)`. -/
def muh : Measure ℝ := gaussianReal 0 2⁻¹
instance : IsProbabilityMeasure muh := by unfold muh; infer_instance

/-- A square integrable function as an element of the Hilbert space. -/
def Lf (F : ℝ → ℂ) : Lp ℂ 2 muh := by classical exact if h : MemLp F 2 muh then h.toLp F else 0

theorem Lf_eq {F : ℝ → ℂ} (h : MemLp F 2 muh) : Lf F = h.toLp F := dif_pos h
theorem Lf_add {F G : ℝ → ℂ} (h : MemLp F 2 muh) (h' : MemLp G 2 muh) : Lf (fun t => F t + G t) = Lf F + Lf G := by
  have k : MemLp (fun t => F t + G t) 2 muh := h.add h'
  rw [Lf_eq h, Lf_eq h', Lf_eq k]; rfl
theorem Lf_smul (c : ℝ) {F : ℝ → ℂ} (h : MemLp F 2 muh) : Lf (fun t => c • F t) = c • Lf F := by
  have k : MemLp (fun t => c • F t) 2 muh := h.const_smul c
  rw [Lf_eq h, Lf_eq k]; rfl
theorem Lf_sum {κ : Type} (s : Finset κ) (c : κ → ℝ) {F : κ → ℝ → ℂ} (h : ∀ k, MemLp (F k) 2 muh) : Lf (fun t => ∑ k ∈ s, c k • F k t) = ∑ k ∈ s, c k • Lf (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Lf_eq MemLp.zero']; exact MemLp.toLp_zero _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have k1 : MemLp (fun t => c a • F a t) 2 muh := (h a).const_smul (c a)
    have k2 (k : κ) (_ : k ∈ s) : MemLp (fun t => c k • F k t) 2 muh := (h k).const_smul (c k)
    rw [Lf_add k1 (memLp_finsetSum _ k2), Lf_smul _ (h a), ih]

theorem Lf_inner {F G : ℝ → ℂ} (h : MemLp F 2 muh) (h' : MemLp G 2 muh) : ⟪Lf F, Lf G⟫ = ∫ t, ⟪F t, G t⟫ ∂muh := by
  rw [Lf_eq h, Lf_eq h', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, h'.coeFn_toLp] with t h1 h2
  rw [h1, h2]

theorem Lf_dist {F G : ℝ → ℂ} (h : MemLp F 2 muh) (h' : MemLp G 2 muh) : ‖Lf F - Lf G‖ ^ 2 = ∫ t, ‖F t - G t‖ ^ 2 ∂muh := by
  have k : MemLp (fun t => F t - G t) 2 muh := h.sub h'
  have e : Lf F - Lf G = Lf fun t => F t - G t := by rw [Lf_eq h, Lf_eq h', Lf_eq k]; rfl
  rw [e, ← real_inner_self_eq_norm_sq, Lf_inner k k]
  exact integral_congr_ae (Eventually.of_forall fun t => real_inner_self_eq_norm_sq _)

/-- Integrals against the weight. -/
theorem muh_int (F : ℝ → ℝ) : ∫ t, F t ∂muh = (√Real.pi)⁻¹ * ∫ t, Real.exp (-t ^ 2) * F t := by
  rw [muh, integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat, sub_zero]
  rw [show 2 * Real.pi * 2⁻¹ = Real.pi by ring, show (2:ℝ) * 2⁻¹ = 1 by norm_num, div_one, mul_assoc]

/-- The kernel: a multiple of the normal density with variance `s`. -/
def kgu (s u : ℝ) : ℝ := √(2 / s) * gex s u

theorem dph_inner {a b v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') : ∫ t, ⟪gwt v t • eit a t, gwt v' t • eit b t⟫ ∂muh = kgu (v + v' + 2) (a - b) := by
  have p : 0 < v + v' + 2 := by linarith
  have e (t : ℝ) : Real.exp (-t ^ 2) * ⟪gwt v t • eit a t, gwt v' t • eit b t⟫ = Real.exp (-((v + v' + 2) * t ^ 2) / 2) * Real.cos (t * (a - b)) := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    have h := inner_ejt 0 b a t
    have h' : ejt 0 a t = eit a t := by rw [ejt]; simp
    rw [h'] at h
    rw [h, gwt, gwt, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [muh_int]
  simp only [e]
  rw [hk0 p, kgu, ← mul_assoc]
  congr 1
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  have := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
end Full
