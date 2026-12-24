import Full.Val3
/-! The value of the determinant for one good list of marks. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The limiting value of the determinant. -/
def Vl (τ : Measure ℝ) (l : ℝ) : ℝ := l * Real.log l + ∫ x, x ∂τ - ∫ x, Real.log (1 + x) ∂τ

/-- Dimension term. -/
theorem dim_term {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) : ∀ᶠ k in Rg l, -((k.1 : ℝ) * Real.log (k.2 / k.1)) - k.1 ≤ (l * Real.log l - l + ε) * k.2 := by
  have c1 : ContinuousAt (fun r : ℝ => r * Real.log r - r) l := by
    have := Real.continuousAt_log hl.ne'
    fun_prop
  have h := (c1.tendsto.comp Rg.ratio).eventually (eventually_lt_nhds (show l * Real.log l - l < l * Real.log l - l + ε by linarith))
  filter_upwards [h, Rg.pos, (Rg.dim hl).eventually_gt_atTop 0] with k h1 h2 h3
  simp only [Function.comp] at h1
  have e : -((k.1 : ℝ) * Real.log (k.2 / k.1)) - k.1 = ((k.1 : ℝ) / k.2 * Real.log (k.1 / k.2) - k.1 / k.2) * k.2 := by
    rw [show (k.2 : ℝ) / k.1 = ((k.1 : ℝ) / k.2)⁻¹ by rw [inv_div], Real.log_inv]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h1.le h2.le

/-- Constants for the exclusion of a negative eigenvalue. -/
theorem num_st {L l m1 c b ρ η K T C0 C2 n d Sm Lg θ1 : ℝ} (n0 : 0 < n) (b0 : 0 < b) (hL : L = l + m1) (hC2 : C2 = K + 2 * K ^ 2 + 2 * (T * C0) + 2 * l) (hρ : ρ = b * c / 16)
    (b3 : b * C2 ≤ c / 16) (u1 : d ≤ 2 * l * n) (u2 : d ≤ (l + c / 16) * n) (s4 : |Sm - n * m1| ≤ θ1 * n) (t3 : θ1 ≤ c / 16) (η2 : η ≤ ρ / 2) (u7 : Lg + 1 ≤ ρ / 2 * n) :
    ρ * n < -(η * n) + b / 2 * (n * (L + c / 2) - d - Sm) - b ^ 2 * (n * (K + 2 * K ^ 2) + 2 * (T * (C0 * n)) + d) - Lg := by
  have s4' := (abs_le.mp s4).2
  have t3' := mul_le_mul_of_nonneg_right t3 n0.le
  have η2' := mul_le_mul_of_nonneg_right η2 n0.le
  have h1 : n * (3 * c / 8) ≤ n * (L + c / 2) - d - Sm := by rw [hL]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b / 2)
  have h3 : n * (K + 2 * K ^ 2) + 2 * (T * (C0 * n)) + d ≤ C2 * n := by rw [hC2]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
  have h5 : b ^ 2 * (C2 * n) ≤ b * (c / 16) * n := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 b0.le) n0.le
    calc _ = b * (b * C2) * n := by ring
      _ ≤ _ := this
  have h6 : b / 2 * (n * (3 * c / 8)) = 3 * ρ * n := by rw [hρ]; ring
  have h7 : b * (c / 16) * n = ρ * n := by rw [hρ]; ring
  linarith

/-- The numerical form of the upper bound. -/
theorem num_ub {L l m1 ml c ε η T C0 C1 n d D S1 θ1 δ l2 : ℝ} (hε : 0 < ε) (n0 : 0 < n) (hL : L = l + m1) (c1 : c ≤ 1) (hC1 : C1 = 2 * l + (|L| + 2) + T * C0) (d0 : 0 ≤ δ) (d2 : δ * C1 ≤ ε / 16)
    (u1 : d ≤ 2 * l * n) (u3 : D ≤ (l * Real.log l - l + ε / 16) * n) (s5 : |S1 - n * ml| ≤ θ1 * n) (t2 : θ1 ≤ ε / 16) (η1 : η ≤ ε / 16) (u6 : 2 * l2 ≤ ε / 16 * n) :
    D + n * L + 2 * n * c + 2 * (η * n - S1 / 2) + 2 * l2 + δ * (d + n * (|L| + 2 * c) + T * (C0 * n)) ≤ (l * Real.log l + m1 - ml + 2 * c + ε / 2) * n := by
  have s5' := (abs_le.mp s5).1
  have t2' := mul_le_mul_of_nonneg_right t2 n0.le
  have η1' := mul_le_mul_of_nonneg_right η1 n0.le
  have h1 : δ * (d + n * (|L| + 2 * c) + T * (C0 * n)) ≤ ε / 16 * n := by
    have : d + n * (|L| + 2 * c) + T * (C0 * n) ≤ C1 * n := by
      have := mul_le_mul_of_nonneg_right c1 n0.le
      rw [hC1]; linarith
    calc _ ≤ δ * (C1 * n) := mul_le_mul_of_nonneg_left this d0
      _ = δ * C1 * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right d2 n0.le
  have e1 : (l * Real.log l + m1 - ml + 2 * c + ε / 2) * n = (l * Real.log l - l + ε / 16) * n + n * L + 2 * n * c - n * ml + 7 * (ε / 16 * n) := by rw [hL]; ring
  have e2 : 0 < ε / 16 * n := by positivity
  rw [e1]
  linarith

/-- The cost of the coupling. -/
theorem num_loss {c T l C0 n d Lb : ℝ} (n0 : 0 < n) (c0 : 0 < c) (T0 : 0 ≤ T) (hC : 0 ≤ C0) (n1 : 1 ≤ n) (u1 : d ≤ 2 * l * n) (h : Lb ≤ n) :
    (2 * c)⁻¹ * (n⁻¹ * (T * (√n / 2 * (3 * Lb + 1) + (d * (C0 * n) + n * d) / √n))) ≤ (2 * c)⁻¹ * (T * (2 + 2 * l * (C0 + 1))) * √n := by
  have sn := Real.sqrt_pos.mpr n0
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ T0
  rw [inv_mul_le_iff₀ n0]
  have a1 : √n / 2 * (3 * Lb + 1) ≤ √n / 2 * (4 * n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : (d * (C0 * n) + n * d) / √n ≤ 2 * l * (C0 + 1) * (n * √n) := by
    rw [div_le_iff₀ sn]
    have : 2 * l * (C0 + 1) * (n * √n) * √n = 2 * l * n * ((C0 + 1) * n) := by
      have := Real.mul_self_sqrt n0.le
      linear_combination (2 * l * (C0 + 1) * n) * this
    rw [this]
    have := mul_le_mul_of_nonneg_right u1 (by positivity : 0 ≤ (C0 + 1) * n)
    linarith
  linarith

theorem num_o3 {l C0 ω g : ℝ} {n d : ℕ} (hg : 1 ≤ g) (ω3 : ω ≤ 1) (hC0 : C0 = 16 * (Real.log g + 2 * l * Real.log 2 + 1)) (u1 : (d : ℝ) ≤ 2 * l * n) :
    g ^ n * 2 ^ d * Real.exp (-(C0 * n / 16)) ≤ Real.exp (-(ω * n)) := by
  have g0 : 0 < g := zero_lt_one.trans_le hg
  have e1 : g ^ n = Real.exp (n * Real.log g) := by rw [Real.exp_nat_mul, Real.exp_log g0]
  have e2 : (2:ℝ) ^ d = Real.exp (d * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_right u1 (Real.log_pos one_lt_two).le
  have h2 := mul_le_mul_of_nonneg_right ω3 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [hC0]; linarith

theorem num_o4 {q ω n : ℝ} (hq : 0 ≤ q) (h : Real.log ((2 * q + 2) * (4 * Real.exp 1)) ≤ ω / 2 * n) :
    (2 * q + 2) * Real.exp (-(ω * n)) ≤ 1 / 4 * Real.exp (-(4 * (ω / 8 * n) + 1)) := by
  have h1 := (Real.log_le_iff_le_exp (by positivity)).mp h
  have e1 : 1 / 4 * Real.exp (-(4 * (ω / 8 * n) + 1)) = Real.exp (ω / 2 * n) * Real.exp (-(ω * n)) / (4 * Real.exp 1) := by
    rw [← Real.exp_add, show -(4 * (ω / 8 * n) + 1) = (ω / 2 * n + -(ω * n)) - 1 by ring, Real.exp_sub]; field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  calc _ = (2 * q + 2) * (4 * Real.exp 1) * Real.exp (-(ω * n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem num_beta {ω n : ℝ} (n0 : 0 < n) (ω0 : 0 < ω) (ω3 : ω ≤ 1) (h : Real.log 4 + 1 ≤ 1 / 2 * n) :
    1 / 4 * Real.exp (-(4 * (ω / 8 * n) + 1)) ≤ 1 ∧ -Real.log (1 / 4 * Real.exp (-(4 * (ω / 8 * n) + 1))) ≤ n := by
  constructor
  · have h1 : 0 < ω / 8 * n := by positivity
    have : Real.exp (-(4 * (ω / 8 * n) + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
    have := mul_le_mul_of_nonneg_right ω3 n0.le
    linarith

theorem num_root {l ε Q : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, Q * √k.2 ≤ ε / 2 * k.2 := by
  filter_upwards [(Rg.rows.const_mul_atTop (by positivity : 0 < (ε / 2) ^ 2)).eventually_ge_atTop (Q ^ 2), Rg.pos] with k h1 h2
  have s0 := Real.sqrt_pos.mpr h2
  have s1 := Real.sq_sqrt h2.le
  have h3 : Q ≤ ε / 2 * √k.2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, s1]; exact h1
  calc Q * √k.2 ≤ ε / 2 * √k.2 * √k.2 := mul_le_mul_of_nonneg_right h3 s0.le
    _ = ε / 2 * k.2 := by rw [mul_assoc, ← sq, s1]

/-- Integrability of the marks. -/
theorem mk_int {τ : Measure ℝ} [IsProbabilityMeasure τ] {a K : ℝ} (a0 : 0 < a) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K) :
    (∀ᵐ x ∂τ, |Real.log (1 + x)| ≤ |Real.log a| + K) ∧ Integrable (fun x : ℝ => x) τ ∧ Integrable (fun x : ℝ => x ^ 2) τ ∧ Integrable (fun x : ℝ => Real.log (1 + x)) τ ∧
      (∀ᵐ x ∂τ, -1 < x) := by
  have mlog : Measurable fun x : ℝ => Real.log (1 + x) := by fun_prop
  have blog : ∀ᵐ x ∂τ, |Real.log (1 + x)| ≤ |Real.log a| + K := hr.mono fun x hx => by
    have h1 := Real.log_le_log a0 hx.1
    have h2 := Real.log_le_sub_one_of_pos (a0.trans_le hx.1)
    have h3 := (abs_le.mp hx.2).2
    have h4 := neg_abs_le (Real.log a)
    rw [abs_le]; constructor <;> linarith [abs_nonneg (Real.log a), (abs_nonneg _).trans hx.2]
  exact ⟨blog, Integrable.of_bound (by fun_prop) K (hr.mono fun x hx => hx.2), Integrable.of_bound (by fun_prop) (K ^ 2) (hr.mono fun x hx => by
    rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2), Integrable.of_bound mlog.aestronglyMeasurable _ blog, hr.mono fun x hx => by linarith [hx.1]⟩

/-- The test functions together with the mark and its logarithm. -/
def ext {ι : Type} (f : ι → ℝ → ℝ) : ι ⊕ Bool → ℝ → ℝ := Sum.elim f fun z => bif z then (fun x => x) else fun x => Real.log (1 + x)

theorem ext_ok {τ : Measure ℝ} {a K : ℝ} (hK : 0 < K) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K) (hl : ∀ᵐ x ∂τ, |Real.log (1 + x)| ≤ |Real.log a| + K) {ι : Type}
    {f : ι → ℝ → ℝ} (mf : ∀ j, Measurable (f j)) {B : ℝ} (hf : ∀ j, ∀ᵐ x ∂τ, |f j x| ≤ B) :
    (∀ j, Measurable (ext f j)) ∧ ∀ j, ∀ᵐ x ∂τ, |ext f j x| ≤ |B| + K + |Real.log a| + 1 := by
  have h1 := abs_nonneg B
  have h2 := abs_nonneg (Real.log a)
  refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases j with j | z
  · exact mf j
  · cases z
    · exact (by fun_prop : Measurable fun x : ℝ => Real.log (1 + x))
    · exact measurable_id
  · exact (hf j).mono fun x hx => by
      change |f j x| ≤ _
      linarith [le_abs_self B]
  · cases z
    · exact hl.mono fun x hx => by change |Real.log (1 + x)| ≤ _; linarith
    · exact hr.mono fun x hx => by change |x| ≤ _; linarith [hx.2]

/-- The selection in the form used below. -/
theorem pick_ext {n d : ℕ} [Nonempty (Fin d)] {τ : Measure ℝ} [IsProbabilityMeasure τ] (ch : Chan τ qh) {a K : ℝ} (a0 : 0 < a) (K0 : 0 < K) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K)
    (hl : ∀ᵐ x ∂τ, |Real.log (1 + x)| ≤ |Real.log a| + K) {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (mf : ∀ j, Measurable (f j)) {B : ℝ} (hf : ∀ j, ∀ᵐ x ∂τ, |f j x| ≤ B)
    {θ η b ρ C0 ω l : ℝ} (hθ : 0 < θ) (b0 : 0 < b) (b1 : b ≤ 1 / 2) (bK : b * K ≤ 1 / 2) (hη : 2 ≤ η * n) (n0 : (0:ℝ) < n) (ω0 : 0 < ω)
    (hA : At ch (sphU (Ed d)) n 0 ≤ ω / 8 * n) (u1 : (d : ℝ) ≤ 2 * l * n) (hC0 : C0 = 16 * (Real.log g4 + 2 * l * Real.log 2 + 1))
    (o1 : ω ≤ ρ) (o2 : ω ≤ θ ^ 2 / (2 * (|B| + K + |Real.log a| + 1) ^ 2)) (ω3 : ω ≤ 1)
    (o4 : Real.log ((2 * (Fintype.card (ι ⊕ Bool) : ℝ) + 2) * (4 * Real.exp 1)) ≤ ω / 2 * n) :
    ∃ s : Fin n → ℝ, (∀ i, a ≤ 1 + s i) ∧ (∀ i, |s i| ≤ K) ∧ (∀ j, |∑ i, f j (s i) - n * ∫ x, f j x ∂τ| ≤ θ * n) ∧
      |∑ i, s i - n * ∫ x, x ∂τ| ≤ θ * n ∧ |∑ i, Real.log (1 + s i) - n * ∫ x, Real.log (1 + x) ∂τ| ≤ θ * n ∧
      ∃ G : Set (Fin n → Ed d), MeasurableSet G ∧ ENNReal.ofReal (1 / 4 * Real.exp (-(4 * (ω / 8 * n) + 1))) ≤ (Measure.pi fun _ : Fin n => stdGaussian (Ed d)) G ∧
        ∀ x ∈ G, ‖rm x‖ ^ 2 ≤ C0 * n ∧ ENNReal.ofReal (Real.exp (-(η * n - (∑ i, Real.log (1 + s i)) / 2))) ≤ EV (fun i => tv (s i)) x ∧
          Wt b (fun i => tv (s i)) x ≤ ENNReal.ofReal (Real.exp (ρ * n)) := by
  obtain ⟨m, bd⟩ := ext_ok K0 hr hl mf hf
  obtain ⟨s, s1, s2, s3, G⟩ := pick (E := Ed d) (n := n) ch a0 hr m (by positivity : 0 < |B| + K + |Real.log a| + 1) bd hθ (κ := ω / 8 * n) (C0 := C0) (ρ := ρ) (η := η) (ω := ω)
    (by positivity) b0 b1 bK hη hA (mul_le_mul_of_nonneg_right o1 n0.le) (mul_le_mul_of_nonneg_right o2 n0.le)
    (by rw [ed_dim]; exact num_o3 g4_one ω3 hC0 u1) (num_o4 (Nat.cast_nonneg _) o4)
  exact ⟨s, s1, s2, fun j => s3 (Sum.inl j), s3 (Sum.inr true), s3 (Sum.inr false), G⟩

/-- **Value of the determinant** for one list of marks with prescribed averages. -/
theorem val_one {τ : Measure ℝ} [IsProbabilityMeasure τ] {a K l : ℝ} (a0 : 0 < a) (K0 : 0 < K) (hl : 0 < l) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K) (hm : ∫ x, x ^ 2 ∂τ ≤ l)
    {c ε : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (hε : 0 < ε) {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ} (mf : ∀ j, Measurable (f j)) {B : ℝ} (hf : ∀ j, ∀ᵐ x ∂τ, |f j x| ≤ B) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in Rg l, ∃ s : Fin k.2 → ℝ, (∀ i, a ≤ 1 + s i) ∧ (∀ i, |s i| ≤ K) ∧ (∀ j, |∑ i, f j (s i) - k.2 * ∫ x, f j x ∂τ| ≤ θ * k.2) ∧
      Fd (Ed k.1) c (l + ∫ x, x ∂τ) (fun i => tv (s i)) ≤ (Vl τ l + 2 * c + ε) * k.2 := by
  obtain ⟨blog, i1, i2, i3, hr1⟩ := mk_int a0 hr
  have ch := quad_chan hr1 i1 i3
  obtain ⟨L, hL⟩ : ∃ L, L = l + ∫ x, x ∂τ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = K / a := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have g40 : 0 ≤ Real.log g4 := Real.log_nonneg g4_one
  have l20 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 16 * (Real.log g4 + 2 * l * Real.log 2 + 1) := ⟨_, rfl⟩
  have C00 : 0 < C0 := by rw [hC0]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = K + 2 * K ^ 2 + 2 * (T * C0) + 2 * l := ⟨_, rfl⟩
  have C20 : 0 < C2 := by rw [hC2]; positivity
  obtain ⟨b, b0, b1, b2, b3⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ b * K ≤ 1 / 2 ∧ b * C2 ≤ c / 16 := by
    refine ⟨min (1 / 2) (min (1 / 2 / K) (c / 16 / C2)), by positivity, min_le_left _ _, ?_, ?_⟩
    · exact (le_div_iff₀ K0).mp ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀ C20).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = b * c / 16 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨η, η0, η1, η2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 16 ∧ η ≤ ρ / 2 := ⟨min (ε / 16) (ρ / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ1, t0, t1, t2, t3⟩ : ∃ θ1 : ℝ, 0 < θ1 ∧ θ1 ≤ θ ∧ θ1 ≤ ε / 16 ∧ θ1 ≤ c / 16 :=
    ⟨min θ (min (ε / 16) (c / 16)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = 2 * l + (|L| + 2) + T * C0 := ⟨_, rfl⟩
  have C10 : 0 < C1 := by rw [hC1]; positivity
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ * C1 ≤ ε / 16 := by
    refine ⟨min (1 / 2) (ε / 16 / C1), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    exact (le_div_iff₀ C10).mp (min_le_right _ _)
  have B0 : 0 < |B| + K + |Real.log a| + 1 := by positivity
  obtain ⟨ω, ω0, ω1, ω2, ω3⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ ρ ∧ ω ≤ θ1 ^ 2 / (2 * (|B| + K + |Real.log a| + 1) ^ 2) ∧ ω ≤ 1 :=
    ⟨min ρ (min (θ1 ^ 2 / (2 * (|B| + K + |Real.log a| + 1) ^ 2)) 1), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have big (z : ℝ) {q : ℝ} (hq : 0 < q) : ∀ᶠ k in Rg l, z ≤ q * k.2 := (Rg.rows.const_mul_atTop hq).eventually_ge_atTop z
  have bigd (z : ℝ) {q : ℝ} (hq : 0 < q) : ∀ᶠ k in Rg l, z ≤ q * k.1 := ((Rg.dim hl).const_mul_atTop hq).eventually_ge_atTop z
  have e3 : ∀ᶠ k in Rg l, (k.1 : ℝ) / k.2 < l + c / 16 := Rg.ratio.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [Rg.pos, big 1 one_pos, Rg.up hl, e3, dim_term hl (by positivity : 0 < ε / 16), quad_ent hl ch hr1 i2 hm (by positivity : 0 < ω / 8), big 2 η0,
    big (2 * Real.log 2) (by positivity : 0 < ε / 16), big (Real.log (32 / b ^ 2) + 1) (by positivity : 0 < ρ / 2), bigd (2 * v4) (by positivity : 0 < (b ^ 2) ^ 2),
    bigd (2 * v4) (by positivity : 0 < δ ^ 2), big (Real.log ((2 * (Fintype.card (ι ⊕ Bool) : ℝ) + 2) * (4 * Real.exp 1))) (by positivity : 0 < ω / 2),
    big (Real.log 4 + 1) (by norm_num : (0:ℝ) < 1 / 2), num_root (l := l) (Q := (2 * c)⁻¹ * (T * (2 + 2 * l * (C0 + 1)))) hε, (Rg.dim hl).eventually_gt_atTop 0]
    with k n0 n1 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have hn : 0 < k.2 := by exact_mod_cast n0
  have hd : 0 < k.1 := by exact_mod_cast u13
  have : Nonempty (Fin k.1) := ⟨⟨0, hd⟩⟩
  have fr : ((Module.finrank ℝ (Ed k.1) : ℕ) : ℝ) = k.1 := by rw [ed_dim]
  have u2' : (k.1 : ℝ) ≤ (l + c / 16) * k.2 := ((div_lt_iff₀ n0).mp u2).le
  obtain ⟨s, s1, s2, s3, s4, s5, G, mG, G1, G2⟩ := pick_ext (n := k.2) (d := k.1) ch a0 K0 hr blog mf hf t0 (C0 := C0) (ρ := ρ) (η := η) b0 b1 b2 u5 n0 ω0 u4 u1 hC0 ω1 ω2 ω3 u10
  refine ⟨s, s1, s2, fun j => (s3 j).trans (mul_le_mul_of_nonneg_right t1 n0.le), ?_⟩
  rw [← hL]
  have ub : ∀ x ∈ G, Ph c (Om L (fun i => tv (s i)) x) ≤ (Vl τ l + 2 * c + ε / 2) * k.2 := fun x hx => by
    obtain ⟨g1, g2, g3⟩ := G2 x hx
    have h := det_ev (L := L) (c := c) hn c0 a0 s1 s2 g1 g2 g3 b0 b1 b2 (by rw [fr]; exact u8) d0 d1 (by rw [fr]; exact u9)
      (by rw [fr, ← hT]; exact num_st n0 b0 hL hC2 hρ b3 u1 u2' s4 t3 η2 u7)
    rw [fr, ← hT] at h
    exact h.trans (num_ub hε n0 hL c1 hC1 d0.le d2 u1 u3 s5 t2 η1 u6)
  obtain ⟨hβ1, lβ⟩ := num_beta n0 ω0 ω3 u11
  have h := cond_int (L := L) c0 (fun i => tv_abs a0 (s1 i) (s2 i)) (Real.sqrt_pos.mpr n0) (by positivity) hβ1 (hT ▸ T0.le) mG G1 (fun x hx => (G2 x hx).1) ub
  rw [fr, ← hT] at h
  have h2 := (num_loss (Lb := -Real.log (1 / 4 * Real.exp (-(4 * (ω / 8 * k.2) + 1)))) n0 c0 T0.le C00.le (by linarith) u1 lβ).trans u12
  linarith

end Full
