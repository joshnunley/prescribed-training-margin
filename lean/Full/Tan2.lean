import Full.Tan
/-! From the balance of the gradient to an equation for the posterior mean: the deterministic part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : Measure E} {n : ℕ}

theorem comb_le (x : Fin n → E) (u : Fin n → ℝ) (b : E) : |∑ i, u i * ⟪x i, b⟫| ≤ √(∑ i, u i ^ 2) * (‖rm x‖ * ‖b‖) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u fun i => ⟪x i, b⟫
  have h2 := rm_sum x b
  have h3 : (∑ i, u i * ⟪x i, b⟫) ^ 2 ≤ (√(∑ i, u i ^ 2) * (‖rm x‖ * ‖b‖)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  exact abs_le_of_sq_le_sq h3 (by positivity)

theorem norm_le_of_inner {z : E} {R : ℝ} (hR : 0 ≤ R) (h : ∀ b : E, ‖b‖ ≤ 1 → ⟪z, b⟫ ≤ R) : ‖z‖ ≤ R := by
  by_cases h0 : z = 0
  · rw [h0, norm_zero]; exact hR
  · have n0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have := h (‖z‖⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ n0, one_mul] at this
    exact this

/-- Covariances with the direction are small when two draws have a nearly constant overlap. -/
theorem cov_small (hσ : Sph σ) (q : ℝ) {k : E → ℝ} (mk : Measurable k) {B : ℝ} (hk : ∀ v, |k v| ≤ B) :
    Integrable (fun v => k v • (v - mn σ)) σ ∧ ‖∫ v, k v • (v - mn σ) ∂σ‖ ≤ 2 * B * √(dv σ q) := by
  have := hσ.prob
  have hb := hσ.ball
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hk 0)
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hb
  have i1 : Integrable (fun v => k v • (v - m)) σ := by
    have mm : Measurable fun v => k v • (v - m) := mk.smul (by fun_prop)
    refine Integrable.of_bound mm.aestronglyMeasurable (B * 2) (hσ.nm.mono fun v hv => ?_)
    rw [norm_smul]
    refine mul_le_mul (hk v) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) B0
    linarith
  refine ⟨i1, ?_⟩
  set z := ∫ v, k v • (v - m) ∂σ with hz
  have i2 : Integrable (fun p : E × E => ⟪k p.1 • (p.1 - m), k p.2 • (p.2 - m)⟫) (σ.prod σ) := by
    have mm : Measurable fun p : E × E => ⟪k p.1 • (p.1 - m), k p.2 • (p.2 - m)⟫ :=
      ((mk.comp measurable_fst).smul (by fun_prop : Measurable fun p : E × E => p.1 - m)).inner ((mk.comp measurable_snd).smul (by fun_prop : Measurable fun p : E × E => p.2 - m))
    refine Integrable.of_bound mm.aestronglyMeasurable ((B * 2) * (B * 2)) ?_
    have a1 : ∀ᵐ p ∂(σ.prod σ), ‖p.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hσ.nm
    have a2 : ∀ᵐ p ∂(σ.prod σ), ‖p.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hσ.nm
    filter_upwards [a1, a2] with p h1 h2
    have b (v : E) (hv : ‖v‖ = 1) : ‖k v • (v - m)‖ ≤ B * 2 := by
      rw [norm_smul]
      refine mul_le_mul (hk v) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) B0
      linarith
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (b _ h1) (b _ h2) (norm_nonneg _) (by positivity))
  have e1 : ‖z‖ ^ 2 = ∫ p : E × E, ⟪k p.1 • (p.1 - m), k p.2 • (p.2 - m)⟫ ∂(σ.prod σ) := by
    rw [integral_prod _ i2, ← real_inner_self_eq_norm_sq]
    have e2 (v : E) : ∫ v', ⟪k v • (v - m), k v' • (v' - m)⟫ ∂σ = ⟪z, k v • (v - m)⟫ := by
      rw [integral_inner i1, real_inner_comm]
    simp_rw [e2]
    rw [integral_inner i1]
  have hd := hb.dv_int q
  have hav := hb.mn_dv_avg q
  have h2 := hb.mn_dv q
  have i3 : Integrable (fun v => |⟪v, m⟫ - q|) σ := ((hb.id_int.inner_const _).sub (integrable_const _)).abs
  have i4 : Integrable (fun p : E × E => |⟪p.1, m⟫ - q|) (σ.prod σ) := i3.comp_fst σ
  have i5 : Integrable (fun p : E × E => |⟪p.2, m⟫ - q|) (σ.prod σ) := i3.comp_snd σ
  have h3 : ‖z‖ ^ 2 ≤ B ^ 2 * (4 * dv σ q) := by
    rw [e1]
    have pt (p : E × E) : ⟪k p.1 • (p.1 - m), k p.2 • (p.2 - m)⟫ ≤ B ^ 2 * (|⟪p.1, p.2⟫ - q| + |⟪p.1, m⟫ - q| + |⟪p.2, m⟫ - q| + |‖m‖ ^ 2 - q|) := by
      have e3 : ⟪k p.1 • (p.1 - m), k p.2 • (p.2 - m)⟫ = (k p.1 * k p.2) * ((⟪p.1, p.2⟫ - q) - (⟪p.1, m⟫ - q) - (⟪p.2, m⟫ - q) + (‖m‖ ^ 2 - q)) := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm m p.2]; ring
      rw [e3]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, show B ^ 2 = B * B from pow_two B]
      refine mul_le_mul (mul_le_mul (hk _) (hk _) (abs_nonneg _) B0) ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _)) le_rfl)) le_rfl)
    have i6 := (((hd.fun_add i4).fun_add i5).fun_add (integrable_const |‖m‖ ^ 2 - q|)).const_mul (B ^ 2)
    refine (integral_mono i2 i6 pt).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    rw [integral_add ((hd.fun_add i4).fun_add i5) (integrable_const _), integral_add (hd.fun_add i4) i5, integral_add hd i4]
    have e4 : ∫ p : E × E, |⟪p.1, m⟫ - q| ∂(σ.prod σ) = ∫ v, |⟪v, m⟫ - q| ∂σ := by
      have := integral_fun_fst (μ := σ) (ν := σ) fun v => |⟪v, m⟫ - q|
      simpa using this
    have e5 : ∫ p : E × E, |⟪p.2, m⟫ - q| ∂(σ.prod σ) = ∫ v, |⟪v, m⟫ - q| ∂σ := by
      have := integral_fun_snd (μ := σ) (ν := σ) fun v => |⟪v, m⟫ - q|
      simpa using this
    rw [e4, e5]
    have e6 : ∫ p : E × E, |⟪p.1, p.2⟫ - q| ∂(σ.prod σ) = dv σ q := rfl
    rw [e6]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (dv_nonneg _ _)]
  linarith

/-- **Deterministic form of the equation for the posterior mean.** -/
theorem tan_det (hσ : Sph σ) {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1) (hn : 0 < n) (x : Fin n → E) (y : E) {k : Fin n → E → ℝ} (mk : ∀ i, Measurable (k i)) {B : ℝ} (hk : ∀ i v, |k i v| ≤ B)
    (bal : ∫ v, (⟪v, mn σ⟫ • (∑ i, k i v • x i + y) - ⟪∑ i, k i v • x i + y, mn σ⟫ • v) ∂σ = 0) (K : Fin n → ℝ) (κ : ℝ) :
    ‖(p / n) • ∑ i, K i • x i - κ • mn σ‖ ≤ 2 * (‖rm x‖ / √n) * √((∑ i, (∫ v, k i v ∂σ - K i) ^ 2) / n) + B * (‖rm x‖ / √n) * dv σ p + 2 * ‖y‖ / n +
      2 * (B * (‖rm x‖ / √n)) * √(dv σ p) + |(∑ i, K i * ⟪x i, mn σ⟫) / n - κ| := by
  have := hσ.prob
  have hb := hσ.ball
  set m := mn σ with hm
  have m1 : ‖m‖ ≤ 1 := mn_norm hb
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hk ⟨0, hn⟩ 0)
  set q := ‖rm x‖ / √n with hq
  have q0 : 0 ≤ q := by positivity
  have d0 := dv_nonneg σ p
  have rq : ‖rm x‖ = q * √n := by rw [hq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr n0).ne']
  -- averages of the scores in a fixed direction
  set g : E → E → ℝ := fun b v => (∑ i, k i v * ⟪x i, b⟫) / n with hg
  have mg (b : E) : Measurable (g b) := (Finset.measurable_fun_sum _ fun i _ => (mk i).mul_const _).div_const _
  have avgb (u : Fin n → ℝ) (b : E) (hb1 : ‖b‖ ≤ 1) : |(∑ i, u i * ⟪x i, b⟫) / n| ≤ q * √((∑ i, u i ^ 2) / n) := by
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
    refine (comb_le x u b).trans ?_
    rw [Real.sqrt_div (Finset.sum_nonneg fun i _ => sq_nonneg _), rq]
    have e : q * (√(∑ i, u i ^ 2) / √n) * n = √(∑ i, u i ^ 2) * (q * √n) := by
      have := Real.mul_self_sqrt n0.le
      have s0 := (Real.sqrt_pos.mpr n0).ne'
      field_simp
      rw [Real.sq_sqrt n0.le]
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hb1) (Real.sqrt_nonneg _)
  have gb (b : E) (hb1 : ‖b‖ ≤ 1) (v : E) : |g b v| ≤ B * q := by
    refine (avgb (fun i => k i v) b hb1).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ q0
    refine Real.sqrt_le_iff.mpr ⟨B0, ?_⟩
    rw [div_le_iff₀ n0]
    refine (Finset.sum_le_sum fun i _ => (sq_abs (k i v)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hk i v) 2)).trans (le_of_eq ?_)
    simp; ring
  have ig (b : E) (hb1 : ‖b‖ ≤ 1) : Integrable (g b) σ := Integrable.of_bound (mg b).aestronglyMeasurable (B * q) (Eventually.of_forall fun v => gb b hb1 v)
  have ik (i) : Integrable (k i) σ := Integrable.of_bound (mk i).aestronglyMeasurable B (Eventually.of_forall fun v => hk i v)
  have eg (b : E) : ∫ v, g b v ∂σ = (∑ i, (∫ v, k i v ∂σ) * ⟪x i, b⟫) / n := by
    simp only [hg]
    rw [integral_div, integral_finsetSum _ fun i _ => (ik i).mul_const _]
    simp_rw [integral_mul_const]
  have iv (b : E) : Integrable (fun v => ⟪v, b⟫) σ := hb.id_int.inner_const b
  have ev (b : E) : ∫ v, ⟪v, b⟫ ∂σ = ⟪m, b⟫ := by
    simp_rw [real_inner_comm b]
    exact mn_inner hb b
  have igv (b b' : E) (h1 : ‖b‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) : Integrable (fun v => ⟪v, b'⟫ * g b v) σ := by
    refine Integrable.of_bound ((by fun_prop : Measurable fun v : E => ⟪v, b'⟫).mul (mg b)).aestronglyMeasurable (1 * (B * q)) (hσ.nm.mono fun v hv => ?_)
    rw [norm_mul]
    refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) (gb b h1 v) (norm_nonneg _) zero_le_one
    rw [hv, one_mul]; exact h2
  set D := (∑ i, (∫ v, k i v ∂σ - K i) ^ 2) / n with hD
  obtain ⟨iz, zz⟩ := cov_small hσ p (mg m) (gb m m1)
  set z := ∫ v, g m v • (v - m) ∂σ with hz
  refine norm_le_of_inner (by positivity) fun b hb1 => ?_
  -- the balance equation in direction `b`
  have bal' : ∫ v, ⟪v, m⟫ * g b v ∂σ + ‖m‖ ^ 2 * ⟪y, b⟫ / n - (⟪z, b⟫ + (∫ v, g m v ∂σ) * ⟪m, b⟫) - ⟪y, m⟫ * ⟪m, b⟫ / n = 0 := by
    have e0 : ∫ v, ⟪⟪v, m⟫ • (∑ i, k i v • x i + y) - ⟪∑ i, k i v • x i + y, m⟫ • v, b⟫ ∂σ = 0 := by
      have ii : Integrable (fun v => ⟪v, m⟫ • (∑ i, k i v • x i + y) - ⟪∑ i, k i v • x i + y, m⟫ • v) σ := by
        have mG : Measurable fun v => ∑ i, k i v • x i + y := (Finset.measurable_fun_sum _ fun i _ => (mk i).smul_const _).add_const _
        have mm : Measurable fun v => ⟪v, m⟫ • (∑ i, k i v • x i + y) - ⟪∑ i, k i v • x i + y, m⟫ • v :=
          ((by fun_prop : Measurable fun v : E => ⟪v, m⟫).smul mG).sub ((mG.inner measurable_const).smul measurable_id)
        set R := ∑ i, B * ‖x i‖ + ‖y‖ with hR
        have bG (v : E) : ‖∑ i, k i v • x i + y‖ ≤ R := (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hk i v) (norm_nonneg _))) le_rfl)
        have R0 : 0 ≤ R := (norm_nonneg _).trans (bG 0)
        refine Integrable.of_bound mm.aestronglyMeasurable (1 * R + R * 1) (hσ.nm.mono fun v hv => (norm_sub_le _ _).trans (add_le_add ?_ ?_))
        · rw [norm_smul]
          refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) (bG v) (norm_nonneg _) zero_le_one
          rw [hv, one_mul]; exact m1
        · rw [norm_smul, hv]
          refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) zero_le_one
          exact mul_le_of_le_one_right (norm_nonneg _) m1 |>.trans (bG v)
      have := integral_inner (𝕜 := ℝ) ii b
      simp_rw [real_inner_comm _ b] at this
      rw [this, bal, inner_zero_left]
    have e1 (v : E) : ⟪⟪v, m⟫ • (∑ i, k i v • x i + y) - ⟪∑ i, k i v • x i + y, m⟫ • v, b⟫ =
        n * (⟪v, m⟫ * g b v + ⟪v, m⟫ * (⟪y, b⟫ / n) - (⟪g m v • (v - m), b⟫ + g m v * ⟪m, b⟫) - ⟪v, b⟫ * (⟪y, m⟫ / n)) := by
      simp only [hg, inner_sub_left, inner_add_left, real_inner_smul_left, sum_inner]
      field_simp; ring
    simp_rw [e1] at e0
    rw [integral_const_mul] at e0
    have e2 := (mul_eq_zero.mp e0).resolve_left n0.ne'
    have j1 := igv b m hb1 m1
    have j2 := (iv m).mul_const (⟪y, b⟫ / n)
    have j3 : Integrable (fun v => ⟪g m v • (v - m), b⟫) σ := iz.inner_const b
    have j4 := (ig m m1).mul_const ⟪m, b⟫
    have j5 := (iv b).mul_const (⟪y, m⟫ / n)
    rw [integral_sub (int_sub (j1.fun_add j2) (j3.fun_add j4)) j5, integral_sub (j1.fun_add j2) (j3.fun_add j4), integral_add j1 j2, integral_add j3 j4,
      integral_mul_const, integral_mul_const, integral_mul_const, ev, ev, real_inner_self_eq_norm_sq] at e2
    have e3 : ∫ v, ⟪g m v • (v - m), b⟫ ∂σ = ⟪z, b⟫ := by
      have := integral_inner (𝕜 := ℝ) iz b
      simp_rw [real_inner_comm _ b] at this
      exact this
    rw [e3] at e2
    rw [← e2]; ring
  -- the terms
  have t1 : |(∑ i, (K i - ∫ v, k i v ∂σ) * ⟪x i, b⟫) / n| ≤ q * √D := by
    refine (avgb (fun i => K i - ∫ v, k i v ∂σ) b hb1).trans (le_of_eq ?_)
    rw [hD]; congr 4; ext i; ring
  have t2 : |(∑ i, (∫ v, k i v ∂σ - K i) * ⟪x i, m⟫) / n| ≤ q * √D := avgb (fun i => ∫ v, k i v ∂σ - K i) m m1
  have j6 : Integrable (fun v => (p - ⟪v, m⟫) * g b v) σ := by
    simp_rw [sub_mul]; exact int_sub ((ig b hb1).const_mul p) (igv b m hb1 m1)
  have t3 : |∫ v, (p - ⟪v, m⟫) * g b v ∂σ| ≤ B * q * dv σ p := by
    have i3 : Integrable (fun v => |⟪v, m⟫ - p|) σ := ((iv m).sub (integrable_const _)).abs
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i3.const_mul (B * q)) (Eventually.of_forall fun v => ?_)).trans ?_
    · rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm p]
      exact mul_le_mul_of_nonneg_right (gb b hb1 v) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb.mn_dv_avg p) (by positivity)
  have t3' : ∫ v, (p - ⟪v, m⟫) * g b v ∂σ = p * ∫ v, g b v ∂σ - ∫ v, ⟪v, m⟫ * g b v ∂σ := by
    simp_rw [sub_mul]; rw [integral_sub ((ig b hb1).const_mul p) (igv b m hb1 m1), integral_const_mul]
  have t4 : |⟪z, b⟫| ≤ 2 * (B * q) * √(dv σ p) := (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hb1).trans zz)
  have mb1 : |⟪m, b⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (mul_le_one₀ m1 (norm_nonneg _) hb1)
  have t5 : |‖m‖ ^ 2 * ⟪y, b⟫ / n| ≤ ‖y‖ / n := by
    rw [abs_div, abs_of_pos n0, abs_mul, abs_of_nonneg (sq_nonneg ‖m‖)]
    refine div_le_div_of_nonneg_right ?_ n0.le
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) m1)).trans ?_
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb1)
  have t6 : |⟪y, m⟫ * ⟪m, b⟫ / n| ≤ ‖y‖ / n := by
    rw [abs_div, abs_of_pos n0, abs_mul]
    refine div_le_div_of_nonneg_right ?_ n0.le
    refine (mul_le_of_le_one_right (abs_nonneg _) mb1).trans ?_
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) m1)
  set c0 := (∑ i, K i * ⟪x i, m⟫) / n with hc0
  have e7 : ∫ v, g m v ∂σ = (∑ i, (∫ v, k i v ∂σ - K i) * ⟪x i, m⟫) / n + c0 := by
    rw [eg, hc0, ← add_div, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have e8 : ⟪(p / n) • ∑ i, K i • x i - κ • m, b⟫ = p * ((∑ i, (K i - ∫ v, k i v ∂σ) * ⟪x i, b⟫) / n) + p * ∫ v, g b v ∂σ - κ * ⟪m, b⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, sum_inner, eg, ← mul_add, ← add_div, ← Finset.sum_add_distrib]
    simp_rw [real_inner_smul_left]
    have : ∑ i, ((K i - ∫ v, k i v ∂σ) * ⟪x i, b⟫ + (∫ v, k i v ∂σ) * ⟪x i, b⟫) = ∑ i, K i * ⟪x i, b⟫ := Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have t7 : |((∑ i, (∫ v, k i v ∂σ - K i) * ⟪x i, m⟫) / n + (c0 - κ)) * ⟪m, b⟫| ≤ q * √D + |c0 - κ| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) mb1).trans ((abs_add_le _ _).trans (add_le_add t2 le_rfl))
  have t8 : |p * ((∑ i, (K i - ∫ v, k i v ∂σ) * ⟪x i, b⟫) / n)| ≤ q * √D := by
    rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans t1
  have e9 : ⟪(p / n) • ∑ i, K i • x i - κ • m, b⟫ = p * ((∑ i, (K i - ∫ v, k i v ∂σ) * ⟪x i, b⟫) / n) + ∫ v, (p - ⟪v, m⟫) * g b v ∂σ - ‖m‖ ^ 2 * ⟪y, b⟫ / n +
      ⟪y, m⟫ * ⟪m, b⟫ / n + ⟪z, b⟫ + ((∑ i, (∫ v, k i v ∂σ - K i) * ⟪x i, m⟫) / n + (c0 - κ)) * ⟪m, b⟫ := by
    rw [e8, t3']; rw [e7] at bal'; linear_combination bal'
  rw [e9]
  have := le_of_abs_le t8; have := le_of_abs_le t3; have := neg_le_of_abs_le t5; have := le_of_abs_le t6; have := le_of_abs_le t4; have := le_of_abs_le t7
  have e10 : 2 * ‖y‖ / n = ‖y‖ / n + ‖y‖ / n := by ring
  rw [e10]
  linarith

end Full
