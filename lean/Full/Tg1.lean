import Full.Scl
/-! The gradient of the scores at the auxiliary vector: expansion around the posterior mean. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Second order Taylor bound. -/
theorem tay2 {f f' : ℝ → ℝ} {K : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hK : 0 ≤ K) (hl : ∀ x y, |f' x - f' y| ≤ K * |x - y|) (w w' : ℝ) :
    |f w' - f w - f' w * (w' - w)| ≤ K * (w' - w) ^ 2 := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => f v - f' w * v) (f' := fun v => f' v - f' w) (s := uIcc w w') (x := w) (y := w') (C := K * |w' - w|)
    (fun v _ => by simpa using ((hf v).fun_sub ((hasDerivAt_id v).const_mul (f' w))).hasDerivWithinAt) (fun v hv => by
      rw [Real.norm_eq_abs]
      refine (hl v w).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact abs_sub_left_of_mem_uIcc hv) (convex_uIcc w w') left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq] at h1
  have e : f w' - f' w * w' - (f w - f' w * w) = f w' - f w - f' w * (w' - w) := by ring
  rwa [e] at h1

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem comb_norm (x : Fin n → E) (u : Fin n → ℝ) : ‖∑ i, u i • x i‖ ^ 2 ≤ ‖rm x‖ ^ 2 * ∑ i, u i ^ 2 := by
  set y := ∑ i, u i • x i with hy
  have h1 := comb_le x u y
  have e : ∑ i, u i * ⟪x i, y⟫ = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; conv_rhs => rw [hy, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  rw [e, abs_of_nonneg (sq_nonneg _)] at h1
  have s0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_cases h0 : ‖y‖ = 0
  · rw [h0, zero_pow two_ne_zero]; positivity
  · have h2 : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h3 : ‖y‖ ≤ √(∑ i, u i ^ 2) * ‖rm x‖ := by
      refine le_of_mul_le_mul_right ?_ h2
      rw [← sq]; linarith
    have h4 := pow_le_pow_left₀ h2.le h3 2
    rw [mul_pow, Real.sq_sqrt s0] at h4; linarith

/-- Part of `w` orthogonal to `x`. -/
def pp (x w : E) : E := w - ⟪w, dr x⟫ • dr x

theorem pp_add (x v w : E) : pp x (v + w) = pp x v + pp x w := by simp only [pp, inner_add_left]; module
theorem pp_smul (x : E) (a : ℝ) (w : E) : pp x (a • w) = a • pp x w := by simp only [pp, real_inner_smul_left]; module
theorem pp_self (x : E) : pp x x = 0 := by
  by_cases hx : x = 0
  · simp [hx, pp, dr]
  · have h := dr_norm hx
    have e := norm_dr x
    have : ⟪x, dr x⟫ = ‖x‖ := by
      calc ⟪x, dr x⟫ = ⟪‖x‖ • dr x, dr x⟫ := by rw [e]
        _ = _ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, h]; ring
    rw [pp, this, e, sub_self]
theorem pp_le (x w : E) : ‖pp x w‖ ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h1 : ‖dr x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (dr_le x)
  rw [pp, @norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ⟪w, dr x⟫), sq_nonneg ⟪w, dr x⟫]
theorem pp_meas : Measurable fun q : E × E => pp q.1 q.2 := by
  have m : Measurable fun q : E × E => dr q.1 := dr_meas.comp measurable_fst
  unfold pp
  exact measurable_snd.sub ((Measurable.inner measurable_snd m).smul m)
end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

/-- Gradient of the summed scores at a vector. -/
def kvv (h h1 : S → ℝ → ℝ) (p : ℝ) (ω : Dt S E n) (v : E) : E := ∑ i, ks h h1 p (ω.1 i).1 ⟪(ω.1 i).2, v⟫ • (ω.1 i).2

/-- Error in the equation of the posterior mean. -/
def ter (h h1 : S → ℝ → ℝ) (p L : ℝ) (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : ℝ :=
  ‖((1 - p) / n) • kvv h h1 p ω (dm ch ρ n t ω) - L • dm ch ρ n t ω‖

theorem Smo.kv_exp (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hp : p < 1) (h0 : 0 ≤ p) (hn : 0 < n) (L : ℝ) {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ m, BL (ks1 h h1 h2 p m) K K) (q : Dt S E n × E) :
    (1 - p) * ‖pp q.2 (kvv h h1 p q.1 q.2)‖ ≤ n * (‖AA h1 h2 p ch ρ n t L q.1 (dl' ch ρ n t q)‖ + ter h h1 p L ch ρ n t q.1 +
      √(K ^ 2 * ((n : ℝ)⁻¹ ^ 2 * (‖dx q.1‖ ^ 2 * ∑ i, ⟪(q.1.1 i).2, dl' ch ρ n t q⟫ ^ 4)))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨ω, x⟩ := q
  set m := dm ch ρ n t ω with hm
  have eδ : dl' ch ρ n t (ω, x) = x - m := rfl
  rw [eδ]
  set δ := x - m with hδ
  let w (i : Fin n) : ℝ := ⟪(ω.1 i).2, m⟫
  let rr (i : Fin n) : ℝ := ks h h1 p (ω.1 i).1 ⟪(ω.1 i).2, x⟫ - ks h h1 p (ω.1 i).1 (w i) - ks1 h h1 h2 p (ω.1 i).1 (w i) * ⟪(ω.1 i).2, δ⟫
  have hr (i) : |rr i| ≤ K * ⟪(ω.1 i).2, δ⟫ ^ 2 := by
    have := tay2 (T.ks_deriv hp (ω.1 i).1) K0 (hK (ω.1 i).1).lip (w i) ⟪(ω.1 i).2, x⟫
    have e : ⟪(ω.1 i).2, x⟫ - w i = ⟪(ω.1 i).2, δ⟫ := by rw [hδ, inner_sub_right]
    rwa [e] at this
  have e1 : (n : ℝ) • AA h1 h2 p ch ρ n t L ω δ = ((n : ℝ) * L) • δ - (1 - p) • ∑ i, (ks1 h h1 h2 p (ω.1 i).1 (w i) * ⟪(ω.1 i).2, δ⟫) • (ω.1 i).2 := by
    rw [AA, Om_apply, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ n0.ne', one_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mw, T.xw_tv, smul_smul, mul_assoc]; rfl
  have e2 : kvv h h1 p ω x = kvv h h1 p ω m + (∑ i, (ks1 h h1 h2 p (ω.1 i).1 (w i) * ⟪(ω.1 i).2, δ⟫) • (ω.1 i).2 + ∑ i, rr i • (ω.1 i).2) := by
    rw [kvv, kvv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rr, w]; module
  have e3 : (1 - p) • kvv h h1 p ω x = ((n : ℝ) * L) • x + (n : ℝ) • (((1 - p) / n) • kvv h h1 p ω m - L • m) + (-(n : ℝ)) • AA h1 h2 p ch ρ n t L ω δ + (1 - p) • ∑ i, rr i • (ω.1 i).2 := by
    rw [neg_smul, e1, e2, smul_sub, smul_smul (n : ℝ) ((1 - p) / n), mul_div_cancel₀ _ n0.ne', hδ]; module
  have e4 := congrArg (pp x) e3
  rw [pp_smul, pp_add, pp_add, pp_add, pp_smul x _ x, pp_self, smul_zero, zero_add] at e4
  have q0 : 0 ≤ 1 - p := by linarith
  have h5 : ‖∑ i, rr i • (ω.1 i).2‖ ≤ n * √(K ^ 2 * ((n : ℝ)⁻¹ ^ 2 * (‖dx ω‖ ^ 2 * ∑ i, ⟪(ω.1 i).2, δ⟫ ^ 4))) := by
    have h6 := comb_norm (fun i => (ω.1 i).2) rr
    have h7 : ∑ i, rr i ^ 2 ≤ K ^ 2 * ∑ i, ⟪(ω.1 i).2, δ⟫ ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := pow_le_pow_left₀ (abs_nonneg _) (hr i) 2
      rw [sq_abs] at this
      exact this.trans (le_of_eq (by ring))
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine h6.trans ((mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans (le_of_eq ?_))
    have : dx ω = rm fun i => (ω.1 i).2 := rfl
    rw [this]; field_simp
  have n1 : ‖(1 - p) • pp x (kvv h h1 p ω x)‖ = (1 - p) * ‖pp x (kvv h h1 p ω x)‖ := by rw [norm_smul, Real.norm_of_nonneg q0]
  rw [← n1, e4]
  have a1 : ‖pp x ((n : ℝ) • (((1 - p) / n) • kvv h h1 p ω m - L • m))‖ ≤ n * ter h h1 p L ch ρ n t ω := by
    refine (pp_le _ _).trans (le_of_eq ?_); rw [norm_smul, Real.norm_of_nonneg n0.le]; rfl
  have a2 : ‖pp x ((-(n : ℝ)) • AA h1 h2 p ch ρ n t L ω δ)‖ ≤ n * ‖AA h1 h2 p ch ρ n t L ω δ‖ := by
    refine (pp_le _ _).trans (le_of_eq ?_); rw [norm_smul, norm_neg, Real.norm_of_nonneg n0.le]
  have a3 : ‖pp x ((1 - p) • ∑ i, rr i • (ω.1 i).2)‖ ≤ n * √(K ^ 2 * ((n : ℝ)⁻¹ ^ 2 * (‖dx ω‖ ^ 2 * ∑ i, ⟪(ω.1 i).2, δ⟫ ^ 4))) := by
    refine (pp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg q0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h5
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- The error is the one in the equation of the posterior mean. -/
theorem ter_eq (ch : Chan π h) {κ L : ℝ} (hκ : (1 - p) * κ = p * L) (hp : 0 < p) (p1 : p < 1) (ω : Dt S E n) :
    ter h h1 p L ch ρ n t ω = (1 - p) / p * ‖(p / n) • kg h1 p ch ρ n t ω - κ • dm ch ρ n t ω‖ := by
  have e : ((1 - p) / n) • kvv h h1 p ω (dm ch ρ n t ω) - L • dm ch ρ n t ω = ((1 - p) / p) • ((p / n) • kg h1 p ch ρ n t ω - κ • dm ch ρ n t ω) := by
    have e1 : kvv h h1 p ω (dm ch ρ n t ω) = kg h1 p ch ρ n t ω := rfl
    have e2 : L = (1 - p) / p * κ := by field_simp; linarith
    rw [e1, e2, smul_sub, smul_smul, smul_smul]
    congr 2; field_simp
  rw [ter, e, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hp.le)]
end Full
