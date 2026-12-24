import Full.Tr3
/-! **Monotone density ratios**: positivity of the fitted column and its lower tail. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p s : ℝ}

/-- **Assumptions on the density ratio `h` in the classification problem**: nondecreasing, not constant, a density with respect to the standard normal law with finite entropy, second moment of
`G` at least one and essential infimum of `G` at most zero. -/
structure Cls (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  nc : ∃ x y, f x ≠ f y
  nn : ∀ x, 0 ≤ f x
  one : ∫ x, f x ∂g1 = 1
  ent : Integrable (fun x => klFun (f x)) g1
  sq : 1 ≤ ∫ x, x ^ 2 * f x ∂g1
  inf : ∀ c > 0, ¬ ∀ᵐ x ∂(g1.withDensity fun x => ENNReal.ofReal (f x)), c ≤ x

theorem g1_Ioi (a : ℝ) : 0 < g1 (Ioi a) := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  simp at this

/-- Every full set has points below and above every level. -/
theorem ae_lt {q : ℝ → Prop} (hq : ∀ᵐ x ∂g1, q x) (a : ℝ) : ∃ x < a, q x := by
  by_contra hc
  push Not at hc
  exact (g1_Iio a).ne' (measure_mono_null (fun x hx => hc x hx) (ae_iff.mp hq))
theorem ae_gt {q : ℝ → Prop} (hq : ∀ᵐ x ∂g1, q x) (a : ℝ) : ∃ x > a, q x := by
  by_contra hc
  push Not at hc
  exact (g1_Ioi a).ne' (measure_mono_null (fun x hx => hc x hx) (ae_iff.mp hq))

/-- **Covariance of a coordinate and a nonconstant increasing function.** -/
theorem cheb (mono : Monotone f) (nc : ∃ x y, f x ≠ f y) (hs : 0 < s) {a : ℝ} (i : Integrable (fun z => z * f (a + s * z)) g1) : 0 < ∫ z, z * f (a + s * z) ∂g1 := by
  have i0 : Integrable (fun z : ℝ => z * f a) g1 := g1_id_int.mul_const _
  have m0 : ∫ z : ℝ, z ∂g1 = 0 := by rw [g1]; exact integral_id_gaussianReal
  have e : ∫ z, z * f (a + s * z) ∂g1 = ∫ z, z * (f (a + s * z) - f a) ∂g1 := by
    simp only [mul_sub]
    rw [integral_sub i i0, integral_mul_const, m0, zero_mul, sub_zero]
  have nn (z : ℝ) : 0 ≤ z * (f (a + s * z) - f a) := by
    rcases le_total 0 z with hz | hz
    · exact mul_nonneg hz (sub_nonneg.mpr (mono (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hz (sub_nonpos.mpr (mono (by nlinarith)))
  have i1 : Integrable (fun z => z * (f (a + s * z) - f a)) g1 := (i.sub i0).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  rw [e]
  refine lt_of_le_of_ne (integral_nonneg nn) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg nn i1).mp h0.symm
  have h2 : ∀ᵐ z ∂g1, z ≠ 0 → f (a + s * z) = f a := h1.mono fun z hz h0 => by
    have : z * (f (a + s * z) - f a) = 0 := hz
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h0
    · linarith
  have cst (x : ℝ) : f x = f a := by
    obtain ⟨z1, l1, k1⟩ := ae_lt h2 (min ((x - a) / s) 0)
    obtain ⟨z2, l2, k2⟩ := ae_gt h2 (max ((x - a) / s) 0)
    have a1 := (l1.trans_le (min_le_left _ _))
    have a2 := (le_max_left _ _).trans_lt l2
    rw [lt_div_iff₀ hs] at a1
    rw [div_lt_iff₀ hs] at a2
    refine le_antisymm ?_ ?_
    · rw [← k2 ((le_max_right _ _).trans_lt l2).ne']; exact mono (by linarith)
    · rw [← k1 (l1.trans_le (min_le_right _ _)).ne]; exact mono (by linarith)
  obtain ⟨x, y, hxy⟩ := nc
  exact hxy (by rw [cst x, cst y])

theorem shift_int {g : ℝ → ℝ} (mg : Measurable g) (a : ℝ) (i : Integrable (fun x => g (x + a)) g1) : Integrable (fun x => Real.exp (a * x - a ^ 2 / 2) * g x) g1 := by
  have mm : AEStronglyMeasurable (fun x => Real.exp (a * x - a ^ 2 / 2) * g x) g1 := by fun_prop
  refine ⟨mm, ?_⟩
  have h := i.2
  rw [hasFiniteIntegral_iff_norm] at h ⊢
  have e := shift_lintegral (E := ℝ) a (f := fun x => ENNReal.ofReal ‖g x‖) (by fun_prop)
  rw [std_real] at e
  rw [e] at h
  refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h
  have : (⟪x, a⟫ : ℝ) - ‖a‖ ^ 2 / 2 = a * x - a ^ 2 / 2 := by simp [Real.norm_eq_abs, sq_abs]
  rw [this, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Lower tail of the conditional mean.** If `f` has mass below `m`, the conditional mean of `G` cannot stay at or above `m`. -/
theorem tilt_low (mf : Measurable f) (nn : ∀ x, 0 ≤ f x) (hp : 0 < p) (hs : 0 < s) {m : ℝ} (hm : g1 {z | s * z < m ∧ 0 < f (s * z)} ≠ 0)
    (H : ∀ᵐ b ∂g1, Integrable (fun z => (√p * b + s * z - m) * f (√p * b + s * z)) g1 ∧ 0 ≤ ∫ z, (√p * b + s * z - m) * f (√p * b + s * z) ∂g1) : False := by
  have sp := Real.sqrt_pos.mpr hp
  set g : ℝ → ℝ := fun z => (s * z - m) * f (s * z) with hg
  have mg : Measurable g := by fun_prop
  let A : ℝ → ℝ := fun b => √p * b / s
  have ea (b z : ℝ) : (√p * b + s * z - m) * f (√p * b + s * z) = g (z + A b) := by
    have : s * (z + A b) = √p * b + s * z := by simp only [A]; field_simp; ring
    simp only [hg, this]
  simp only [ea] at H
  obtain ⟨b0, -, i0, -⟩ := ae_lt H 0
  set G0 : ℝ → ℝ := fun z => Real.exp (A b0 * z - A b0 ^ 2 / 2) * g z with hG0
  have I0 : Integrable G0 g1 := shift_int mg _ i0
  -- points with lower and lower tilts
  have pick (k : ℕ) : ∃ b, b < b0 - k ∧ Integrable (fun z => g (z + A b)) g1 ∧ 0 ≤ ∫ z, g (z + A b) ∂g1 := by
    obtain ⟨b, h1, h2, h3⟩ := ae_lt H (b0 - k); exact ⟨b, h1, h2, h3⟩
  choose b hb1 hb2 hb3 using pick
  have lim : Tendsto (fun k => A (b k) - A b0) atTop atBot := by
    have : Tendsto (fun k : ℕ => -(√p / s) * (k:ℝ)) atTop atBot := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
    refine tendsto_atBot_mono (fun k => ?_) this
    have e : A (b k) - A b0 = √p / s * (b k - b0) := by simp only [A]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (show b k - b0 ≤ -k by linarith [hb1 k]) (show 0 ≤ √p / s by positivity)
    linarith
  let gk : ℕ → ℝ → ℝ := fun k z => if m / s < z then G0 z * Real.exp (min (A (b k) - A b0) 0 * (z - m / s)) else G0 z
  have bd (k : ℕ) (z : ℝ) : ‖gk k z‖ ≤ ‖G0 z‖ := by
    simp only [gk]; split_ifs with h
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by linarith)))
    · exact le_rfl
  have mk (k : ℕ) : Measurable (gk k) := Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)
  have low (k : ℕ) : 0 ≤ ∫ z, gk k z ∂g1 := by
    have ik := shift_int mg _ (hb2 k)
    have h3 := hb3 k
    rw [g1_shift mg] at h3
    set c := Real.exp (A (b k) ^ 2 / 2 - A b0 ^ 2 / 2 - (A (b k) - A b0) * (m / s))
    have cc : ∀ z, c * (Real.exp (A (b k) * z - A (b k) ^ 2 / 2) * g z) = G0 z * Real.exp ((A (b k) - A b0) * (z - m / s)) := fun z => by
      have : c * Real.exp (A (b k) * z - A (b k) ^ 2 / 2) = Real.exp (A b0 * z - A b0 ^ 2 / 2) * Real.exp ((A (b k) - A b0) * (z - m / s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ = c * Real.exp (A (b k) * z - A (b k) ^ 2 / 2) * g z := by ring
        _ = _ := by rw [this]; simp only [hG0]; ring
    have h4 : 0 ≤ ∫ z, G0 z * Real.exp ((A (b k) - A b0) * (z - m / s)) ∂g1 := by
      rw [← integral_congr_ae (Eventually.of_forall cc), integral_const_mul]; exact mul_nonneg (Real.exp_pos _).le h3
    refine h4.trans (integral_mono ((ik.const_mul c).congr (Eventually.of_forall cc)) (I0.mono (mk k).aestronglyMeasurable (Eventually.of_forall (bd k))) fun z => ?_)
    have neg : A (b k) - A b0 ≤ 0 := by
      have : b k ≤ b0 := by linarith [hb1 k, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have : A (b k) ≤ A b0 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this sp.le) hs.le
      linarith
    simp only [gk, min_eq_left neg]
    split_ifs with h
    · exact le_rfl
    · have sz : s * z - m ≤ 0 := by
        have := not_lt.mp h
        rw [le_div_iff₀ hs] at this; linarith
      have : G0 z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonpos_of_nonneg sz (nn _))
      have one : 1 ≤ Real.exp ((A (b k) - A b0) * (z - m / s)) := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos neg (by linarith [not_lt.mp h]))
      nlinarith
  -- the limit keeps only the negative part
  let gi : ℝ → ℝ := fun z => if m / s < z then 0 else G0 z
  have T : Tendsto (fun k => ∫ z, gk k z ∂g1) atTop (𝓝 (∫ z, gi z ∂g1)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G0 z‖) (fun k => (mk k).aestronglyMeasurable) I0.norm (fun k => Eventually.of_forall (bd k)) (Eventually.of_forall fun z => ?_)
    simp only [gk, gi]
    split_ifs with h
    · have l1 : Tendsto (fun k => min (A (b k) - A b0) 0 * (z - m / s)) atTop atBot := by
        refine Tendsto.atBot_mul_const (sub_pos.mpr h) (tendsto_atBot_mono (fun k => min_le_left _ _) lim)
      have := (Real.tendsto_exp_atBot.comp l1).const_mul (G0 z)
      rwa [mul_zero] at this
    · exact tendsto_const_nhds
  have fin := ge_of_tendsto' T low
  have np (z : ℝ) : 0 ≤ -gi z := by
    simp only [gi]; split_ifs with h
    · simp
    · have sz : s * z - m ≤ 0 := by
        have := not_lt.mp h
        rw [le_div_iff₀ hs] at this; linarith
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonpos_of_nonneg sz (nn _)))
  have Ig : Integrable gi g1 := by
    refine I0.mono (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [gi]; split_ifs
    · simp
    · exact le_rfl
  have z0 : ∫ z, -gi z ∂g1 = 0 := le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg np)
  have ae0 := (integral_eq_zero_iff_of_nonneg np Ig.neg).mp z0
  refine hm (measure_mono_null (fun z hz => ?_) (ae_iff.mp ae0))
  have h1 : ¬ m / s < z := not_lt.mpr ((le_div_iff₀ hs).mpr (by linarith [hz.1]))
  have h2 : gi z < 0 := by
    simp only [gi, if_neg h1]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos (by linarith [hz.1]) hz.2)
  change ¬ (-gi z = 0)
  linarith
end Full
