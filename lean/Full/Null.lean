import Full.Neg
/-! Probabilities of the exceptional events under the null law. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- A likelihood with small relative entropy is not small with a probability that is not too small. -/
theorem Ex.ev_low {e : Ex E} {ρ : Measure E} (hρ : Sph ρ) {κ y : ℝ} (hκ : 0 < κ) (h : e.inf ρ ≤ κ) (hy : 2 ≤ y) :
    ENNReal.ofReal (1 / 2 * Real.exp (-(4 * κ + 1))) ≤ e.P {ω | Real.exp (-y) ≤ e.ev ρ ω} := by
  have := hρ.prob
  set A := {ω | Real.exp (-y) ≤ e.ev ρ ω} with hA
  have mA : MeasurableSet A := measurableSet_le measurable_const (e.ev_meas ρ)
  have pt (ω) : e.ev ρ ω ≤ Real.exp (-y) + klFun (e.ev ρ ω) / (4 * κ) + A.indicator (fun _ => Real.exp (4 * κ + 1)) ω := by
    have z0 := e.ev_nn ρ ω
    have k0 := klFun_nonneg z0
    have k1 : 0 ≤ klFun (e.ev ρ ω) / (4 * κ) := by positivity
    by_cases h1 : ω ∈ A
    · rw [indicator_of_mem h1]
      by_cases h2 : e.ev ρ ω ≤ Real.exp (4 * κ + 1)
      · linarith [Real.exp_pos (-y)]
      · push Not at h2
        have z1 := (Real.exp_pos _).trans h2
        have l1 := (Real.lt_log_iff_exp_lt z1).mpr h2
        have : e.ev ρ ω ≤ klFun (e.ev ρ ω) / (4 * κ) := by
          rw [le_div_iff₀ (by positivity), klFun_apply]; nlinarith
        linarith [Real.exp_pos (-y), Real.exp_pos (4 * κ + 1)]
    · rw [indicator_of_notMem h1]
      have : e.ev ρ ω < Real.exp (-y) := not_le.mp h1
      linarith
  have i1 := e.ev_int hρ
  have i2 : Integrable (fun ω => klFun (e.ev ρ ω) / (4 * κ)) e.P := (e.inf_int hρ).div_const _
  have i3 : Integrable (A.indicator fun _ => Real.exp (4 * κ + 1)) e.P := (integrable_const _).indicator mA
  have i4 : Integrable (fun ω => Real.exp (-y) + klFun (e.ev ρ ω) / (4 * κ)) e.P := (integrable_const _).fun_add i2
  have h1 := integral_mono i1 (i4.add i3) pt
  simp only [Pi.add_apply] at h1
  rw [e.ev_one hρ, integral_add i4 i3, integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul, integral_div, integral_indicator_const _ mA, smul_eq_mul] at h1
  have h2 : (∫ ω, klFun (e.ev ρ ω) ∂e.P) / (4 * κ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : ∫ ω, klFun (e.ev ρ ω) ∂e.P ≤ κ := h
    linarith
  have h3 : Real.exp (-y) ≤ 1 / 4 := by
    have a1 := Real.add_one_le_exp (1:ℝ)
    have a2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have a3 : 4 ≤ Real.exp 2 := by rw [a2]; nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (a3.trans (Real.exp_le_exp.mpr hy))
  have h4 : 1 / 2 ≤ e.P.real A * Real.exp (4 * κ + 1) := by linarith
  refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ?_
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(4 * κ + 1))).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h5

/-- Integral of a product over independent rows. -/
theorem lint_pi {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : Fin n → X → ℝ≥0∞} (mF : ∀ i, Measurable (F i)) :
    ∫⁻ x, ∏ i, F i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, F i x ∂μ := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : Fin n → X) => F i (x i)) (iIndepFun_pi (X := F) fun i => (mF i).aemeasurable)
    fun i => (mF i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (mF i)

/-- Gaussian integral of one row. -/
theorem row_one {a : ℝ} (ha : a < 1) : ∫⁻ g, ENNReal.ofReal (Real.exp (Real.log (1 - a) / 2 + a * g ^ 2 / 2)) ∂g1 = 1 := by
  have p : 0 < 1 - a := by linarith
  set b := (√(1 - a))⁻¹ with hb
  have b0 : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr p)
  have e (g : ℝ) : Real.exp (Real.log (1 - a) / 2 + a * g ^ 2 / 2) = wd b g := by
    rw [wd]; congr 1
    rw [hb, Real.log_inv, Real.log_sqrt p.le, inv_pow, Real.sq_sqrt p.le]; field_simp; ring
  simp_rw [e]
  obtain ⟨i, h⟩ := wd_one b0
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => (wd_pos _ _).le), h, ENNReal.ofReal_one]

/-- The second likelihood has null mean at most one. -/
theorem Wt_null [Nontrivial E] {η K : ℝ} {s t : Fin n → ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (hs : ∀ i, -1 < s i) (ht : ∀ i, t i = s i / (1 + s i)) (hK : ∀ i, |s i| ≤ K) (hηK : η * K ≤ 1 / 2) :
    ∫⁻ x, Wt (E := E) η t x ∂(Measure.pi fun _ : Fin n => stdGaussian E) ≤ 1 := by
  have dN : 0 < Module.finrank ℝ E := Module.finrank_pos
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast dN
  have mF : Measurable fun p : (Fin n → E) × E =>
      ENNReal.ofReal (Real.exp ((∑ i, Real.log (1 - ‖p.2‖ ^ 2 / d * t i)) / 2 + qs' t p.1 p.2 / (2 * d))) := by
    unfold qs'; fun_prop
  unfold Wt
  rw [lintegral_lintegral_swap mF.aemeasurable]
  have h2 : ∀ ξ ∈ Sh1 E η, ∫⁻ x : Fin n → E, ENNReal.ofReal (Real.exp ((∑ i, Real.log (1 - ‖ξ‖ ^ 2 / d * t i)) / 2 + qs' t x ξ / (2 * d))) ∂(Measure.pi fun _ : Fin n => stdGaussian E) = 1 := by
    intro ξ hξ
    obtain ⟨r1, r2⟩ : (1 + η - η ^ 2) * d ≤ ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ (1 + η) * d := hξ
    set r := ‖ξ‖ ^ 2 / d with hr
    have r1' : 1 + η - η ^ 2 ≤ r := (le_div_iff₀ d0).mpr r1
    have r2' : r ≤ 1 + η := (div_le_iff₀ d0).mpr r2
    have r0 : 1 ≤ r := by nlinarith
    have n0 : ‖ξ‖ ≠ 0 := fun h => by rw [hr, h] at r0; norm_num at r0
    set v := ‖ξ‖⁻¹ • ξ with hv
    have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have ex (y : E) : ⟪y, ξ⟫ ^ 2 / d = r * ⟪y, v⟫ ^ 2 := by
      have : ξ = ‖ξ‖ • v := by rw [hv, smul_smul, mul_inv_cancel₀ n0, one_smul]
      conv_lhs => rw [this, real_inner_smul_right]
      rw [hr]; ring
    have a1 (i) : r * t i < 1 := by
      have p1 : 0 < 1 + s i := by linarith [hs i]
      rw [ht, ← mul_div_assoc, div_lt_one p1]
      have := (abs_le.mp (hK i)).2
      have k0 := (abs_nonneg _).trans (hK i)
      have : (r - 1) * s i ≤ η * K := (mul_le_mul_of_nonneg_left this (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) k0)
      linarith
    have e1 (x : Fin n → E) : ENNReal.ofReal (Real.exp ((∑ i, Real.log (1 - r * t i)) / 2 + qs' t x ξ / (2 * d))) =
        ∏ i, ENNReal.ofReal (Real.exp (Real.log (1 - r * t i) / 2 + r * t i * ⟪x i, v⟫ ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
      congr 2
      rw [qs', Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := ex (x i)
      have e2 : t i * ⟪x i, ξ⟫ ^ 2 / (2 * d) = t i * (⟪x i, ξ⟫ ^ 2 / d) / 2 := by field_simp
      rw [e2, this]; ring
    simp_rw [e1]
    rw [lint_pi (fun i => (by fun_prop : Measurable fun y : E => ENNReal.ofReal (Real.exp (Real.log (1 - r * t i) / 2 + r * t i * ⟪y, v⟫ ^ 2 / 2))))]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← row_one (a1 i), show g1 = gaussianReal 0 1 from rfl, ← inner_law (E := E) nv, lintegral_map (by fun_prop) (by fun_prop)]
  rw [setLIntegral_congr_fun (Sh1_meas η) h2, setLIntegral_const, one_mul]
  exact prob_le_one

/-- Markov's inequality on the exponential scale. -/
theorem markov {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ≥0∞} (mF : Measurable F) {B a : ℝ} (hF : ∫⁻ x, F x ∂μ ≤ ENNReal.ofReal B) :
    μ {x | ENNReal.ofReal (Real.exp a) < F x} ≤ ENNReal.ofReal (B * Real.exp (-a)) := by
  have h0 : ENNReal.ofReal (Real.exp a) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have : {x | ENNReal.ofReal (Real.exp a) < F x} ⊆ {x | ENNReal.ofReal (Real.exp a) ≤ F x} := fun x hx => by
    simp only [mem_ofPred_eq] at hx ⊢; exact hx.le
  refine (measure_mono this).trans ((meas_ge_le_lintegral_div mF.aemeasurable h0 ENNReal.ofReal_ne_top).trans ?_)
  rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  exact ENNReal.div_le_div_right hF _

/-- Hoeffding's inequality for averages over the marks. -/
theorem hoef {τ : Measure ℝ} [IsProbabilityMeasure τ] {f : ℝ → ℝ} (mf : Measurable f) {B θ : ℝ} (hB : 0 < B) (hf : ∀ᵐ x ∂τ, |f x| ≤ B) (hθ : 0 < θ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => τ) {s | θ * n < |∑ i, f (s i) - n * ∫ x, f x ∂τ|} ≤ ENNReal.ofReal (2 * Real.exp (-(θ ^ 2 / (2 * B ^ 2) * n))) := by
  set P := Measure.pi fun _ : Fin n => τ with hP
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp
  have n0 : (0:ℝ) < n := by exact_mod_cast h0
  set a := ∫ x, f x ∂τ with ha
  have one (g : ℝ → ℝ) (mg : Measurable g) (hg : ∀ᵐ x ∂τ, |g x| ≤ B) : P.real {s | θ * n ≤ ∑ i, (g (s i) - ∫ x, g x ∂τ)} ≤ Real.exp (-(θ ^ 2 / (2 * B ^ 2) * n)) := by
    have h1 : HasSubgaussianMGF (fun x => g x - ∫ x, g x ∂τ) ((‖B - -B‖₊ / 2) ^ 2) τ :=
      hasSubgaussianMGF_of_mem_Icc mg.aemeasurable (hg.mono fun x hx => abs_le.mp hx)
    have h2 (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → ℝ => g (s i) - ∫ x, g x ∂τ) ((‖B - -B‖₊ / 2) ^ 2) P := by
      have e := measurePreserving_eval (fun _ : Fin n => τ) i
      refine HasSubgaussianMGF.of_map (Y := fun s : Fin n → ℝ => s i) (X := fun x => g x - ∫ x, g x ∂τ) e.measurable.aemeasurable ?_
      have : P.map (fun s : Fin n → ℝ => s i) = τ := e.map_eq
      rwa [this]
    have h3 : iIndepFun (fun (i : Fin n) (s : Fin n → ℝ) => g (s i) - ∫ x, g x ∂τ) P := iIndepFun_pi (X := fun _ x => g x - ∫ x, g x ∂τ) fun i => (mg.sub_const _).aemeasurable
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h3 (s := Finset.univ) (fun i _ => h2 i) (by positivity)).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have e1 : ‖B - -B‖ = 2 * B := by rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; ring
    push_cast
    rw [nsmul_eq_mul, e1]
    field_simp
  have i1 := one f mf hf
  have i2 := one (fun x => -f x) mf.neg (hf.mono fun x hx => by rwa [abs_neg])
  have sub : {s : Fin n → ℝ | θ * n < |∑ i, f (s i) - n * a|} ⊆ {s | θ * n ≤ ∑ i, (f (s i) - ∫ x, f x ∂τ)} ∪ {s | θ * n ≤ ∑ i, (-f (s i) - ∫ x, -f x ∂τ)} := by
    intro s hs
    simp only [mem_union, mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_neg, ← ha] at hs ⊢
    rcases lt_abs.mp hs with h | h
    · left; exact h.le
    · right; linarith
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr ?_
  have := (measureReal_mono (μ := P) sub).trans (measureReal_union_le _ _)
  change P.real _ ≤ _
  linarith

end Full
