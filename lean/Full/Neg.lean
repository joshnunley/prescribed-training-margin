import Full.Shell
/-! A negative eigenvalue makes another likelihood exponentially large. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The larger shell. -/
def Sh1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (η : ℝ) : Set E :=
  {ξ | (1 + η - η ^ 2) * Module.finrank ℝ E ≤ ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ (1 + η) * Module.finrank ℝ E}

theorem Sh1_meas (η : ℝ) : MeasurableSet (Sh1 E η) := (by fun_prop : Measurable fun ξ : E => ‖ξ‖ ^ 2) measurableSet_Icc

/-- Likelihood of a direction with a slightly larger strength. -/
def Wt (η : ℝ) (t : Fin n → ℝ) (x : Fin n → E) : ℝ≥0∞ := ∫⁻ ξ in Sh1 E η,
  ENNReal.ofReal (Real.exp ((∑ i, Real.log (1 - ‖ξ‖ ^ 2 / Module.finrank ℝ E * t i)) / 2 + qs' t x ξ / (2 * Module.finrank ℝ E))) ∂(stdGaussian E)

/-- Integral along a unit vector and over the orthogonal part. -/
theorem lint_split {e : E} (he : ‖e‖ = 1) {F : E → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ξ, F ξ ∂(stdGaussian E) = ∫⁻ z, ∫⁻ g, F (g • e + (z - ⟪z, e⟫ • e)) ∂g1 ∂(stdGaussian E) := by
  have m : Measurable fun p : ℝ × E => p.1 • e + (p.2 - ⟪p.2, e⟫ • e) := by fun_prop
  conv_lhs => rw [← split_dir he]
  rw [lintegral_map mF m]
  exact lintegral_prod_symm' _ (mF.comp m)

variable {t : Fin n → ℝ} {x : Fin n → E} {M : ℝ}

/-- **More mass on the larger shell**, along an eigenvector. -/
theorem shell_up [Nontrivial E] {L a η : ℝ} {e : E} (hn : 0 < n) (he : ‖e‖ = 1) (hae : Om L t x e = a • e) (h0 : 0 < η) (h1 : η ≤ 1 / 2) :
    ENNReal.ofReal (η ^ 2 / 16 * Real.exp ((n * (L - a) - Module.finrank ℝ E) * η / 2 - |n * (L - a) - Module.finrank ℝ E| * η ^ 2)) *
        ∫⁻ ξ in Sh E (η ^ 2), ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * Module.finrank ℝ E))) ∂(stdGaussian E) ≤
      ∫⁻ ξ in Sh1 E η, ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * Module.finrank ℝ E))) ∂(stdGaussian E) := by
  have dN : 0 < Module.finrank ℝ E := Module.finrank_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast dN
  have mq : Measurable fun ξ : E => ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * d))) := (((qs'_cont t x).div_const _).rexp).measurable.ennreal_ofReal
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- decomposition of the quadratic form
  have dec (g : ℝ) (z : E) : qs' t x (g • e + (z - ⟪z, e⟫ • e)) = n * (L - a) * g ^ 2 + qs' t x (z - ⟪z, e⟫ • e) ∧
      ‖g • e + (z - ⟪z, e⟫ • e)‖ ^ 2 = g ^ 2 + ‖z - ⟪z, e⟫ • e‖ ^ 2 := by
    set ζ := z - ⟪z, e⟫ • e with hζ
    have o : ⟪e, ζ⟫ = 0 := by rw [hζ, inner_sub_right, real_inner_smul_right, ee, real_inner_comm]; ring
    have nn : ‖g • e + ζ‖ ^ 2 = g ^ 2 + ‖ζ‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, o, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]; ring
    refine ⟨?_, nn⟩
    rw [Om_quad hn L, Om_quad hn L t x ζ, nn, map_add, map_smul, hae]
    have c1 : ⟪Om L t x ζ, e⟫ = 0 := by rw [Om_symm, hae, real_inner_smul_right, real_inner_comm, o, mul_zero]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee, o, c1]
    ring
  set κ := n * (L - a) / d with hκ
  have k1 : κ * d = n * (L - a) := by rw [hκ]; field_simp
  have k2 : |κ - 1| * d = |n * (L - a) - d| := by rw [← k1, ← abs_of_pos d0, ← abs_mul, abs_of_pos d0]; congr 1; ring
  have line (A : ℝ → Set ℝ) (B : Set E) (mB : MeasurableSet B) (mA : ∀ D, MeasurableSet (A D))
      (hAB : ∀ g z, g • e + (z - ⟪z, e⟫ • e) ∈ B ↔ g ∈ A (‖z - ⟪z, e⟫ • e‖ ^ 2)) :
      ∫⁻ ξ in B, ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * d))) ∂(stdGaussian E) = ∫⁻ z, ENNReal.ofReal (Real.exp (qs' t x (z - ⟪z, e⟫ • e) / (2 * d))) *
        ∫⁻ g in A (‖z - ⟪z, e⟫ • e‖ ^ 2), ENNReal.ofReal (Real.exp (κ * g ^ 2 / 2)) ∂g1 ∂(stdGaussian E) := by
    rw [← lintegral_indicator mB, lint_split he (mq.indicator mB)]
    refine lintegral_congr fun z => ?_
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator (mA _)]
    refine lintegral_congr fun g => ?_
    by_cases h : g ∈ A (‖z - ⟪z, e⟫ • e‖ ^ 2)
    · rw [indicator_of_mem h, indicator_of_mem ((hAB g z).mpr h), (dec g z).1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; rw [hκ]; field_simp; ring
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hAB g z).mp h')]
  rw [line (I0 η d) (Sh E (η ^ 2)) (Sh_meas _) (I0_meas η d) fun g z => by
      rw [I0_mem, ← (dec g z).2]; rfl,
    line (I1 η d) (Sh1 E η) (Sh1_meas _) (I1_meas η d) fun g z => by
      rw [I1_mem, ← (dec g z).2]; rfl]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  have := bump_g1 (κ := κ) h0 h1 d0 (sq_nonneg ‖z - ⟪z, e⟫ • e‖)
  have e1 : (κ - 1) * η * d / 2 - |κ - 1| * η ^ 2 * d = (n * (L - a) - d) * η / 2 - |n * (L - a) - d| * η ^ 2 := by rw [← k2, ← k1]; ring
  rwa [e1] at this

/-- **The larger likelihood** when there is a negative eigenvalue. -/
theorem neg_low [Nontrivial E] {L c y η K : ℝ} {s : Fin n → ℝ} (hn : 0 < n) (hM : ∀ v, |qs' t x v| ≤ M * ‖v‖ ^ 2)
    (h0 : 0 < η) (h1 : η ≤ 1 / 2) (hd : 2 * v4 ≤ (η ^ 2) ^ 2 * Module.finrank ℝ E)
    (hs : ∀ i, -1 < s i) (ht : ∀ i, t i = s i / (1 + s i)) (hK : ∀ i, |s i| ≤ K) (hηK : η * K ≤ 1 / 2)
    (ha : ¬ ∀ v, -(c / 2) * ‖v‖ ^ 2 ≤ ⟪Om L t x v, v⟫) (hy : ENNReal.ofReal (Real.exp (-y)) ≤ EV t x) :
    ENNReal.ofReal (Real.exp (-(∑ i, Real.log (1 + s i)) / 2 - y + η / 2 * (n * (L + c / 2) - Module.finrank ℝ E - ∑ i, s i) -
      η ^ 2 * (n * (K + 2 * K ^ 2) + 2 * M + Module.finrank ℝ E) - Real.log (32 / η ^ 2))) ≤ Wt η t x := by
  have dN : 0 < Module.finrank ℝ E := Module.finrank_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ) with hd'
  have d0 : 0 < d := by rw [hd']; exact_mod_cast dN
  have M0 : 0 ≤ M := by
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    have := (abs_nonneg _).trans (hM v); rw [hv] at this; linarith
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK ⟨0, hn⟩)
  -- the eigenvector
  obtain ⟨e, a, h⟩ := spec (Om L t x) (Om_symm L t x)
  obtain ⟨k, hk⟩ : ∃ k, a k < -(c / 2) := by
    by_contra! hc
    refine ha fun v => ?_
    rw [h, dg_inner, ← e.sum_sq_inner_right v, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)
  have hae : Om L t x (e k) = a k • e k := by
    rw [h, dg]
    simp [e.inner_eq_ite]
  have up := shell_up (η := η) hn (e.norm_eq_one k) hae h0 h1
  have η2 : η ^ 2 < 1 := by nlinarith
  have low := shell_low hM (pow_pos h0 2) η2 hd
  set q := n * (L - a k) - d with hq
  have q1 : n * (L + c / 2) - d ≤ q := by rw [hq]; nlinarith
  have q2 : |q| ≤ M + d := by
    have h3 := Om_quad hn L t x (e k)
    rw [hae, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one, mul_one] at h3
    have h4 := hM (e k)
    rw [h3, e.norm_eq_one, one_pow, mul_one] at h4
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos d0]; linarith
  -- the logarithms on the larger shell
  set S1 := ∑ i, Real.log (1 + s i) with hS1
  set S2 := ∑ i, s i with hS2
  have lg {ξ : E} (hξ : ξ ∈ Sh1 E η) : -S1 / 2 - η / 2 * S2 - η ^ 2 * (n * (K + 2 * K ^ 2)) ≤ (∑ i, Real.log (1 - ‖ξ‖ ^ 2 / d * t i)) / 2 := by
    obtain ⟨r1, r2⟩ : (1 + η - η ^ 2) * d ≤ ‖ξ‖ ^ 2 ∧ ‖ξ‖ ^ 2 ≤ (1 + η) * d := hξ
    set r := ‖ξ‖ ^ 2 / d with hr
    have r1' : 1 + η - η ^ 2 ≤ r := (le_div_iff₀ d0).mpr r1
    have r2' : r ≤ 1 + η := (div_le_iff₀ d0).mpr r2
    have one (i : Fin n) : -Real.log (1 + s i) - η * s i - 2 * (η ^ 2 * (K + 2 * K ^ 2)) ≤ Real.log (1 - r * t i) := by
      have p1 : 0 < 1 + s i := by linarith [hs i]
      set z := (r - 1) * s i with hz
      have r3 : 0 ≤ r - 1 := by nlinarith
      have z1 : |z| ≤ η * K := by rw [hz, abs_mul, abs_of_nonneg r3]; exact mul_le_mul (by linarith) (hK i) (abs_nonneg _) h0.le
      have z2 := (abs_le.mp (z1.trans hηK))
      have p2 : 0 < 1 - z := by linarith [z2.2]
      have e1 : 1 - r * t i = (1 + s i)⁻¹ * (1 - z) := by rw [ht, hz]; field_simp; ring
      rw [e1, Real.log_mul (inv_pos.mpr p1).ne' p2.ne', Real.log_inv]
      have l1 := Real.one_sub_inv_le_log_of_pos p2
      have l2 : -z - 2 * z ^ 2 ≤ 1 - (1 - z)⁻¹ := by
        have : 1 - (1 - z)⁻¹ - (-z - 2 * z ^ 2) = z ^ 2 * (1 - 2 * z) * (1 - z)⁻¹ := by field_simp; ring
        have : 0 ≤ z ^ 2 * (1 - 2 * z) * (1 - z)⁻¹ := mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [z2.2])) (inv_pos.mpr p2).le
        linarith
      have l3 : z ^ 2 ≤ η ^ 2 * K ^ 2 := by rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) z1 2
      have l4 : z ≤ η * s i + η ^ 2 * K := by
        have : z = η * s i + -((1 + η - r) * s i) := by rw [hz]; ring
        have h5 : |(1 + η - r) * s i| ≤ η ^ 2 * K := by rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul (by linarith) (hK i) (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp h5).1]
      nlinarith [mul_nonneg (sq_nonneg η) K0]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  -- combination
  have w1 : ENNReal.ofReal (Real.exp (-S1 / 2 - η / 2 * S2 - η ^ 2 * (n * (K + 2 * K ^ 2)))) *
      ∫⁻ ξ in Sh1 E η, ENNReal.ofReal (Real.exp (qs' t x ξ / (2 * d))) ∂(stdGaussian E) ≤ Wt η t x := by
    rw [Wt, ← lintegral_const_mul _ (((qs'_cont t x).div_const _).rexp).measurable.ennreal_ofReal]
    refine setLIntegral_mono' (Sh1_meas η) fun ξ hξ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add (lg hξ) le_rfl))
  refine le_trans ?_ ((mul_le_mul_right ((mul_le_mul_right ((mul_le_mul_right hy _).trans low) _).trans up) _).trans w1)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : η ^ 2 / 16 * (1 / 2) = Real.exp (-Real.log (32 / η ^ 2)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  have e2 : Real.exp (-S1 / 2 - η / 2 * S2 - η ^ 2 * (n * (K + 2 * K ^ 2))) * (η ^ 2 / 16 * Real.exp (q * η / 2 - |q| * η ^ 2) * (1 / 2 * Real.exp (-(η ^ 2 * M / 2)) * Real.exp (-y))) =
      Real.exp (-S1 / 2 - η / 2 * S2 - η ^ 2 * (n * (K + 2 * K ^ 2)) + -Real.log (32 / η ^ 2) + (q * η / 2 - |q| * η ^ 2) + -(η ^ 2 * M / 2) + -y) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, ← e1]; ring
  rw [e2]
  refine Real.exp_le_exp.mpr ?_
  have a1 := mul_le_mul_of_nonneg_left q1 h0.le
  have a2 := mul_le_mul_of_nonneg_right q2 (sq_nonneg η)
  have a3 : 0 ≤ η ^ 2 * M := by positivity
  linarith

end Full
