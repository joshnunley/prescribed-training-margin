import Full.Pol
/-! Comparison of the mass of two shells along a line. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The mean shell. -/
def I0 (η d D : ℝ) : Set ℝ := {g | |g ^ 2 + D - d| ≤ η ^ 2 * d}
/-- The larger shell. -/
def I1 (η d D : ℝ) : Set ℝ := {g | (1 + η - η ^ 2) * d ≤ g ^ 2 + D ∧ g ^ 2 + D ≤ (1 + η) * d}

theorem I0_mem {η d D g : ℝ} : g ∈ I0 η d D ↔ |g ^ 2 + D - d| ≤ η ^ 2 * d := Iff.rfl
theorem I1_mem {η d D g : ℝ} : g ∈ I1 η d D ↔ (1 + η - η ^ 2) * d ≤ g ^ 2 + D ∧ g ^ 2 + D ≤ (1 + η) * d := Iff.rfl
theorem I0_meas (η d D : ℝ) : MeasurableSet (I0 η d D) := measurableSet_le (f := fun g : ℝ => |g ^ 2 + D - d|) (by fun_prop) measurable_const
theorem I1_meas (η d D : ℝ) : MeasurableSet (I1 η d D) := (by fun_prop : Measurable fun g : ℝ => g ^ 2 + D) measurableSet_Icc

theorem bump {η d D k : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (hd : 0 < d) (hD : 0 ≤ D) :
    ENNReal.ofReal (η ^ 2 / 16 * Real.exp (k * η * d / 2 - |k| * η ^ 2 * d)) * ∫⁻ g in I0 η d D, ENNReal.ofReal (Real.exp (k * g ^ 2 / 2)) ≤
      ∫⁻ g in I1 η d D, ENNReal.ofReal (Real.exp (k * g ^ 2 / 2)) := by
  have sd := Real.sqrt_pos.mpr hd
  have sd2 := Real.sq_sqrt hd.le
  have e2 : η ^ 2 ≤ 1 / 4 := by nlinarith
  have m0 := I0_meas η d D
  have m1 := I1_meas η d D
  rcases (I0 η d D).eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he]; simp
  have hD2 : D ≤ (1 + η ^ 2) * d := by
    have := (abs_le.mp (I0_mem.mp hg)).2
    nlinarith [sq_nonneg g]
  -- sizes of the two sets
  have v0 : volume (I0 η d D) ≤ ENNReal.ofReal (4 * √d) := by
    have : I0 η d D ⊆ Icc (-(2 * √d)) (2 * √d) := fun g hg => by
      have := (abs_le.mp (I0_mem.mp hg)).2
      refine abs_le.mp (abs_le_of_sq_le_sq ?_ (by positivity))
      rw [mul_pow, sd2]; nlinarith
    refine (measure_mono this).trans ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set a := (1 + η - η ^ 2) * d - D with ha
  set b := (1 + η) * d - D with hb
  have a0 : 0 ≤ a := by nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : 0 ≤ 1 - 2 * η)) hd.le]
  have ab : b - a = η ^ 2 * d := by rw [ha, hb]; ring
  have ab' : a ≤ b := by nlinarith [mul_pos (pow_pos h0 2) hd]
  have v1 : ENNReal.ofReal (η ^ 2 * √d / 4) ≤ volume (I1 η d D) := by
    have : Icc √a √b ⊆ I1 η d D := fun g hg => by
      have g0 := (Real.sqrt_nonneg a).trans hg.1
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) hg.1 2
      have h3 := pow_le_pow_left₀ g0 hg.2 2
      rw [Real.sq_sqrt a0] at h2
      rw [Real.sq_sqrt (a0.trans ab')] at h3
      constructor <;> linarith
    refine le_trans ?_ (measure_mono this)
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have s1 : √b ≤ 2 * √d := by
      rw [show 2 * √d = √(4 * d) by rw [Real.sqrt_mul (by norm_num), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [hb]; nlinarith
    have s2 : √a ≤ √b := Real.sqrt_le_sqrt ab'
    have s3 : (√b - √a) * (√b + √a) = η ^ 2 * d := by
      have := Real.sq_sqrt a0
      have := Real.sq_sqrt (a0.trans ab')
      nlinarith
    have s4 : (√b - √a) * (√b + √a) ≤ (√b - √a) * (4 * √d) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr s2)
    rw [s3] at s4
    have : η ^ 2 * √d * √d ≤ 4 * (√b - √a) * √d := by nlinarith
    have := le_of_mul_le_mul_right this sd
    linarith
  -- pointwise comparison
  set ρ := Real.exp (k * η * d / 2 - |k| * η ^ 2 * d) with hρ
  have pt {g g' : ℝ} (h : g ∈ I0 η d D) (h' : g' ∈ I1 η d D) : ENNReal.ofReal ρ * ENNReal.ofReal (Real.exp (k * g ^ 2 / 2)) ≤ ENNReal.ofReal (Real.exp (k * g' ^ 2 / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    obtain ⟨x1, x2⟩ := abs_le.mp (I0_mem.mp h)
    obtain ⟨y1, y2⟩ := h'
    have z : |g' ^ 2 - g ^ 2 - η * d| ≤ 2 * η ^ 2 * d := by rw [abs_le]; constructor <;> nlinarith
    have w : |k * (g' ^ 2 - g ^ 2 - η * d)| ≤ |k| * (2 * η ^ 2 * d) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left z (abs_nonneg _)
    have := (abs_le.mp w).1
    linarith
  set q : ℝ → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (k * g ^ 2 / 2)) with hq
  have mq : Measurable q := by fun_prop
  have st1 {g : ℝ} (h : g ∈ I0 η d D) : ENNReal.ofReal ρ * q g * volume (I1 η d D) ≤ ∫⁻ g in I1 η d D, q g := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono mq fun g' h' => pt h h'
  have st2 : (ENNReal.ofReal ρ * volume (I1 η d D)) * ∫⁻ g in I0 η d D, q g ≤ (∫⁻ g in I1 η d D, q g) * volume (I0 η d D) := by
    rw [← lintegral_const_mul _ mq, ← setLIntegral_const (I0 η d D) (∫⁻ g in I1 η d D, q g)]
    exact setLIntegral_mono measurable_const fun g h => (le_of_eq (mul_right_comm _ _ _)).trans (st1 h)
  have c1 : ENNReal.ofReal (4 * √d) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have c2 : ENNReal.ofReal (4 * √d) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.mul_le_mul_iff_left c1 c2).mp ?_
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_left (mul_le_mul_right v1 (ENNReal.ofReal ρ)) (∫⁻ g in I0 η d D, q g)) (st2.trans (mul_le_mul_right v0 _)))
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ η ^ 2 / 16), show η ^ 2 * √d / 4 = η ^ 2 / 16 * (4 * √d) by ring, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ η ^ 2 / 16)]
  ring

/-- The same comparison for the Gaussian law. -/
theorem bump_g1 {η d D κ : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (hd : 0 < d) (hD : 0 ≤ D) :
    ENNReal.ofReal (η ^ 2 / 16 * Real.exp ((κ - 1) * η * d / 2 - |κ - 1| * η ^ 2 * d)) * ∫⁻ g in I0 η d D, ENNReal.ofReal (Real.exp (κ * g ^ 2 / 2)) ∂g1 ≤
      ∫⁻ g in I1 η d D, ENNReal.ofReal (Real.exp (κ * g ^ 2 / 2)) ∂g1 := by
  have e {s : Set ℝ} (hs : MeasurableSet s) : ∫⁻ g in s, ENNReal.ofReal (Real.exp (κ * g ^ 2 / 2)) ∂g1 =
      ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ∫⁻ g in s, ENNReal.ofReal (Real.exp ((κ - 1) * g ^ 2 / 2)) := by
    rw [g1, gaussianReal_of_var_ne_zero _ one_ne_zero, restrict_withDensity hs, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun g => ?_
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e (I0_meas _ _ _), e (I1_meas _ _ _), mul_left_comm]
  exact mul_le_mul_right (bump h0 h1 hd hD) _

end Full
