import Full.Sec2
/-! The channel whose likelihood is a Gaussian density with a random variance. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem wd_pos (b x : ℝ) : 0 < wd b x := Real.exp_pos _

theorem wd_int {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (mf : Measurable f) :
    (Integrable (fun x => wd b x * f x) g1 ↔ Integrable (fun x => f (b * x)) g1) ∧ ∫ x, wd b x * f x ∂g1 = ∫ x, f (b * x) ∂g1 := by
  have m1 := wd_meas b
  have mb : Measurable fun x : ℝ => b * x := by fun_prop
  have h1 := scale_law hb
  have e1 (x : ℝ) : (ENNReal.ofReal (wd b x)).toReal = wd b x := ENNReal.toReal_ofReal (wd_pos b x).le
  constructor
  · have h2 := integrable_map_measure (μ := g1) (f := fun x => b * x) (g := f) mf.aestronglyMeasurable mb.aemeasurable
    rw [h1, integrable_withDensity_iff_integrable_smul' m1.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
    simp_rw [e1, smul_eq_mul] at h2
    exact h2
  · have h2 := integral_map (μ := g1) (φ := fun x => b * x) (f := f) mb.aemeasurable mf.aestronglyMeasurable
    rw [h1, integral_withDensity_eq_integral_toReal_smul m1.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)] at h2
    simp_rw [e1, smul_eq_mul] at h2
    exact h2

theorem wd_one {b : ℝ} (hb : 0 < b) : Integrable (wd b) g1 ∧ ∫ x, wd b x ∂g1 = 1 := by
  have := wd_int hb (f := fun _ => 1) measurable_const
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
  exact ⟨this.1.mpr (integrable_const _), this.2⟩

theorem g1_mgf (t : ℝ) : ∫ x, Real.exp (t * x) ∂g1 = Real.exp (t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id] at this
  rw [this]; congr 1; simp

/-- Gaussian integral of a quadratic exponential. -/
theorem quad_exp {b : ℝ} (hb : 0 < b) (k : ℝ) : ∫ x, Real.exp ((1 - (b ^ 2)⁻¹) * x ^ 2 / 2 + k * x) ∂g1 = b * Real.exp (k ^ 2 * b ^ 2 / 2) := by
  have h := (wd_int hb (f := fun x => Real.exp (k * x)) (by fun_prop)).2
  have e1 (x : ℝ) : wd b x * Real.exp (k * x) = b⁻¹ * Real.exp ((1 - (b ^ 2)⁻¹) * x ^ 2 / 2 + k * x) := by
    have : b⁻¹ = Real.exp (-Real.log b) := by rw [Real.exp_neg, Real.exp_log hb]
    rw [this, wd, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [e1, ← mul_assoc] at h
  rw [integral_const_mul, g1_mgf, inv_mul_eq_iff_eq_mul₀ hb.ne'] at h
  rw [h]; congr 2; ring

theorem mix_pos {x q : ℝ} (hx : -1 < x) (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 < 1 + q * x := by
  rcases le_total 0 x with h | h
  · nlinarith [mul_nonneg h0 h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h)]

/-- Smoothing of the density. -/
theorem gm_wd {x q : ℝ} (hx : -1 < x) (h0 : 0 ≤ q) (h1 : q ≤ 1) (y : ℝ) : gm (wd √(1 + x)) q (√q * y) = wd √(1 + q * x) y := by
  have x1 : 0 < 1 + x := by linarith
  have x2 : 0 < 1 + q * x := mix_pos hx h0 h1
  have s1 : √q ^ 2 = q := Real.sq_sqrt h0
  have s2 : √(1 - q) ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  set b := √((1 + x) / (1 + q * x)) with hb
  have b0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have b2 : b ^ 2 = (1 + x) / (1 + q * x) := Real.sq_sqrt (by positivity)
  have bi : 1 - (b ^ 2)⁻¹ = x / (1 + x) * (1 - q) := by rw [b2, inv_div]; field_simp; ring
  have h := quad_exp b0 (x / (1 + x) * (√q * y) * √(1 - q))
  have e (z : ℝ) : wd √(1 + x) (√q * y + √(1 - q) * z) = Real.exp (-Real.log √(1 + x) + x / (1 + x) * (q * y ^ 2) / 2) *
      Real.exp ((1 - (b ^ 2)⁻¹) * z ^ 2 / 2 + x / (1 + x) * (√q * y) * √(1 - q) * z) := by
    rw [bi, wd, ← Real.exp_add, Real.sq_sqrt x1.le]
    congr 1
    have : (√q * y + √(1 - q) * z) ^ 2 = q * y ^ 2 + 2 * (√q * y) * √(1 - q) * z + (1 - q) * z ^ 2 := by linear_combination y ^ 2 * s1 + z ^ 2 * s2
    rw [this]; field_simp; ring
  rw [gm]
  simp_rw [e]
  rw [integral_const_mul, h, wd, Real.sq_sqrt x2.le]
  have lb : b = Real.exp (Real.log √(1 + x) - Real.log √(1 + q * x)) := by
    rw [Real.exp_sub, Real.exp_log (Real.sqrt_pos.mpr x1), Real.exp_log (Real.sqrt_pos.mpr x2), hb, Real.sqrt_div x1.le]
  nth_rw 1 [lb]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have : (x / (1 + x) * (√q * y) * √(1 - q)) ^ 2 = (x / (1 + x)) ^ 2 * (q * y ^ 2) * (1 - q) := by linear_combination (x / (1 + x)) ^ 2 * y ^ 2 * (√(1 - q) ^ 2 * s1 + q * s2)
  have e3 : x / (1 + x) * (q * y ^ 2) / 2 + (x / (1 + x)) ^ 2 * (q * y ^ 2) * (1 - q) * ((1 + x) / (1 + q * x)) / 2 = y ^ 2 / 2 - y ^ 2 / (2 * (1 + q * x)) := by
    have n1 := x1.ne'
    have n2 := x2.ne'
    generalize hD : 1 + q * x = D at n2
    have : D - 1 = q * x := by rw [← hD]; ring
    field_simp
    linear_combination (y ^ 2 * (x * q - 1 - x)) * this
  rw [this, b2]; linear_combination e3

/-- Relative entropy of a centered Gaussian law. -/
theorem kl_wd {x : ℝ} (hx : -1 < x) : Integrable (fun y => klFun (wd √(1 + x) y)) g1 ∧ ∫ y, klFun (wd √(1 + x) y) ∂g1 = (x - Real.log (1 + x)) / 2 := by
  have x1 : 0 < 1 + x := by linarith
  set b := √(1 + x) with hb
  have b0 : 0 < b := Real.sqrt_pos.mpr x1
  have b2 : b ^ 2 = 1 + x := Real.sq_sqrt x1.le
  set g : ℝ → ℝ := fun y => -Real.log b + y ^ 2 / 2 - y ^ 2 / (2 * b ^ 2) with hg
  have mg : Measurable g := by fun_prop
  have eg (y : ℝ) : g (b * y) = -Real.log b + x / 2 * y ^ 2 := by simp only [hg]; field_simp; rw [b2]; ring
  have i1 : Integrable (fun y : ℝ => -Real.log b + x / 2 * y ^ 2) g1 := (integrable_const _).add (g1_sq_int.const_mul _)
  obtain ⟨j1, j2⟩ := wd_int b0 mg
  have j3 := j1.mpr (by simp_rw [eg]; exact i1)
  obtain ⟨o1, o2⟩ := wd_one b0
  have e (y : ℝ) : klFun (wd b y) = wd b y * g y + 1 - wd b y := by rw [klFun, wd, Real.log_exp]
  simp_rw [e]
  have j4 : Integrable (fun y => wd b y * g y + 1) g1 := j3.add (integrable_const 1)
  refine ⟨j4.sub o1, ?_⟩
  rw [integral_sub j4 o1, integral_add j3 (integrable_const 1), j2, o2]
  simp_rw [eg]
  rw [integral_add (integrable_const _) (g1_sq_int.const_mul _), integral_const_mul, g1_sq, hb, Real.log_sqrt x1.le]
  simp only [integral_const, probReal_univ, smul_eq_mul]
  ring

/-- The elementary inequality behind the second order condition. -/
theorem log_quad {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {y : ℝ} (hy : -q ≤ y) : y - Real.log (1 + y) ≤ y ^ 2 / q ^ 2 * (-q - Real.log (1 - q)) := by
  have ser (z : ℝ) (hz : |z| < 1) : HasSum (fun n : ℕ => z ^ (n + 2) / (n + 2)) (-z - Real.log (1 - z)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hz
    have h2 := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one] at h2
    convert! h2 using 1
    · funext n; push_cast; ring
    · simp; ring
  have sq := ser q (by rw [abs_of_pos h0]; exact h1)
  have K : q ^ 2 / 2 ≤ -q - Real.log (1 - q) := by
    have := le_hasSum sq 0 (fun n _ => by positivity)
    simpa using this
  rcases le_total 0 y with h | h
  · have a1 := Real.le_log_one_add_of_nonneg h
    have a2 : y - 2 * y / (y + 2) ≤ y ^ 2 / 2 := by
      rw [sub_le_iff_le_add, div_add_div _ _ two_ne_zero (by linarith), le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg h (sq_nonneg y)]
    have a3 := mul_le_mul_of_nonneg_left K (by positivity : 0 ≤ y ^ 2 / q ^ 2)
    have a4 : y ^ 2 / q ^ 2 * (q ^ 2 / 2) = y ^ 2 / 2 := by field_simp
    linarith
  · have hz : |-y| < 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have sy := ser (-y) hz
    rw [neg_neg, sub_neg_eq_add] at sy
    refine hasSum_le (fun n => ?_) sy (sq.mul_left (y ^ 2 / q ^ 2))
    have b1 : (-y) ^ n ≤ q ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have b2 : y ^ 2 / q ^ 2 * (q ^ (n + 2) / (n + 2)) = y ^ 2 * q ^ n / (n + 2) := by rw [pow_add]; field_simp
    rw [b2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [pow_add, neg_sq, mul_comm]
    exact mul_le_mul_of_nonneg_left b1 (sq_nonneg _)

/-- Density of the row for the mark `x`: the variance along the direction is `1 + x`. -/
def qh (x : ℝ) : ℝ → ℝ := wd √(1 + x)

theorem qh_meas : Measurable (Function.uncurry qh) := by unfold Function.uncurry qh wd; fun_prop

/-- The channel with variances `1 + x`, where `x` has law `τ`. -/
theorem quad_chan {τ : Measure ℝ} [IsProbabilityMeasure τ] (h : ∀ᵐ x ∂τ, -1 < x) (hi : Integrable (fun x => x) τ) (hl : Integrable (fun x => Real.log (1 + x)) τ) : Chan τ qh := by
  have h2 : ∀ᵐ p ∂(τ.prod g1), -1 < p.1 := Measure.quasiMeasurePreserving_fst.ae h
  have ig : Integrable (fun p : ℝ × ℝ => qh p.1 p.2) (τ.prod g1) := by
    rw [integrable_prod_iff (f := fun p : ℝ × ℝ => qh p.1 p.2) qh_meas.aestronglyMeasurable]
    have o (x : ℝ) (hx : -1 < x) := wd_one (b := √(1 + x)) (Real.sqrt_pos.mpr (by linarith))
    refine ⟨h.mono fun x hx => (o x hx).1, ?_⟩
    refine (integrable_const (1:ℝ)).congr (h.mono fun x hx => ?_)
    have : ∀ y, ‖qh x y‖ = wd √(1 + x) y := fun y => Real.norm_of_nonneg (wd_pos _ _).le
    simp_rw [this]
    exact (o x hx).2.symm
  refine ⟨inferInstance, qh_meas, fun m x => (wd_pos _ _).le, ?_, ?_⟩
  · rw [integral_prod _ ig]
    have : ∫ x, ∫ y, qh x y ∂g1 ∂τ = ∫ x, (1:ℝ) ∂τ := integral_congr_ae (h.mono fun x hx => (wd_one (Real.sqrt_pos.mpr (by linarith))).2)
    refine this.trans ?_
    simp
  · rw [integrable_prod_iff (f := fun p : ℝ × ℝ => klFun (qh p.1 p.2)) (measurable_klFun.comp qh_meas).aestronglyMeasurable]
    refine ⟨h.mono fun x hx => (kl_wd hx).1, ?_⟩
    refine ((hi.sub hl).div_const 2).congr (h.mono fun x hx => ?_)
    have : ∀ y, ‖klFun (qh x y)‖ = klFun (wd √(1 + x) y) := fun y => Real.norm_of_nonneg (klFun_nonneg (wd_pos _ _).le)
    simp_rw [this]
    exact (kl_wd hx).2.symm

/-- **The potential of this channel is nonpositive** when the second moment of the marks is at most the ratio. -/
theorem quad_pot {τ : Measure ℝ} [IsProbabilityMeasure τ] {l : ℝ} (h : ∀ᵐ x ∂τ, -1 < x) (h2 : Integrable (fun x => x ^ 2) τ)
    (hm : ∫ x, x ^ 2 ∂τ ≤ l) {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) : Jp (Psi τ qh) l 0 q ≤ 0 := by
  have e : Psi τ qh q = ∫ x, (q * x - Real.log (1 + q * x)) / 2 ∂τ := by
    refine integral_congr_ae (h.mono fun x hx => ?_)
    simp only [qh]
    simp_rw [gm_wd hx hq.1 hq.2.le]
    exact (kl_wd (by linarith [mix_pos hx hq.1 hq.2.le])).2
  rcases hq.1.eq_or_lt with h0 | h0
  · rw [Jp, e, ← h0]; simp
  set k := -q - Real.log (1 - q) with hk
  have k0 : 0 ≤ k := by
    have := Real.log_le_sub_one_of_pos (by linarith [hq.2] : 0 < 1 - q); linarith
  have b : ∫ x, (q * x - Real.log (1 + q * x)) / 2 ∂τ ≤ ∫ x, k / 2 * x ^ 2 ∂τ := by
    refine integral_mono_of_nonneg (h.mono fun x hx => ?_) (h2.const_mul _) (h.mono fun x hx => ?_)
    · have := Real.log_le_sub_one_of_pos (mix_pos hx hq.1 hq.2.le)
      simp only [Pi.zero_apply]; linarith
    · have := log_quad h0 hq.2 (y := q * x) (by nlinarith)
      have e2 : (q * x) ^ 2 / q ^ 2 * (-q - Real.log (1 - q)) = x ^ 2 * k := by rw [← hk]; field_simp
      rw [e2] at this
      simp only; linarith
  rw [integral_const_mul] at b
  rw [Jp, e]
  have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ k / 2)
  have e3 : l / 2 * (q + Real.log (1 - q) + 0 * q) = -(k / 2 * l) := by rw [hk]; ring
  rw [e3]; linarith

/-- The entropy of the rows is small in the proportional limit. -/
theorem quad_ent {τ : Measure ℝ} [IsProbabilityMeasure τ] {l : ℝ} (hl : 0 < l) (ch : Chan τ qh) (h : ∀ᵐ x ∂τ, -1 < x) (h2 : Integrable (fun x => x ^ 2) τ)
    (hm : ∫ x, x ^ 2 ∂τ ≤ l) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, At ch (sphU (Ed k.1)) k.2 0 ≤ ε * k.2 := by
  have h3 := At_lim ch hl le_rfl
  obtain ⟨q, hq, -, e⟩ := jm_ex ch.psi_cont ch.psi_mono hl (le_refl (0:ℝ))
  have h4 : Jm (Psi τ qh) l 0 < ε := by rw [e]; exact (quad_pot h h2 hm hq).trans_lt hε
  filter_upwards [h3.eventually (eventually_lt_nhds h4), Rg.pos] with k h5 h6
  rw [sst_zero, div_lt_iff₀ h6] at h5
  exact h5.le

end Full
