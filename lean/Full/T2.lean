import Full.Mono
/-! The transport inequality for the Gaussian law on the line, for continuous positive densities. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The Gaussian density. -/
abbrev ph : ℝ → ℝ := gaussianPDFReal 0 1

theorem ph_eq (x : ℝ) : ph x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal_def]

theorem ph_pos (x : ℝ) : 0 < ph x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem ph_cont : Continuous ph := by
  have : ph = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext ph_eq
  rw [this]; fun_prop

theorem ph_deriv (x : ℝ) : HasDerivAt ph (-x * ph x) x := by
  have : ph = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext ph_eq
  rw [this]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const 2)
    convert! this using 1; simp; ring
  convert! (h1.exp.const_mul (√(2 * Real.pi))⁻¹) using 1
  ring

theorem ph_pd : Pd ph := ⟨ph_cont, ph_pos, integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

theorem g1_mp : g1 = mp ph := gaussianReal_of_var_ne_zero 0 one_ne_zero

theorem g1_vol {f : ℝ → ℝ} : ∫ x, f x ∂g1 = ∫ x, ph x * f x := by
  rw [g1, integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl

theorem g1_intble {f : ℝ → ℝ} : Integrable f g1 ↔ Integrable fun x => ph x * f x := by
  rw [g1_mp, mp, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (ph_pos x).le, smul_eq_mul]

theorem exp_quarter : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) g1 := by
  rw [g1_intble]
  have := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1 / 4)).const_mul (√(2 * Real.pi))⁻¹
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [ph_eq, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Bound for second moments through the entropy. -/
def ec : ℝ := 4 * ∫ x, Real.exp (x ^ 2 / 4) ∂g1

variable {f : ℝ → ℝ}

theorem ent_sq (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x) (hk : Integrable (fun x => klFun (f x)) g1) :
    Integrable (fun x => f x * x ^ 2) g1 ∧ ∫ x, f x * x ^ 2 ∂g1 ≤ 4 * ∫ x, klFun (f x) ∂g1 + ec := by
  have key (x : ℝ) : f x * x ^ 2 ≤ 4 * klFun (f x) + 4 * Real.exp (x ^ 2 / 4) := by
    have := kl_ge (f0 x) (x ^ 2 / 4); linarith
  have i := (hk.const_mul 4).fun_add (exp_quarter.const_mul 4)
  have j : Integrable (fun x => f x * x ^ 2) g1 := i.mono' (by fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (mul_nonneg (f0 x) (sq_nonneg x))]; exact key x)
  refine ⟨j, (integral_mono j i key).trans (le_of_eq ?_)⟩
  rw [integral_add (hk.const_mul 4) (exp_quarter.const_mul 4), integral_const_mul, integral_const_mul, ec]

/-- **Transport inequality on the line** for a continuous positive density: the increasing map from the Gaussian law. -/
theorem t2 (cf : Continuous f) (f0 : ∀ x, 0 < f x) (f1 : ∫ x, f x ∂g1 = 1) (hk : Integrable (fun x => klFun (f x)) g1) :
    Pd (fun x => ph x * f x) ∧ Integrable (fun x => (tm ph (fun x => ph x * f x) x - x) ^ 2) g1 ∧
      ∫ x, (tm ph (fun x => ph x * f x) x - x) ^ 2 ∂g1 ≤ 2 * ∫ x, klFun (f x) ∂g1 := by
  have hf : Integrable f g1 := by
    by_contra h'; rw [integral_undef h'] at f1; exact zero_ne_one f1
  have hq : Pd (fun x => ph x * f x) := ⟨ph_cont.mul cf, fun x => mul_pos (ph_pos x) (f0 x), by rw [← g1_vol, f1]⟩
  set q := fun x => ph x * f x with hqd
  set T := tm ph q with hT
  have cT : Continuous T := ph_pd.tm_cont hq
  have law : g1.map T = mp q := by rw [g1_mp]; exact ph_pd.tm_law hq
  have dens : mp q = g1.withDensity fun x => ENNReal.ofReal (f x) := by
    rw [g1_mp, mp, mp, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1; funext x
    rw [hqd, Pi.mul_apply, ENNReal.ofReal_mul (ph_pos x).le]
  have push {g : ℝ → ℝ} (mg : Measurable g) (ig : Integrable (fun x => f x * g x) g1) :
      Integrable (fun x => g (T x)) g1 ∧ ∫ x, g (T x) ∂g1 = ∫ x, f x * g x ∂g1 := by
    have h1 : Integrable g (mp q) := by
      rw [dens, integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine ig.congr (Eventually.of_forall fun x => ?_)
      simp only [ENNReal.toReal_ofReal (f0 x).le, smul_eq_mul]
    have h2 := h1
    rw [← law] at h2
    refine ⟨h2.comp_measurable cT.measurable, ?_⟩
    rw [← integral_map cT.measurable.aemeasurable h2.aestronglyMeasurable, law, dens,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (f0 x).le, smul_eq_mul]
  obtain ⟨i2, -⟩ := ent_sq cf.measurable (fun x => (f0 x).le) hk
  have T2 := (push (g := fun x => x ^ 2) (by fun_prop) i2).1
  have x2 : Integrable (fun x : ℝ => x ^ 2) g1 := by
    have := norm_sq_int (E := ℝ)
    rw [std_real] at this
    simpa using this
  have D2 : Integrable (fun x => (T x - x) ^ 2) g1 := by
    refine ((T2.const_mul 2).fun_add (x2.const_mul 2)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (T x + x)]
  have il : Integrable (fun x => f x * Real.log (f x)) g1 := by
    refine ((hk.fun_add hf).sub (integrable_const 1)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, klFun]; ring
  obtain ⟨iL, eL⟩ := push (g := fun x => Real.log (f x)) (by fun_prop) il
  have eL' : ∫ x, Real.log (f (T x)) ∂g1 = ∫ x, klFun (f x) ∂g1 := by
    have h1 : ∫ x, klFun (f x) ∂g1 = ∫ x, (f x * Real.log (f x) + (1 - f x)) ∂g1 := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [klFun]; ring
    rw [eL, h1, integral_add il (int_sub (integrable_const 1) hf), integral_sub (integrable_const _) hf, f1]; simp
  have D1 : Integrable (fun x => |T x - x|) g1 := by
    refine ((integrable_const (1:ℝ)).fun_add D2).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_abs (T x - x), sq_nonneg (|T x - x| - 1), abs_nonneg (T x - x)]
  refine ⟨hq, D2, ?_⟩
  have dT (x : ℝ) : HasDerivAt T (ph x / q (T x)) x := ph_pd.tm_deriv hq x
  set T' := fun x => ph x / q (T x) with hT'
  have T'0 (x : ℝ) : 0 < T' x := div_pos (ph_pos x) (hq.pos _)
  have cT' : Continuous T' := ph_cont.div (hq.cont.comp cT) fun x => (hq.pos _).ne'
  -- pointwise inequality
  have pw (x : ℝ) : (T x - x) ^ 2 / 2 + (x * (T x - x) + (1 - T' x)) ≤ Real.log (f (T x)) := by
    have e1 : f (T x) = ph x / (ph (T x) * T' x) := by
      have := (ph_pos (T x)).ne'
      have := (ph_pos x).ne'
      have := (f0 (T x)).ne'
      simp only [hT', hqd]; field_simp
    have e2 (y : ℝ) : Real.log (ph y) = Real.log (√(2 * Real.pi))⁻¹ + -y ^ 2 / 2 := by
      rw [ph_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    rw [e1, Real.log_div (ph_pos x).ne' (mul_pos (ph_pos _) (T'0 x)).ne', Real.log_mul (ph_pos _).ne' (T'0 x).ne', e2, e2]
    have := Real.log_le_sub_one_of_pos (T'0 x)
    nlinarith
  have dB (x : ℝ) : HasDerivAt (fun x => (T x - x) * ph x) ((T' x - 1) * ph x + (T x - x) * (-x * ph x)) x :=
    ((dT x).sub (hasDerivAt_id x)).mul (ph_deriv x)
  set b := fun x => (T x - x) * ph x with hb
  set b' := fun x => (T' x - 1) * ph x + (T x - x) * (-x * ph x) with hb'
  have cph := ph_cont
  have cb' : Continuous b' := by fun_prop
  have cL : Continuous fun x => ph x * Real.log (f (T x)) :=
    ph_cont.mul ((cf.comp cT).log fun x => (f0 _).ne')
  have cS : Continuous fun x => ph x * ((T x - x) ^ 2) := by fun_prop
  have part (R : ℝ) (hR : 0 ≤ R) : (∫ x in -R..R, ph x * (T x - x) ^ 2) / 2 ≤ (∫ x in -R..R, ph x * Real.log (f (T x))) + (ph R * |T R - R| + ph (-R) * |T (-R) - -R|) := by
    have h1 : ∫ x in -R..R, b' x = b R - b (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dB x) (cb'.intervalIntegrable _ _)
    have h2 : ∫ x in -R..R, (ph x * (T x - x) ^ 2 / 2 - b' x) ≤ ∫ x in -R..R, ph x * Real.log (f (T x)) := by
      refine intervalIntegral.integral_mono_on (by linarith) ((by fun_prop : Continuous _).intervalIntegrable _ _) (cL.intervalIntegrable _ _) fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (pw x) (ph_pos x).le
      simp only [hb']; linarith
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => ph x * (T x - x) ^ 2 / 2).intervalIntegrable _ _) (cb'.intervalIntegrable _ _),
      intervalIntegral.integral_div, h1] at h2
    have h3 : b R ≤ ph R * |T R - R| := by
      simp only [hb]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (ph_pos _).le
    have h4 : -b (-R) ≤ ph (-R) * |T (-R) - -R| := by
      simp only [hb]; rw [mul_comm, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (ph_pos _).le
    linarith
  rw [← eL', g1_vol, g1_vol]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have l1 := intervalIntegral_tendsto_integral (g1_intble.mp D2) tendsto_neg_atTop_atBot tendsto_id
  have l2 := intervalIntegral_tendsto_integral (g1_intble.mp iL) tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((l1.eventually (lt_mem_nhds (sub_lt_self _ (by positivity : 0 < ε / 4)))).and
    (l2.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < ε / 8)))))
  obtain ⟨R, hR, hB⟩ := far (g1_intble.mp D1) (by positivity : 0 < ε / 8) (max R₀ 0)
  obtain ⟨h1, h2⟩ := hR₀ R ((le_max_left _ _).trans hR)
  have h3 := part R ((le_max_right _ _).trans hR)
  simp only [id] at h1 h2
  linarith

end Full
