import Full.Fh5
/-! **The logistic link** has a unique maximizer and satisfies condition (24). -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f h ℓ F : ℝ → ℝ} {K L t s s' θ q c b b' : ℝ}

/-- **Monotone averages under the Gaussian kernel**: a covariance inequality. -/
theorem rwt_mono {M : Measure ℝ} [IsProbabilityMeasure M] (hq : 0 < q) (hc : 0 ≤ c) (hb : b ≤ b') {ψ : ℝ → ℝ} (mo : Monotone ψ) (iψ : Integrable ψ M) :
    (∫ y, ψ y * gex q (b - c * y) ∂M) * ∫ y, gex q (b' - c * y) ∂M ≤ (∫ y, ψ y * gex q (b' - c * y) ∂M) * ∫ y, gex q (b - c * y) ∂M := by
  have mg := gex_cont q
  have i0 (b : ℝ) : Integrable (fun y => gex q (b - c * y)) M := Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (gex_pos _ _).le]; exact gex_le hq _)
  have i1 (b : ℝ) : Integrable (fun y => ψ y * gex q (b - c * y)) M := iψ.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (gex_pos _ _).le]; exact gex_le hq _)
  have p (F G : ℝ → ℝ) := integral_prod_mul (μ := M) (ν := M) F G
  have j1 := (i1 b').mul_prod (i0 b)
  have j2 := (i1 b).mul_prod (i0 b')
  have j3 := (i0 b').mul_prod (i1 b)
  have j4 := (i0 b).mul_prod (i1 b')
  have k := integral_nonneg (μ := M.prod M) (f := fun y : ℝ × ℝ => (ψ y.1 - ψ y.2) * (gex q (b' - c * y.1) * gex q (b - c * y.2) - gex q (b - c * y.1) * gex q (b' - c * y.2))) fun y => by
    have e : (b' - c * y.1) ^ 2 + (b - c * y.2) ^ 2 - ((b - c * y.1) ^ 2 + (b' - c * y.2) ^ 2) = -(2 * (c * (b' - b) * (y.1 - y.2))) := by ring
    have g (u v : ℝ) : gex q u * gex q v = Real.exp (-(u ^ 2 + v ^ 2) / (2 * q)) := by unfold gex; rw [← Real.exp_add]; congr 1; ring
    have cb : 0 ≤ c * (b' - b) := mul_nonneg hc (by linarith)
    simp only [Pi.zero_apply, g]
    rcases le_total y.1 y.2 with l | l
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mo l)) (sub_nonpos.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))))
      have := mul_nonneg cb (sub_nonneg.mpr l)
      linarith
    · refine mul_nonneg (sub_nonneg.mpr (mo l)) (sub_nonneg.mpr (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))))
      have := mul_nonneg cb (sub_nonneg.mpr l)
      linarith
  have e (y : ℝ × ℝ) : (ψ y.1 - ψ y.2) * (gex q (b' - c * y.1) * gex q (b - c * y.2) - gex q (b - c * y.1) * gex q (b' - c * y.2)) =
      (ψ y.1 * gex q (b' - c * y.1) * gex q (b - c * y.2) - ψ y.1 * gex q (b - c * y.1) * gex q (b' - c * y.2)) - (gex q (b' - c * y.1) * (ψ y.2 * gex q (b - c * y.2)) - gex q (b - c * y.1) * (ψ y.2 * gex q (b' - c * y.2))) := by ring
  have k1 : Integrable (fun y : ℝ × ℝ => ψ y.1 * gex q (b' - c * y.1) * gex q (b - c * y.2) - ψ y.1 * gex q (b - c * y.1) * gex q (b' - c * y.2)) (M.prod M) := j1.sub j2
  have k2 : Integrable (fun y : ℝ × ℝ => gex q (b' - c * y.1) * (ψ y.2 * gex q (b - c * y.2)) - gex q (b - c * y.1) * (ψ y.2 * gex q (b' - c * y.2))) (M.prod M) := j3.sub j4
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub k1 k2, integral_sub j1 j2, integral_sub j3 j4,
    p (fun y => ψ y * gex q (b' - c * y)) fun y => gex q (b - c * y), p (fun y => ψ y * gex q (b - c * y)) fun y => gex q (b' - c * y),
    p (fun y => gex q (b' - c * y)) fun y => ψ y * gex q (b - c * y), p (fun y => gex q (b - c * y)) fun y => ψ y * gex q (b' - c * y)] at k
  linarith

/-- The semigroup property of smoothing. -/
theorem hsd_semi (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (s0 : 0 < s) (h : s ≤ s') (h1 : s' ≤ 1) (b : ℝ) : hsd (hsd f s') (s / s') b = hsd f s b := by
  have s0' := s0.trans_le h
  have d1 : s / s' ≤ 1 := (div_le_one s0').mpr h
  have sq : (√s' * √(1 - s / s')) ^ 2 + √(1 - s') ^ 2 = √(1 - s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt s0'.le, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; field_simp; ring
  have k := g1_sum sq (f := fun x => f (√s * b + x)) (by fun_prop) (B := B) fun x => hB _
  unfold hsd
  rw [k]
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun w => ?_))
  simp only
  have : √s' * √(s / s') = √s := by rw [← Real.sqrt_mul s0'.le, mul_div_cancel₀ _ s0'.ne']
  congr 1
  rw [mul_add, ← mul_assoc, this]; ring

namespace Lcv
variable (V : Lcv f ℓ K) (C : Cls f)
include V C

/-- Averages under the kernel as quotients of smoothed functions. -/
theorem rat (s0 : 0 < s) (s1 : s < 1) {ψ : ℝ → ℝ} (mo : Monotone ψ) (iψ : Integrable ψ (mlw f)) : Monotone fun b => hsd (fun x => ψ x * f x) s b / hsd f s b := by
  have := C.mlw_prob
  intro b b' hb
  have q0 : 0 < 1 - s := by linarith
  have k (b : ℝ) : 0 < kq (1 - s) / kq 1 * Real.exp (b ^ 2 / 2) := mul_pos (div_pos (kq_pos q0) (kq_pos one_pos)) (Real.exp_pos _)
  have e (b : ℝ) : hsd (fun x => ψ x * f x) s b = kq (1 - s) / kq 1 * Real.exp (b ^ 2 / 2) * ∫ y, ψ y * gex (1 - s) (b - √s * y) ∂(mlw f) := gm_chg C s0.le s1 mo.measurable b
  have e0 (b : ℝ) : hsd f s b = kq (1 - s) / kq 1 * Real.exp (b ^ 2 / 2) * ∫ y, gex (1 - s) (b - √s * y) ∂(mlw f) := by rw [hsd_eq C s0.le s1, zm_chg]
  have z (b : ℝ) : 0 < ∫ y, gex (1 - s) (b - √s * y) ∂(mlw f) := by
    have h := V.hpos s b
    rw [e0] at h
    exact pos_of_mul_pos_right h (k b).le
  simp only
  rw [e, e, e0, e0, mul_div_mul_left _ _ (k b).ne', mul_div_mul_left _ _ (k b').ne', div_le_div_iff₀ (z b) (z b')]
  exact rwt_mono q0 (Real.sqrt_nonneg s) hb mo iψ

theorem up (s0 : 0 < s) (s1 : s < 1) : Monotone fun b => fsd f s b + s / (1 - s) * b := by
  have := C.mlw_prob
  have r := V.rat C s0 s1 (ψ := fun x => x) monotone_id (C.mlw_L2.integrable one_le_two)
  have st := Real.sqrt_pos.mpr s0
  have k : 0 < s / (1 - s) := div_pos s0 (by linarith)
  have e (b : ℝ) : fsd f s b + s / (1 - s) * b = s / (1 - s) * (hsd (fun x => x * f x) s b / hsd f s b / √s) := by
    have := phs_rc C s0 s1 b
    rw [fsd_eq C s0.le s1, ← this]
    have : Rc (U1 f) s () b = hsd (fun x => x * f x) s b / hsd f s b := rfl
    rw [this]; ring
  intro b b' hb
  simp only [e]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (r hb) st.le) k.le

/-- **Smoothing keeps the class.** -/
theorem smo (s0 : 0 < s) (s1 : s < 1) : Lcv (hsd f s) (fsd f s) K where
  pos := V.hpos s
  bd b := by
    have := integral_mono (ln_ib V.cont.measurable V.abd (√s * b) √(1 - s)) (integrable_const K) fun z => V.bd _
    simpa [hsd] using this
  lb b := by
    have a := ln_ib V.cont.measurable V.abd (√s * b) √(1 - s)
    have p := V.hpos s b
    have h : |hsd (fun x => f x * ℓ x) s b| ≤ K * hsd f s b := by
      refine abs_integral_le_integral_abs.trans ?_
      unfold hsd
      rw [← integral_const_mul]
      refine integral_mono (ln_ib V.dm V.dbd _ _).abs (a.const_mul K) fun z => ?_
      simp only
      rw [abs_mul, abs_of_pos (V.pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (V.lb _) (V.pos _).le
    rw [V.hfsd, abs_div, abs_of_pos p, div_le_iff₀ p, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr s1.le)).trans h
  der b := by
    have d := V.hder s b
    have p := (V.hpos s b).ne'
    rw [V.hfsd]
    convert! d using 1
    field_simp
  an := by
    have := C.mlw_prob
    have r := V.rat C s0 s1 (ψ := fun x => -ℓ x) (fun x y hxy => neg_le_neg (V.an hxy)) (Integrable.of_bound V.ml.neg.aestronglyMeasurable K (Eventually.of_forall fun x => by rw [norm_neg]; exact V.lb x))
    have e (b : ℝ) : fsd f s b = -(√s * (hsd (fun x => -ℓ x * f x) s b / hsd f s b)) := by
      have : hsd (fun x => -ℓ x * f x) s b = -hsd (fun x => f x * ℓ x) s b := by
        unfold hsd; rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      rw [V.hfsd, this]; ring
    intro b b' hb
    rw [e, e]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (r hb) (Real.sqrt_nonneg s))
  sq := by
    have toI {F : ℝ → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) : Integrable F g1 := by have := ln_ib mF hB 0 1; simpa using this
    have i0 := toI V.cont.measurable V.abd
    have x := V.xl
    -- derivative of the smoothed function
    have y1 := hsd_yint s0.le s1.le V.dm (toI V.dm V.dbd) x.1
    rw [x.2, mul_zero] at y1
    have bd (b : ℝ) : |hsd f s b| ≤ K := by
      rw [abs_of_pos (V.hpos s b)]
      have := integral_mono (ln_ib V.cont.measurable V.abd (√s * b) √(1 - s)) (integrable_const K) fun z => V.bd _
      simpa [hsd] using this
    have mh : Measurable (hsd f s) := (continuous_iff_continuousAt.mpr fun b => (V.hder s b).continuousAt).measurable
    have ih := toI mh bd
    have ix : Integrable (fun b => b * hsd f s b) g1 := by have := ln_ibx mh bd 0 1; simpa using this
    have ixx : Integrable (fun b => b * (b * hsd f s b)) g1 := by
      have := g1_sq_int.mul_bdd (c := K) mh.aestronglyMeasurable (Eventually.of_forall bd)
      exact this.congr (Eventually.of_forall fun x => by ring)
    have d (b : ℝ) : HasDerivAt (fun b => b * hsd f s b) (hsd f s b + √s * (b * hsd (fun x => f x * ℓ x) s b)) b := by
      have := (hasDerivAt_id' b).mul (V.hder s b)
      convert! this using 1; ring
    have st := stein d ix (ih.add (y1.1.const_mul _)) ixx
    rw [integral_add ih (y1.1.const_mul _), integral_const_mul, y1.2, mul_zero, add_zero] at st
    rw [← st]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- **`(1 - s) I(s)` decreases.** -/
theorem dec (s0 : 0 < s) (h : s < s') (s1 : s' < 1) : (1 - s') * Isd f s' ≤ (1 - s) * Isd f s := by
  have s0' := s0.trans h
  have W := V.smo C s0' s1
  have k := W.step (V.up C s0' s1) (t := s / s') (by positivity) ((div_lt_one s0').mpr h)
  have e : hsd (hsd f s') (s / s') = hsd f s := funext fun b => hsd_semi V.cont.measurable V.abd s0 h.le s1.le b
  have e2 : fsd (hsd f s') (s / s') = fsd f s := by unfold fsd; rw [e]
  rw [e, e2] at k
  have i1 := Isd_dns C s0' s1
  have i2 := Isd_dns C s0 (h.trans s1)
  rw [eq_div_iff s0'.ne'] at i1
  rw [eq_div_iff s0.ne'] at i2
  rw [← i1, ← i2] at k
  have q : 0 < 1 - s' := by linarith
  have r : (1 + s' / (1 - s') * (1 - s / s')) * (Isd f s * s / (s / s')) = (1 - s) * Isd f s / (1 - s') * s' := by field_simp; ring
  rw [r] at k
  have := le_of_mul_le_mul_right k s0'
  rw [le_div_iff₀ q] at this
  linarith

theorem gdec : Gdec f := by
  intro s hs t ht hst
  have d := V.dec C hs.1 hst ht.2
  simp only
  have I0 : 0 < Isd f s := by
    rw [Isd_dns C hs.1 hs.2]
    refine div_pos ?_ hs.1
    have W := V.smo C hs.1 hs.2
    have toI {F : ℝ → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) : Integrable F g1 := by have := ln_ib mF hB 0 1; simpa using this
    refine lt_of_le_of_ne (integral_nonneg fun b => mul_nonneg (W.pos b).le (sq_nonneg _)) fun h0 => ?_
    have z := (integral_eq_zero_iff_of_nonneg (fun b => mul_nonneg (W.pos b).le (sq_nonneg _)) (toI W.em W.ebd)).mp h0.symm
    have st := Real.sqrt_pos.mpr hs.1
    have z1 : ∫ b, √s * hsd (fun x => f x * ℓ x) s b ∂g1 = 0 := by
      refine (integral_congr_ae (z.mono fun b hb => ?_)).trans (integral_zero _ _)
      have hb : hsd f s b * fsd f s b ^ 2 = 0 := hb
      have p := (V.hpos s b).ne'
      have := (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hb).resolve_left p)
      rw [V.hfsd, div_eq_zero_iff] at this
      exact this.resolve_right p
    rw [integral_const_mul, (hsd_int hs.1.le hs.2.le V.dm (toI V.dm V.dbd)).2] at z1
    have i1 : Integrable (fun x => x * f x) g1 := by have := ln_ibx V.cont.measurable V.abd 0 1; simpa using this
    have e := stein V.der (toI V.cont.measurable V.abd) (toI V.dm V.dbd) i1
    have m := C.mean_pos
    rw [e] at m
    exact (mul_pos st m).ne' z1
  have p : 0 < (1 - s) * Isd f s := mul_pos (by linarith [hs.2]) I0
  calc _ ≤ (1 - s) * Isd f s / t := div_le_div_of_nonneg_right d ht.1.le
    _ < _ := div_lt_div_of_pos_left p hs.1 hst
end Lcv
end Full
