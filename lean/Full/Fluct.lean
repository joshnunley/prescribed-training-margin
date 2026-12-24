import Full.Chain
import Full.Conc
import Full.Rows
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! Fluctuations of the log likelihood. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Mean square around the mean. -/
def vr (μ : Measure A) (f : A → ℝ) : ℝ := ∫ a, (f a - ∫ b, f b ∂μ) ^ 2 ∂μ

theorem sq_expand {f : A → ℝ} (hf : MemLp f 2 μ) (c : ℝ) : ∫ a, (f a - c) ^ 2 ∂μ = vr μ f + (∫ a, f a ∂μ - c) ^ 2 := by
  set m := ∫ a, f a ∂μ with hm
  have i1 : Integrable f μ := hf.integrable (by norm_num)
  have i2 : Integrable (fun a => (f a - m) ^ 2) μ := (hf.sub (memLp_const m)).integrable_sq
  have i3 : Integrable (fun a => 2 * (m - c) * (f a - m)) μ := (int_sub i1 (integrable_const m)).const_mul _
  have e (a : A) : (f a - c) ^ 2 = (f a - m) ^ 2 + 2 * (m - c) * (f a - m) + (m - c) ^ 2 := by ring
  simp_rw [e]
  rw [integral_add (i2.fun_add i3) (integrable_const _), integral_add i2 i3, integral_const_mul, integral_sub i1 (integrable_const _), ← hm]
  simp [vr, ← hm]

theorem vr_abs {f : A → ℝ} (hf : MemLp f 2 μ) {V : ℝ} (hV : vr μ f ≤ V) : ∫ a, |f a - ∫ b, f b ∂μ| ∂μ ≤ √V := by
  set m := ∫ a, f a ∂μ with hm
  have h2 : MemLp (fun a => |f a - m|) 2 μ := (hf.sub (memLp_const m)).norm
  have h3 := sq_expand h2 0
  simp only [sub_zero, sq_abs] at h3
  have h4 : 0 ≤ vr μ fun a => |f a - m| := integral_nonneg fun _ => sq_nonneg _
  refine Real.le_sqrt_of_sq_le ?_
  have : ∫ a, (f a - m) ^ 2 ∂μ = vr μ f := rfl
  linarith

theorem shift_lp {f : A → ℝ} (hf : MemLp f 2 μ) (c : ℝ) : MemLp (fun a => c + f a) 2 μ := (memLp_const c).add hf

theorem shift_vr {f : A → ℝ} (hf : MemLp f 2 μ) (c : ℝ) : vr μ (fun a => c + f a) = vr μ f := by
  unfold vr
  rw [integral_add (integrable_const _) (hf.integrable (by norm_num))]
  simp

/-- Variance on a product when the first coordinate changes the function by at most `K`. -/
theorem vr_prod {f : A × B → ℝ} (hf : Measurable f) {V K : ℝ} (h1 : ∀ a, MemLp (fun b => f (a, b)) 2 ν)
    (h2 : ∀ a, vr ν (fun b => f (a, b)) ≤ V) (hK : ∀ a a' b, |f (a, b) - f (a', b)| ≤ K) :
    MemLp f 2 (μ.prod ν) ∧ vr (μ.prod ν) f ≤ V + K ^ 2 := by
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure μ
  have l1 : MemLp (fun p : A × B => |f (a0, p.2)| + K) 2 (μ.prod ν) :=
    ((h1 a0).norm.comp_snd μ).add (memLp_const K)
  have l2 : MemLp f 2 (μ.prod ν) := by
    refine l1.mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have := hK p.1 a0 p.2
    have := abs_sub_abs_le_abs_sub (f (p.1, p.2)) (f (a0, p.2))
    rw [Real.norm_eq_abs]; linarith
  refine ⟨l2, ?_⟩
  have i1 : Integrable f (μ.prod ν) := l2.integrable (by norm_num)
  set M : A → ℝ := fun a => ∫ b, f (a, b) ∂ν with hM
  set m := ∫ p, f p ∂(μ.prod ν) with hm
  have em : m = ∫ a, M a ∂μ := integral_prod _ i1
  have j (a : A) : Integrable (fun b => f (a, b)) ν := (h1 a).integrable (by norm_num)
  have dM (a a' : A) : |M a - M a'| ≤ K := by
    simp only [hM]
    rw [← integral_sub (j a) (j a')]
    have := norm_integral_le_of_norm_le (μ := ν) (f := fun b => f (a, b) - f (a', b)) (integrable_const K) (Eventually.of_forall fun b => hK a a' b)
    simpa using this
  have iM : Integrable M μ := i1.integral_prod_left
  have dm (a : A) : |M a - m| ≤ K := by
    rw [em]
    have e : M a - ∫ a', M a' ∂μ = ∫ a', (M a - M a') ∂μ := by rw [integral_sub (integrable_const _) iM]; simp
    rw [e]
    have := norm_integral_le_of_norm_le (μ := μ) (f := fun a' => M a - M a') (integrable_const K) (Eventually.of_forall fun a' => dM a a')
    simpa using this
  have i2 : Integrable (fun p => (f p - m) ^ 2) (μ.prod ν) := (l2.sub (memLp_const m)).integrable_sq
  have e1 : vr (μ.prod ν) f = ∫ a, ∫ b, (f (a, b) - m) ^ 2 ∂ν ∂μ := integral_prod _ i2
  rw [e1]
  have b (a : A) : ∫ b, (f (a, b) - m) ^ 2 ∂ν ≤ V + K ^ 2 := by
    rw [sq_expand (h1 a) m]
    refine add_le_add (h2 a) ?_
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (dm a) 2
  refine (integral_mono i2.integral_prod_left (integrable_const (V + K ^ 2)) b).trans (by simp)
end

/-- Variance of a Lipschitz function of Gaussian noise. -/
theorem gauss_vr {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) : MemLp f 2 (stdGaussian E) ∧ vr (stdGaussian E) f ≤ 16 * (L:ℝ) ^ 2 := by
  have h := Conc.gaussian_concentration hf
  set m := ∫ y, f y ∂(stdGaussian E) with hm
  have hX : MemLp (fun x => f x - m) 2 (stdGaussian E) := by simpa using h.memLp 2
  have hF : MemLp f 2 (stdGaussian E) := by
    have := hX.add (memLp_const m)
    exact this.ae_eq (Eventually.of_forall fun x => by simp)
  refine ⟨hF, ?_⟩
  rcases eq_or_ne L 0 with rfl | hL
  · have e (x : E) : f x = f 0 := by have := hf.dist_le_mul x 0; simpa [Real.dist_eq, sub_eq_zero] using this
    have : ∀ x, f x - ∫ b, f b ∂(stdGaussian E) = 0 := fun x => by simp_rw [e]; simp
    unfold vr; simp_rw [this]; simp
  · have L0 : (0:ℝ) < L := by positivity
    set s := (L:ℝ)⁻¹ with hs
    have s0 : 0 < s := by positivity
    have key (u : ℝ) : u ^ 2 ≤ 2 * (Real.exp u + Real.exp (-u)) := by
      rcases le_total 0 u with h | h
      · have := Real.quadratic_le_exp_of_nonneg h
        have := Real.add_one_le_exp (-u)
        nlinarith [Real.exp_pos (-u), sq_nonneg u]
      · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)
        have := Real.add_one_le_exp u
        nlinarith [Real.exp_pos u, sq_nonneg u]
    have i1 := h.integrable_exp_mul s
    have i2 := h.integrable_exp_mul (-s)
    have b1 := h.mgf_le s
    have b2 := h.mgf_le (-s)
    have c1 : ((((Real.pi ^ 2 / 4).toNNReal * L ^ 2 : ℝ≥0) : ℝ)) * s ^ 2 / 2 = Real.pi ^ 2 / 8 := by
      rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by positivity), hs]; field_simp; norm_num
    have c2 : Real.exp (Real.pi ^ 2 / 8) ≤ 4 := by
      rw [← Real.le_log_iff_exp_le (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      have := Real.pi_lt_d2
      have := Real.pi_pos
      push_cast; nlinarith
    rw [c1] at b1
    rw [neg_sq, c1] at b2
    have e1 : s ^ 2 * vr (stdGaussian E) f ≤ 16 := by
      unfold vr
      rw [← integral_const_mul]
      refine (integral_mono (hX.integrable_sq.const_mul _) ((i1.fun_add i2).const_mul 2) fun x => ?_).trans ?_
      · have := key (s * (f x - m))
        simp only; rw [neg_mul]; rwa [mul_pow] at this
      · rw [integral_const_mul, integral_add i1 i2]
        unfold mgf at b1 b2
        linarith
    have : s ^ 2 * (16 * (L:ℝ) ^ 2) = 16 := by rw [hs]; field_simp
    exact le_of_mul_le_mul_left (e1.trans this.ge) (by positivity)

namespace Ex
variable (e e' : Ex E) {ρ : Measure E}

/-- Law of the data when the direction is `v`. -/
def tr (v : E) : Measure e.Ω := e.P.withDensity fun ω => ENNReal.ofReal (e.L ω v)

theorem tr_prob {v : E} (hv : ‖v‖ = 1) : IsProbabilityMeasure (e.tr v) := by
  refine ⟨?_⟩
  rw [tr, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (e.int v hv)
    (Eventually.of_forall fun ω => e.nn ω v), e.one v hv, ENNReal.ofReal_one]

theorem tr_int (v : E) (F : e.Ω → ℝ) : ∫ ω, F ω ∂(e.tr v) = ∫ ω, e.L ω v * F ω ∂e.P := by
  rw [tr, integral_withDensity_eq_integral_toReal_smul (e.meas_left v).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (e.nn ω v), smul_eq_mul]

theorem tr_mul (v : E) : (e.mul e').tr v = (e.tr v).prod (e'.tr v) := by
  rw [tr, tr, tr, prod_withDensity (e.meas_left v).ennreal_ofReal (e'.meas_left v).ennreal_ofReal]
  refine congrArg _ (funext fun p => ?_)
  exact ENNReal.ofReal_mul (e.nn _ _)

/-- The log likelihood fluctuates with variance at most `V`, for every prior, when the data have law `T v`. -/
structure Cot (T : E → Measure e.Ω) (V : ℝ) : Prop where
  pos : ∀ ρ, Sph ρ → ∀ ω, 0 < e.ev ρ ω
  lp : ∀ ρ, Sph ρ → ∀ v, ‖v‖ = 1 → MemLp (fun ω => Real.log (e.ev ρ ω)) 2 (T v)
  vr : ∀ ρ, Sph ρ → ∀ v, ‖v‖ = 1 → Full.vr (T v) (fun ω => Real.log (e.ev ρ ω)) ≤ V

/-- The log likelihood fluctuates with variance at most `V`, for every prior. -/
abbrev Con (V : ℝ) : Prop := e.Cot e.tr V

/-- Joint law of independent data. -/
def two (T : E → Measure e.Ω) (T' : E → Measure e'.Ω) : E → Measure (e.mul e').Ω := fun v => (T v).prod (T' v)

/-- One bounded row adds a constant to the variance, whatever its law. -/
theorem Cot.step {T : E → Measure e.Ω} {T' : E → Measure e'.Ω} {V c C : ℝ} (h : e'.Cot T' V) (hT : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T v))
    (hT' : ∀ v, ‖v‖ = 1 → IsProbabilityMeasure (T' v)) (c0 : 0 < c) (lo : ∀ ω v, c ≤ e.L ω v) (hi : ∀ ω v, e.L ω v ≤ C) :
    (e.mul e').Cot (e.two e' T T') (V + (Real.log C - Real.log c) ^ 2) := by
  have hint (ρ : Measure E) (hρ : Sph ρ) (ω : e.Ω) : Integrable (e.L ω) ρ := by
    have := hρ.prob
    refine Integrable.of_bound (e.meas_right ω).aestronglyMeasurable C (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (e.nn ω v)]; exact hi ω v
  have hev (ρ : Measure E) (hρ : Sph ρ) (ω : e.Ω) (ω' : e'.Ω) : (e.mul e').ev ρ (e.pr e' ω ω') = e.ev ρ ω * e'.ev (e.po ρ ω) ω' :=
    (e.po_smul (hint ρ hρ ω) (e'.L ω')).symm
  have p1 (ρ : Measure E) (hρ : Sph ρ) (ω : e.Ω) : 0 < e.ev ρ ω := by
    have := hρ.prob
    have := integral_mono (integrable_const c) (hint ρ hρ ω) (lo ω)
    simp only [integral_const, probReal_univ, one_smul] at this
    exact c0.trans_le this
  have p2 (ρ : Measure E) (hρ : Sph ρ) (ω : e.Ω) (ω' : e'.Ω) : 0 < (e.mul e').ev ρ (e.pr e' ω ω') := by
    rw [hev ρ hρ]; exact mul_pos (p1 ρ hρ ω) (h.pos _ (e.po_sph hρ ω) ω')
  have rng (ρ : Measure E) (hρ : Sph ρ) (ω : e.Ω) (ω' : e'.Ω) :
      c * e'.ev ρ ω' ≤ (e.mul e').ev ρ (e.pr e' ω ω') ∧ (e.mul e').ev ρ (e.pr e' ω ω') ≤ C * e'.ev ρ ω' := by
    have i := e'.L_int (h.pos ρ hρ ω')
    have i2 := (e.mul e').L_int (p2 ρ hρ ω ω')
    unfold ev
    rw [← integral_const_mul, ← integral_const_mul]
    exact ⟨integral_mono (i.const_mul c) i2 fun v => mul_le_mul_of_nonneg_right (lo ω v) (e'.nn ω' v),
      integral_mono i2 (i.const_mul C) fun v => mul_le_mul_of_nonneg_right (hi ω v) (e'.nn ω' v)⟩
  have osc (ρ : Measure E) (hρ : Sph ρ) (a a' : e.Ω) (b : e'.Ω) :
      |Real.log ((e.mul e').ev ρ (e.pr e' a b)) - Real.log ((e.mul e').ev ρ (e.pr e' a' b))| ≤ Real.log C - Real.log c := by
    have hp := h.pos ρ hρ b
    have C0 : 0 < C := c0.trans_le ((lo a 0).trans (hi a 0))
    have k (a : e.Ω) : Real.log c + Real.log (e'.ev ρ b) ≤ Real.log ((e.mul e').ev ρ (e.pr e' a b)) ∧
        Real.log ((e.mul e').ev ρ (e.pr e' a b)) ≤ Real.log C + Real.log (e'.ev ρ b) := by
      rw [← Real.log_mul c0.ne' hp.ne', ← Real.log_mul C0.ne' hp.ne']
      exact ⟨Real.log_le_log (mul_pos c0 hp) (rng ρ hρ a b).1, Real.log_le_log (p2 ρ hρ a b) (rng ρ hρ a b).2⟩
    rw [abs_le]; constructor <;> linarith [(k a).1, (k a).2, (k a').1, (k a').2]
  have both (ρ : Measure E) (hρ : Sph ρ) (v : E) (hv : ‖v‖ = 1) (f : e.Ω × e'.Ω → ℝ)
      (hf : ∀ a b, f (a, b) = Real.log ((e.mul e').ev ρ (e.pr e' a b))) (hm : Measurable f) :
      MemLp f 2 ((T v).prod (T' v)) ∧ Full.vr ((T v).prod (T' v)) f ≤ V + (Real.log C - Real.log c) ^ 2 := by
    have := hT v hv
    have := hT' v hv
    have e1 (a : e.Ω) (b : e'.Ω) : f (a, b) = Real.log (e.ev ρ a) + Real.log (e'.ev (e.po ρ a) b) := by
      rw [hf, hev ρ hρ, Real.log_mul (p1 ρ hρ a).ne' (h.pos _ (e.po_sph hρ a) b).ne']
    refine vr_prod hm (fun a => ?_) (fun a => ?_) (fun a a' b => by rw [hf, hf]; exact osc ρ hρ a a' b)
    · simp_rw [e1]; exact shift_lp (h.lp _ (e.po_sph hρ a) v hv) _
    · simp_rw [e1]
      rw [shift_vr (h.lp _ (e.po_sph hρ a) v hv)]
      exact h.vr _ (e.po_sph hρ a) v hv
  refine ⟨fun ρ hρ ω => p2 ρ hρ ω.1 ω.2, fun ρ hρ v hv => ?_, fun ρ hρ v hv => ?_⟩
  · have := hρ.prob
    exact (both ρ hρ v hv _ (fun _ _ => rfl) (Real.measurable_log.comp ((e.mul e').ev_meas ρ))).1
  · have := hρ.prob
    exact (both ρ hρ v hv _ (fun _ _ => rfl) (Real.measurable_log.comp ((e.mul e').ev_meas ρ))).2

/-- One bounded row adds a constant to the variance. -/
theorem Con.step {V c C : ℝ} (h : e'.Con V) (c0 : 0 < c) (lo : ∀ ω v, c ≤ e.L ω v) (hi : ∀ ω v, e.L ω v ≤ C) :
    (e.mul e').Con (V + (Real.log C - Real.log c) ^ 2) := by
  have := Cot.step e e' h (fun v hv => e.tr_prob hv) (fun v hv => e'.tr_prob hv) c0 lo hi
  have e1 : e.two e' e.tr e'.tr = (e.mul e').tr := funext fun v => (e.tr_mul e' v).symm
  rwa [e1] at this

end Ex
end Full
