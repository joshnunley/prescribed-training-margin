import Full.Fh3
import Full.Fh6
import Full.Fi1
import Full.Prior
/-! **The example where the scalar iteration stalls**: explicit formulas for the density ratio `1 + δ (Φ(g - b) + Φ(g + b) - 1)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {δ b s x : ℝ}

/-- The density ratio `h(g) = 1 + δ (Φ(g - b) + Φ(g + b) - 1)`. -/
def stl (δ b g : ℝ) : ℝ := 1 + δ * (pP (g - b) + pP (g + b) - 1)

/-- `J_b(s) = δ² / (π √(4 - s²)) (exp(-b² / (2 + s)) + exp(-b² / (2 - s)))`. -/
def Jst (δ b s : ℝ) : ℝ := δ ^ 2 / (Real.pi * √(4 - s ^ 2)) * (Real.exp (-(b ^ 2 / (2 + s))) + Real.exp (-(b ^ 2 / (2 - s))))

theorem pP_smono : StrictMono pP := strictMono_of_deriv_pos fun x => by rw [(pP_der x).deriv]; exact gph_pos x

theorem stl_smono (h0 : 0 < δ) : StrictMono (stl δ b) := fun x y h => by
  have a := pP_smono (show x - b < y - b by linarith)
  have c := pP_smono (show x + b < y + b by linarith)
  unfold stl; nlinarith

theorem stl_link (h0 : 0 < δ) (h1 : δ < 1) : Link fun g => stl δ b g / 2 where
  mono x y h := by have := (stl_smono (b := b) h0).monotone h; simp only; linarith
  nc := ⟨0, 1, fun h => by have := stl_smono (b := b) h0 zero_lt_one; linarith⟩
  nn x := by
    have := pP_nn (x - b)
    have := pP_nn (x + b)
    unfold stl; nlinarith
  le x := by
    have := pP_le (x - b)
    have := pP_le (x + b)
    unfold stl; nlinarith
  sym x _ := by
    unfold stl
    rw [show -x - b = -(x + b) by ring, show -x + b = -(x - b) by ring, pP_neg, pP_neg]; ring

theorem stl_cls (h0 : 0 < δ) (h1 : δ < 1) : Cls (stl δ b) := by
  have := (stl_link (b := b) h0 h1).cls
  have e : (fun x => 2 * (stl δ b x / 2)) = stl δ b := by funext x; ring
  rwa [e] at this

/-- Gaussian integral of a quadratic exponential. -/
theorem g1_qdx {k m : ℝ} (hk : 0 < 1 + 2 * k) : ∫ x, Real.exp (-(k * x ^ 2) + m * x) ∂g1 = (√(1 + 2 * k))⁻¹ * Real.exp (m ^ 2 / (2 * (1 + 2 * k))) := by
  rw [← g1_quad m (show -1 < 2 * k by linarith)]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg Real.exp (by ring))

/-- **Smoothing** replaces `Φ(g ± b)` by `Φ((√s x ± b) / √(2 - s))`. -/
theorem hsd_stl (s1 : s ≤ 1) (x : ℝ) : hsd (stl δ b) s x = 1 + δ * (pP ((√(2 - s))⁻¹ * (√s * x - b)) + pP ((√(2 - s))⁻¹ * (√s * x + b)) - 1) := by
  have a := pP_smo (√s * x - b) √(1 - s)
  have c := pP_smo (√s * x + b) √(1 - s)
  have e : 1 + √(1 - s) ^ 2 = 2 - s := by rw [Real.sq_sqrt (by linarith)]; ring
  rw [e] at a c
  have i (u : ℝ) : Integrable (fun z => pP (u + √(1 - s) * z)) g1 := ln_ib pP_cont.measurable (B := 1) (fun x => by rw [abs_of_nonneg (pP_nn x)]; exact pP_le x) _ _
  have f (z : ℝ) : stl δ b (√s * x + √(1 - s) * z) = (1 - δ) + (δ * pP (√s * x - b + √(1 - s) * z) + δ * pP (√s * x + b + √(1 - s) * z)) := by
    unfold stl
    rw [show √s * x + √(1 - s) * z - b = √s * x - b + √(1 - s) * z by ring, show √s * x + √(1 - s) * z + b = √s * x + b + √(1 - s) * z by ring]; ring
  have j1 := (i (√s * x - b)).const_mul δ
  have j2 := (i (√s * x + b)).const_mul δ
  have j3 : Integrable (fun z => δ * pP (√s * x - b + √(1 - s) * z) + δ * pP (√s * x + b + √(1 - s) * z)) g1 := j1.add j2
  unfold hsd
  rw [integral_congr_ae (Eventually.of_forall f), integral_add (integrable_const _) j3, integral_add j1 j2, integral_const_mul, integral_const_mul, a, c, integral_const, probReal_univ, one_smul]; ring

theorem stl_rng (h0 : 0 < δ) (s1 : s ≤ 1) (x : ℝ) : 1 - δ ≤ hsd (stl δ b) s x ∧ hsd (stl δ b) s x ≤ 1 + δ := by
  rw [hsd_stl s1]
  have a := pP_nn ((√(2 - s))⁻¹ * (√s * x - b))
  have a' := pP_nn ((√(2 - s))⁻¹ * (√s * x + b))
  have c := pP_le ((√(2 - s))⁻¹ * (√s * x - b))
  have c' := pP_le ((√(2 - s))⁻¹ * (√s * x + b))
  constructor <;> nlinarith

/-- Derivative of the smoothed density ratio. -/
def stl1 (δ b s x : ℝ) : ℝ := δ * ((√(2 - s))⁻¹ * √s) * (gph ((√(2 - s))⁻¹ * (√s * x - b)) + gph ((√(2 - s))⁻¹ * (√s * x + b)))

theorem stl_der (s1 : s ≤ 1) (x : ℝ) : HasDerivAt (hsd (stl δ b) s) (stl1 δ b s x) x := by
  rw [funext (hsd_stl (δ := δ) (b := b) s1)]
  have a := (pP_der ((√(2 - s))⁻¹ * (√s * x - b))).comp x ((((hasDerivAt_id' x).const_mul √s).sub_const b).const_mul (√(2 - s))⁻¹)
  have c := (pP_der ((√(2 - s))⁻¹ * (√s * x + b))).comp x ((((hasDerivAt_id' x).const_mul √s).add_const b).const_mul (√(2 - s))⁻¹)
  have := (((a.add c).sub_const 1).const_mul δ).const_add 1
  convert! this using 1
  unfold stl1; ring

theorem stl1_bd (h0 : 0 < δ) (x : ℝ) : |stl1 δ b s x| ≤ δ * ((√(2 - s))⁻¹ * √s) * 2 := by
  have a := gph_pos ((√(2 - s))⁻¹ * (√s * x - b))
  have a' := gph_pos ((√(2 - s))⁻¹ * (√s * x + b))
  have c := gph_le ((√(2 - s))⁻¹ * (√s * x - b))
  have c' := gph_le ((√(2 - s))⁻¹ * (√s * x + b))
  unfold stl1
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem stl1_meas : Measurable (stl1 δ b s) := by
  have := gph_cont
  unfold stl1; fun_prop

/-- **The integral of the squared derivative** is `s J_b(s)`. -/
theorem stl_sq (s0 : 0 < s) (s1 : s ≤ 1) : ∫ x, stl1 δ b s x ^ 2 ∂g1 = s * Jst δ b s := by
  have m2 : 0 < 2 - s := by linarith
  have p2 : 0 < 2 + s := by linarith
  have ss := Real.sq_sqrt s0.le
  have rm := Real.sq_sqrt m2.le
  have rm0 := Real.sqrt_pos.mpr m2
  have kk : 1 + 2 * (s / (2 - s)) = (2 + s) / (2 - s) := by field_simp; ring
  have k0 : 0 < 1 + 2 * (s / (2 - s)) := by rw [kk]; positivity
  have G (u v : ℝ) : gph ((√(2 - s))⁻¹ * u) * gph ((√(2 - s))⁻¹ * v) = (2 * Real.pi)⁻¹ * Real.exp (-((u ^ 2 + v ^ 2) / (2 * (2 - s)))) := by
    rw [gph_exp, gph_exp, div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt (by positivity), mul_pow, mul_pow, inv_pow, rm, div_eq_inv_mul]
    congr 2; field_simp; ring
  have q1 (c : ℝ) := g1_qdx (k := s / (2 - s)) (m := 2 * √s * c / (2 - s)) k0
  have i (c : ℝ) : Integrable (fun x => Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * c / (2 - s) * x)) g1 := by
    refine (g1_exp_int (2 * √s * c / (2 - s))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ s / (2 - s) * x ^ 2 := by positivity
    linarith
  -- the three terms
  have e (x : ℝ) : stl1 δ b s x ^ 2 = δ ^ 2 * (s / (2 - s)) * ((2 * Real.pi)⁻¹ * Real.exp (-(b ^ 2 / (2 - s)))) *
      (Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * b / (2 - s) * x) + Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * (-b) / (2 - s) * x) + 2 * Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * 0 / (2 - s) * x)) := by
    have a := G (√s * x - b) (√s * x - b)
    have c := G (√s * x + b) (√s * x + b)
    have d := G (√s * x - b) (√s * x + b)
    have t (c w : ℝ) (h : w = -(b ^ 2 / (2 - s)) + (-(s / (2 - s) * x ^ 2) + 2 * √s * c / (2 - s) * x)) :
        Real.exp w = Real.exp (-(b ^ 2 / (2 - s))) * Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * c / (2 - s) * x) := by rw [h, Real.exp_add]
    rw [t b _ (by field_simp; nlinarith)] at a
    rw [t (-b) _ (by field_simp; nlinarith)] at c
    rw [t 0 _ (by field_simp; nlinarith)] at d
    have f : stl1 δ b s x ^ 2 = δ ^ 2 * ((√(2 - s))⁻¹ ^ 2 * √s ^ 2) * (gph ((√(2 - s))⁻¹ * (√s * x - b)) * gph ((√(2 - s))⁻¹ * (√s * x - b)) + gph ((√(2 - s))⁻¹ * (√s * x + b)) * gph ((√(2 - s))⁻¹ * (√s * x + b)) +
        2 * (gph ((√(2 - s))⁻¹ * (√s * x - b)) * gph ((√(2 - s))⁻¹ * (√s * x + b)))) := by unfold stl1; ring
    rw [f, a, c, d, inv_pow, rm, ss]; ring
  have i12 : Integrable (fun x => Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * b / (2 - s) * x) + Real.exp (-(s / (2 - s) * x ^ 2) + 2 * √s * (-b) / (2 - s) * x)) g1 := (i b).add (i (-b))
  rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, integral_add i12 ((i 0).const_mul 2), integral_add (i b) (i (-b)), integral_const_mul, q1, q1, q1, kk]
  have x1 : (2 * √s * b / (2 - s)) ^ 2 / (2 * ((2 + s) / (2 - s))) = b ^ 2 / (2 - s) - b ^ 2 / (2 + s) := by
    rw [div_pow, mul_pow, mul_pow, ss]; field_simp; ring
  have x2 : (2 * √s * -b / (2 - s)) ^ 2 / (2 * ((2 + s) / (2 - s))) = b ^ 2 / (2 - s) - b ^ 2 / (2 + s) := by rw [← x1]; ring
  have x3 : (2 * √s * 0 / (2 - s)) ^ 2 / (2 * ((2 + s) / (2 - s))) = 0 := by simp
  rw [x1, x2, x3, Real.exp_zero]
  have x4 : Real.exp (-(b ^ 2 / (2 - s))) * Real.exp (b ^ 2 / (2 - s) - b ^ 2 / (2 + s)) = Real.exp (-(b ^ 2 / (2 + s))) := by rw [← Real.exp_add]; congr 1; ring
  have x5 : (√((2 + s) / (2 - s)))⁻¹ / (2 - s) = (√(4 - s ^ 2))⁻¹ := by
    have : (2 + s) / (2 - s) = (4 - s ^ 2) / (2 - s) ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq m2.le, inv_div]; field_simp
  have x6 : δ ^ 2 * (s / (2 - s)) * ((2 * Real.pi)⁻¹ * Real.exp (-(b ^ 2 / (2 - s)))) * ((√((2 + s) / (2 - s)))⁻¹ * Real.exp (b ^ 2 / (2 - s) - b ^ 2 / (2 + s)) + (√((2 + s) / (2 - s)))⁻¹ * Real.exp (b ^ 2 / (2 - s) - b ^ 2 / (2 + s)) + 2 * ((√((2 + s) / (2 - s)))⁻¹ * 1)) =
      s * (δ ^ 2 / Real.pi * ((√((2 + s) / (2 - s)))⁻¹ / (2 - s))) * (Real.exp (-(b ^ 2 / (2 - s))) * Real.exp (b ^ 2 / (2 - s) - b ^ 2 / (2 + s)) + Real.exp (-(b ^ 2 / (2 - s)))) := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [x6, x4, x5, Jst]
  have := Real.pi_pos.ne'
  field_simp

/-- **Bounds for `I(s)`.** -/
theorem Isd_stl (h0 : 0 < δ) (h1 : δ < 1) (s0 : 0 < s) (s1 : s < 1) : Jst δ b s / (1 + δ) ≤ Isd (stl δ b) s ∧ Isd (stl δ b) s ≤ Jst δ b s / (1 - δ) := by
  have R := stl_rng (b := b) h0 s1.le
  have P (x : ℝ) : 0 < hsd (stl δ b) s x := by have := (R x).1; linarith
  have f (x : ℝ) : fsd (stl δ b) s x = stl1 δ b s x / hsd (stl δ b) s x := ((stl_der s1.le x).log (P x).ne').deriv
  have e (x : ℝ) : hsd (stl δ b) s x * fsd (stl δ b) s x ^ 2 = stl1 δ b s x ^ 2 / hsd (stl δ b) s x := by have := (P x).ne'; rw [f]; field_simp
  have i : Integrable (fun x => stl1 δ b s x ^ 2) g1 := Integrable.of_bound (stl1_meas.pow_const 2).aestronglyMeasurable ((δ * ((√(2 - s))⁻¹ * √s) * 2) ^ 2) (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (stl1_bd h0 x) 2)
  have mh : Measurable (hsd (stl δ b) s) := (continuous_iff_continuousAt.mpr fun x => (stl_der s1.le x).continuousAt).measurable
  have d1 : 0 < 1 - δ := by linarith
  have up (x : ℝ) : stl1 δ b s x ^ 2 / hsd (stl δ b) s x ≤ stl1 δ b s x ^ 2 / (1 - δ) := div_le_div_of_nonneg_left (sq_nonneg _) d1 (R x).1
  have lo (x : ℝ) : stl1 δ b s x ^ 2 / (1 + δ) ≤ stl1 δ b s x ^ 2 / hsd (stl δ b) s x := div_le_div_of_nonneg_left (sq_nonneg _) (P x) (R x).2
  have j : Integrable (fun x => stl1 δ b s x ^ 2 / hsd (stl δ b) s x) g1 := (i.div_const (1 - δ)).mono' ((stl1_meas.pow_const 2).div mh).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (P x).le)]; exact up x)
  have a := integral_mono (i.div_const (1 + δ)) j lo
  have c := integral_mono j (i.div_const (1 - δ)) up
  rw [integral_div, stl_sq s0 s1.le] at a c
  rw [Isd_dns (stl_cls h0 h1) s0 s1, integral_congr_ae (Eventually.of_forall e)]
  constructor
  · rw [le_div_iff₀ s0]; refine le_trans (le_of_eq ?_) a; ring
  · rw [div_le_iff₀ s0]; refine c.trans (le_of_eq ?_); ring
end Full
