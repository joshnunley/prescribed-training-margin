import Full.Apx6
import Full.Fin7
import Full.Sec
/-! The scalar law of mark, score and fitted column for general channels. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {F f f1 f2 h : S → ℝ → ℝ} {p θ K M : ℝ}

/-- Smoothing of an integrable function. -/
theorem sm_ib [IsProbabilityMeasure π] (mF : Measurable (Function.uncurry F)) (iF : Integrable (fun q : S × ℝ => F q.1 q.2) (π.prod g1)) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∀ᵐ q : S × ℝ ∂(π.prod g1), Integrable (fun z => F q.1 (√p * q.2 + √(1 - p) * z)) g1) ∧ Integrable (fun q : S × ℝ => sm F p q.1 q.2) (π.prod g1) ∧
      ∫ q : S × ℝ, sm F p q.1 q.2 ∂(π.prod g1) = ∫ q : S × ℝ, F q.1 q.2 ∂(π.prod g1) := by
  have ml := mark_law (π := π) h0 h1
  have mp : Measurable fun p' : (S × ℝ) × ℝ => (p'.1.1, √p * p'.1.2 + √(1 - p) * p'.2) := by fun_prop
  have mF' : Measurable fun q : S × ℝ => F q.1 q.2 := mF
  have i1 : Integrable (fun q : (S × ℝ) × ℝ => F q.1.1 (√p * q.1.2 + √(1 - p) * q.2)) ((π.prod g1).prod g1) := by
    rw [← ml] at iF; exact iF.comp_measurable mp
  refine ⟨i1.prod_right_ae, i1.integral_prod_left, ?_⟩
  have e := integral_prod _ i1
  rw [← ml, integral_map mp.aemeasurable mF'.aestronglyMeasurable, e, ml]; rfl

/-- First moment integrand. -/
def m1f (f : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => x * f m x
/-- Second moment integrand. -/
def m2f (f : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => x ^ 2 * f m x
/-- Tail of the second moment. -/
def tlf (K : ℝ) (f : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => if K < x ^ 2 then x ^ 2 * f m x else 0

/-- Posterior mean of the coordinate given mark and score. -/
def Rc (h : S → ℝ → ℝ) (p : ℝ) (m : S) (b : ℝ) : ℝ := sm (m1f h) p m b / sm h p m b

theorem sm_nn (h0 : ∀ m x, 0 ≤ f m x) (p : ℝ) (m : S) (b : ℝ) : 0 ≤ sm f p m b := integral_nonneg fun _ => h0 _ _
theorem tlf_nn (h0 : ∀ m x, 0 ≤ f m x) (K : ℝ) (m : S) (x : ℝ) : 0 ≤ tlf K f m x := by
  unfold tlf; split_ifs
  · exact mul_nonneg (sq_nonneg _) (h0 _ _)
  · exact le_rfl
theorem tlf_le (h0 : ∀ m x, 0 ≤ f m x) (K : ℝ) (m : S) (x : ℝ) : tlf K f m x ≤ m2f f m x := by
  unfold tlf m2f; split_ifs
  · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (h0 _ _)
theorem m1f_meas (mf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (m1f f)) := measurable_snd.mul mf
theorem m2f_meas (mf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry (m2f f)) := (measurable_snd.pow_const 2).mul mf
theorem tlf_meas (mf : Measurable (Function.uncurry f)) (K : ℝ) : Measurable (Function.uncurry (tlf K f)) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_snd.pow_const 2)) (m2f_meas mf) measurable_const

theorem Chan.m2_int (ch : Chan π f) : Integrable (fun q : S × ℝ => m2f f q.1 q.2) (π.prod g1) := ch.sq_int.congr (Eventually.of_forall fun _ => mul_comm _ _)
theorem Chan.tl_int (ch : Chan π f) (K : ℝ) : Integrable (fun q : S × ℝ => tlf K f q.1 q.2) (π.prod g1) :=
  Integrable.mono' ch.m2_int (tlf_meas ch.meas K).aestronglyMeasurable (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (tlf_nn ch.nn _ _ _)]; exact tlf_le ch.nn _ _ _)
theorem Chan.m1_int (ch : Chan π f) : Integrable (fun q : S × ℝ => m1f f q.1 q.2) (π.prod g1) := by
  refine Integrable.mono' (ch.int.add ch.m2_int) (m1f_meas ch.meas).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have h0 := ch.nn q.1 q.2
  simp only [m1f, m2f, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg q.2, sq_abs q.2, sq_nonneg (|q.2| - 1), mul_nonneg h0 (sq_nonneg (|q.2| - 1)), mul_nonneg h0 (abs_nonneg q.2)]

/-- The good points: everything is integrable. -/
structure Gp (f : S → ℝ → ℝ) (K p : ℝ) (q : S × ℝ) : Prop where
  i0 : Integrable (fun z => f q.1 (√p * q.2 + √(1 - p) * z)) g1
  i1 : Integrable (fun z => m1f f q.1 (√p * q.2 + √(1 - p) * z)) g1
  i2 : Integrable (fun z => m2f f q.1 (√p * q.2 + √(1 - p) * z)) g1
  i3 : Integrable (fun z => tlf K f q.1 (√p * q.2 + √(1 - p) * z)) g1

theorem Chan.gp (ch : Chan π f) (K : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∀ᵐ q : S × ℝ ∂(π.prod g1), Gp f K p q := by
  have := ch.prob
  filter_upwards [(sm_ib ch.meas ch.int h0 h1).1, (sm_ib (m1f_meas ch.meas) ch.m1_int h0 h1).1, (sm_ib (m2f_meas ch.meas) ch.m2_int h0 h1).1, (sm_ib (tlf_meas ch.meas K) (ch.tl_int K) h0 h1).1] with q a b c d
  exact ⟨a, b, c, d⟩

/-- Cauchy–Schwarz for the posterior mean. -/
theorem Gp.cs {q : S × ℝ} (g : Gp f K p q) (h0 : ∀ m x, 0 ≤ f m x) : sm (m1f f) p q.1 q.2 ^ 2 ≤ sm f p q.1 q.2 * sm (m2f f) p q.1 q.2 := by
  have key (t : ℝ) : 0 ≤ sm f p q.1 q.2 * (t * t) + (-2 * sm (m1f f) p q.1 q.2) * t + sm (m2f f) p q.1 q.2 := by
    have e : ∫ z, (√p * q.2 + √(1 - p) * z - t) ^ 2 * f q.1 (√p * q.2 + √(1 - p) * z) ∂g1 = (t * t) * sm f p q.1 q.2 + (-2 * t) * sm (m1f f) p q.1 q.2 + sm (m2f f) p q.1 q.2 := by
      have a1 := integral_add ((g.i0.const_mul (t * t)).add (g.i1.const_mul (-2 * t))) g.i2
      have a2 := integral_add (g.i0.const_mul (t * t)) (g.i1.const_mul (-2 * t))
      rw [integral_const_mul, integral_const_mul] at a2
      simp only [Pi.add_apply] at a1
      rw [a2] at a1
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) a1
      simp only [m1f, m2f]; ring
    have : 0 ≤ ∫ z, (√p * q.2 + √(1 - p) * z - t) ^ 2 * f q.1 (√p * q.2 + √(1 - p) * z) ∂g1 := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (h0 _ _)
    rw [e] at this; linarith
  have := discrim_le_zero key
  rw [discrim] at this; linarith

theorem Gp.tail {q : S × ℝ} (g : Gp f K p q) (h0 : ∀ m x, 0 ≤ f m x) (hK : 0 ≤ K) : sm (m2f f) p q.1 q.2 ≤ K * sm f p q.1 q.2 + sm (tlf K f) p q.1 q.2 := by
  have e : ∫ z, (K * f q.1 (√p * q.2 + √(1 - p) * z) + tlf K f q.1 (√p * q.2 + √(1 - p) * z)) ∂g1 = K * sm f p q.1 q.2 + sm (tlf K f) p q.1 q.2 := by
    rw [integral_add (g.i0.const_mul K) g.i3, integral_const_mul]; rfl
  rw [← e]
  refine integral_mono g.i2 ((g.i0.const_mul K).add g.i3) fun z => ?_
  simp only [m2f, tlf]
  have := h0 q.1 (√p * q.2 + √(1 - p) * z)
  split_ifs with hh
  · nlinarith [mul_nonneg hK this]
  · rw [add_zero]; exact mul_le_mul_of_nonneg_right (not_lt.mp hh) this

/-- The posterior mean square is bounded by the posterior second moment. -/
theorem Gp.sq {q : S × ℝ} (g : Gp f K p q) (h0 : ∀ m x, 0 ≤ f m x) (hK : 0 ≤ K) {B : ℝ} (B0 : 0 ≤ B) (hB : B ≤ sm f p q.1 q.2) : B * Rc f p q.1 q.2 ^ 2 ≤ K * B + sm (tlf K f) p q.1 q.2 := by
  have t0 := sm_nn (tlf_nn h0 K) p q.1 q.2
  have c := g.cs h0
  have t := g.tail h0 hK
  set T := sm f p q.1 q.2
  set N := sm (m1f f) p q.1 q.2
  set Q := sm (m2f f) p q.1 q.2
  rcases (B0.trans hB).eq_or_lt with hT | hT
  · have : B = 0 := le_antisymm (hB.trans hT.symm.le) B0
    rw [this]; simpa using t0
  · have e : Rc f p q.1 q.2 = N / T := rfl
    rw [e, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : B * N ^ 2 ≤ B * (T * (K * T + sm (tlf K f) p q.1 q.2)) := mul_le_mul_of_nonneg_left (c.trans (mul_le_mul_of_nonneg_left t hT.le)) B0
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB t0) hT.le
    nlinarith

/-- Adding a small component to a density changes the posterior mean by little. -/
theorem ratio_pt {A B a b q1 q2 r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) (h2 : 0 ≤ q2) (hK : 0 ≤ K) (ha : a ^ 2 ≤ A * q1) (hb : b ^ 2 ≤ B * q2) (hq : q1 ≤ K * A + r) :
    A * ((a + b) / (A + B) - a / A) ^ 2 ≤ 2 * q2 + 2 * (K * B + r) := by
  rcases hA.eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  have D : 0 < A + B := by linarith
  have e : (a + b) / (A + B) - a / A = (b * A - a * B) / (A * (A + B)) := by field_simp; ring
  rw [e, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  have s1 : (b * A - a * B) ^ 2 ≤ 2 * (b ^ 2 * A ^ 2 + a ^ 2 * B ^ 2) := by nlinarith [sq_nonneg (b * A + a * B)]
  have s2 : b ^ 2 * A ^ 2 ≤ B * q2 * A ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have s3 : a ^ 2 * B ^ 2 ≤ A * (K * A + r) * B ^ 2 := mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hq hA)) (sq_nonneg _)
  have s4 : B * q2 * A ^ 2 ≤ q2 * (A * (A + B) ^ 2) := by
    have : B * A ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB, sq_nonneg A, sq_nonneg B]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h2 hA); linarith
  have s5 : A * (K * A + r) * B ^ 2 ≤ (K * B + r) * (A * (A + B) ^ 2) := by
    have a1 : A * B ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB, sq_nonneg A, sq_nonneg B]
    have a2 : B ^ 2 ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB, sq_nonneg A]
    have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg (mul_nonneg hK hB) hA)
    have b2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hr hA)
    linarith
  have s6 : (b * A - a * B) ^ 2 * A ≤ 2 * (q2 * (A * (A + B) ^ 2) + (K * B + r) * (A * (A + B) ^ 2)) * A := mul_le_mul_of_nonneg_right (by linarith) hA
  linarith

theorem Gp.smx {q : S × ℝ} (g1' : Gp f1 K p q) (g2 : Gp f2 K p q) : sm (mx θ f1 f2) p q.1 q.2 = (1 - θ) * sm f1 p q.1 q.2 + θ * sm f2 p q.1 q.2 ∧
    sm (m1f (mx θ f1 f2)) p q.1 q.2 = (1 - θ) * sm (m1f f1) p q.1 q.2 + θ * sm (m1f f2) p q.1 q.2 := by
  constructor
  · unfold sm mx
    rw [integral_add (g1'.i0.const_mul _) (g2.i0.const_mul _), integral_const_mul, integral_const_mul]
  · have : ∀ z, m1f (mx θ f1 f2) q.1 (√p * q.2 + √(1 - p) * z) = (1 - θ) * m1f f1 q.1 (√p * q.2 + √(1 - p) * z) + θ * m1f f2 q.1 (√p * q.2 + √(1 - p) * z) := fun z => by unfold m1f mx; ring
    unfold sm
    simp_rw [this]
    rw [integral_add (g1'.i1.const_mul _) (g2.i1.const_mul _), integral_const_mul, integral_const_mul]

/-- **Change of the posterior mean on the common part.** -/
theorem rc_diff {q : S × ℝ} (g : Gp f1 K p q) (g' : Gp f2 K p q) (n1 : ∀ m x, 0 ≤ f1 m x) (n2 : ∀ m x, 0 ≤ f2 m x) (hK : 0 ≤ K) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    (1 - θ) * sm f1 p q.1 q.2 * (Rc (mx θ f1 f2) p q.1 q.2 - Rc f1 p q.1 q.2) ^ 2 ≤
      2 * (θ * sm (m2f f2) p q.1 q.2) + 2 * (K * (θ * sm f2 p q.1 q.2) + (1 - θ) * sm (tlf K f1) p q.1 q.2) := by
  have t1 : 0 < 1 - θ := by linarith
  have e : Rc f1 p q.1 q.2 = ((1 - θ) * sm (m1f f1) p q.1 q.2) / ((1 - θ) * sm f1 p q.1 q.2) := by rw [mul_div_mul_left _ _ t1.ne']; rfl
  have e' : Rc (mx θ f1 f2) p q.1 q.2 = ((1 - θ) * sm (m1f f1) p q.1 q.2 + θ * sm (m1f f2) p q.1 q.2) / ((1 - θ) * sm f1 p q.1 q.2 + θ * sm f2 p q.1 q.2) := by
    rw [← (g.smx g').1, ← (g.smx g').2]; rfl
  have T1 := sm_nn n1 p q.1 q.2
  have T2 := sm_nn n2 p q.1 q.2
  have Q2 : 0 ≤ sm (m2f f2) p q.1 q.2 := sm_nn (fun m x => mul_nonneg (sq_nonneg x) (n2 m x)) p q.1 q.2
  rw [e, e']
  refine ratio_pt (q1 := (1 - θ) * sm (m2f f1) p q.1 q.2) (mul_nonneg t1.le T1) (mul_nonneg h0 T2) (mul_nonneg t1.le (sm_nn (tlf_nn n1 K) p q.1 q.2)) (mul_nonneg h0 Q2) hK ?_ ?_ ?_
  · have := mul_le_mul_of_nonneg_left (g.cs n1) (sq_nonneg (1 - θ)); linarith
  · have := mul_le_mul_of_nonneg_left (g'.cs n2) (sq_nonneg θ); linarith
  · have := mul_le_mul_of_nonneg_left (g.tail n1 hK) t1.le; linarith

/-- Rotation of the coordinate and the noise. -/
theorem rot_pair [IsProbabilityMeasure π] (h0 : 0 ≤ p) (h1 : p ≤ 1) : MeasurePreserving (fun q : (S × ℝ) × ℝ => ((q.1.1, √p * q.1.2 + √(1 - p) * q.2), -√(1 - p) * q.1.2 + √p * q.2)) ((π.prod g1).prod g1) ((π.prod g1).prod g1) := by
  have r := rot_mp (Real.arccos √p)
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr h1
  rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) s1, Real.sin_arccos, Real.sq_sqrt h0] at r
  have a := measurePreserving_prodAssoc π g1 g1
  exact (a.symm.comp ((MeasurePreserving.id π).prod r)).comp a

/-- Second moment of the score. -/
theorem score_sq (ch : Chan π f) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Mb (markLaw π f) (fun q => q.2 ^ 2) M) : Mb (π.prod g1) (fun q : S × ℝ => sm f p q.1 q.2 * q.2 ^ 2) (2 * M + 2) := by
  have := ch.prob
  have hm : Measurable fun q : S × ℝ => f q.1 q.2 := ch.meas
  have M0 : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans b.2
  have i2 : Mb (π.prod g1) (fun q : S × ℝ => f q.1 q.2 * q.2 ^ 2) M := ⟨(mark_intble ch).mp b.1, by rw [← mark_int ch]; exact b.2⟩
  have R := rot_pair (π := π) h0 h1
  have iy : Integrable (fun q : (S × ℝ) × ℝ => f q.1.1 q.1.2 * q.2 ^ 2) ((π.prod g1).prod g1) := ch.int.mul_prod g1_sq_int
  have ey : ∫ q : (S × ℝ) × ℝ, f q.1.1 q.1.2 * q.2 ^ 2 ∂((π.prod g1).prod g1) = 1 := by
    rw [integral_prod_mul (fun q : S × ℝ => f q.1 q.2) (fun x : ℝ => x ^ 2), g1_sq, mul_one]; exact ch.one
  have j1 : Mb ((π.prod g1).prod g1) (fun q : (S × ℝ) × ℝ => f q.1.1 q.1.2 * q.1.2 ^ 2) M := i2.fst (ν := g1)
  have j2 : Mb ((π.prod g1).prod g1) (fun q : (S × ℝ) × ℝ => f q.1.1 q.1.2 * q.2 ^ 2) 1 := ⟨iy, ey.le⟩
  have s1 := Real.sq_sqrt h0
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have mP : Measurable fun q : (S × ℝ) × ℝ => f q.1.1 q.1.2 * (√p * q.1.2 - √(1 - p) * q.2) ^ 2 := (hm.comp measurable_fst).mul (by fun_prop)
  have j3 : Mb ((π.prod g1).prod g1) (fun q : (S × ℝ) × ℝ => f q.1.1 q.1.2 * (√p * q.1.2 - √(1 - p) * q.2) ^ 2) (2 * M + 2 * 1) := by
    refine Mb.mono ((j1.cmul (a := 2) (by norm_num)).add (j2.cmul (a := 2) (by norm_num))) mP.aestronglyMeasurable (Eventually.of_forall fun q => mul_nonneg (ch.nn _ _) (sq_nonneg _)) (Eventually.of_forall fun q => ?_)
    have n0 := ch.nn q.1.1 q.1.2
    have : (√p * q.1.2 - √(1 - p) * q.2) ^ 2 ≤ 2 * q.1.2 ^ 2 + 2 * q.2 ^ 2 := by
      have a1 : (√p * q.1.2) ^ 2 ≤ q.1.2 ^ 2 := by rw [mul_pow, s1]; exact mul_le_of_le_one_left (sq_nonneg _) h1
      have a2 : (√(1 - p) * q.2) ^ 2 ≤ q.2 ^ 2 := by rw [mul_pow, s2]; exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
      nlinarith [sq_nonneg (√p * q.1.2 + √(1 - p) * q.2)]
    have := mul_le_mul_of_nonneg_left this n0
    linarith
  have j4 := j3.map R.measurable R.map_eq
  have e (q : (S × ℝ) × ℝ) : f q.1.1 (√p * q.1.2 + √(1 - p) * q.2) * (√p * (√p * q.1.2 + √(1 - p) * q.2) - √(1 - p) * (-√(1 - p) * q.1.2 + √p * q.2)) ^ 2 = f q.1.1 (√p * q.1.2 + √(1 - p) * q.2) * q.1.2 ^ 2 := by
    congr 2
    have : √p * (√p * q.1.2 + √(1 - p) * q.2) - √(1 - p) * (-√(1 - p) * q.1.2 + √p * q.2) = (√p ^ 2 + √(1 - p) ^ 2) * q.1.2 := by ring
    rw [this, s1, s2]; ring
  simp only [e] at j4
  have e3 : (fun q : S × ℝ => sm f p q.1 q.2 * q.2 ^ 2) = fun q : S × ℝ => ∫ z, f q.1 (√p * q.2 + √(1 - p) * z) * q.2 ^ 2 ∂g1 := by funext q; rw [integral_mul_const]; rfl
  rw [e3]
  refine ⟨j4.1.integral_prod_left, ?_⟩
  have := integral_prod _ j4.1
  rw [← this]; linarith [j4.2]
end Full
