import Full.Fh4
/-! **The comparison inequality** for a log-concave density ratio. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {h ℓ F : ℝ → ℝ} {K L t y : ℝ}

theorem int_five {a b c d e : ℝ → ℝ} (ia : Integrable a g1) (ib : Integrable b g1) (ic : Integrable c g1) (id : Integrable d g1) (ie : Integrable e g1) (α β γ δ : ℝ) :
    Integrable (fun z => α * a z + β * b z + γ * c z + δ * d z + e z) g1 ∧
      ∫ z, (α * a z + β * b z + γ * c z + δ * d z + e z) ∂g1 = α * ∫ z, a z ∂g1 + β * ∫ z, b z ∂g1 + γ * ∫ z, c z ∂g1 + δ * ∫ z, d z ∂g1 + ∫ z, e z ∂g1 := by
  have h1 : Integrable (fun z => α * a z + β * b z) g1 := (ia.const_mul α).add (ib.const_mul β)
  have h2 : Integrable (fun z => α * a z + β * b z + γ * c z) g1 := h1.add (ic.const_mul γ)
  have h3 : Integrable (fun z => α * a z + β * b z + γ * c z + δ * d z) g1 := h2.add (id.const_mul δ)
  exact ⟨h3.add ie, by rw [integral_add h3 ie, integral_add h2 (id.const_mul δ), integral_add h1 (ic.const_mul γ), integral_add (ia.const_mul α) (ib.const_mul β), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]⟩

namespace Lcv
variable (V : Lcv h ℓ K)
include V

theorem lc (up : Monotone fun x => ℓ x + L * x) : 0 ≤ L ∧ Continuous ℓ := by
  have key {x y : ℝ} (hxy : x ≤ y) : |ℓ x - ℓ y| ≤ L * (y - x) := by
    have a := V.an hxy
    have b := up hxy
    simp only at b
    rw [abs_of_nonneg (by linarith)]; linarith
  have L0 : 0 ≤ L := by have := (abs_nonneg _).trans (key zero_le_one); linarith
  refine ⟨L0, (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous⟩
  rw [Real.coe_toNNReal _ L0, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]; exact key h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]; exact key h

theorem dm : Measurable fun x => h x * ℓ x := V.cont.measurable.mul V.ml
theorem em : Measurable fun x => h x * ℓ x ^ 2 := V.cont.measurable.mul (V.ml.pow_const 2)
theorem ebd (x : ℝ) : |h x * ℓ x ^ 2| ≤ K * K * K := by
  rw [show h x * ℓ x ^ 2 = h x * ℓ x * ℓ x by ring, abs_mul]
  exact mul_le_mul (V.dbd x) (V.lb x) (abs_nonneg _) (by have := V.K0; positivity)

/-- **Variance bound on a line** for the score, whose slope lies in `[-L, 0]`. -/
theorem line (up : Monotone fun x => ℓ x + L * x) (u v : ℝ) :
    ∫ z, h (u + v * z) * ℓ (u + v * z) ^ 2 ∂g1 - (∫ z, h (u + v * z) * ℓ (u + v * z) ∂g1) ^ 2 / ∫ z, h (u + v * z) ∂g1 ≤
      -L * (∫ z, (u + v * z) * (h (u + v * z) * ℓ (u + v * z)) ∂g1 - (∫ z, h (u + v * z) * ℓ (u + v * z) ∂g1) * (∫ z, (u + v * z) * h (u + v * z) ∂g1) / ∫ z, h (u + v * z) ∂g1) := by
  obtain ⟨-, cl⟩ := V.lc up
  have ia := ln_ib V.cont.measurable V.abd u v
  have ib := ln_ib V.dm V.dbd u v
  have ie1 := ln_ib V.em V.ebd u v
  have ie2 := ln_ibx V.dm V.dbd u v
  have id := ln_ibx V.cont.measurable V.abd u v
  have A0 : 0 < ∫ z, h (u + v * z) ∂g1 := by
    refine (integral_pos_iff_support_of_nonneg (fun z => (V.pos _).le) ia).mpr ?_
    have : Function.support (fun z => h (u + v * z)) = univ := eq_univ_of_forall fun z => (V.pos _).ne'
    rw [this]; simp
  set A := ∫ z, h (u + v * z) ∂g1
  set B := ∫ z, h (u + v * z) * ℓ (u + v * z) ∂g1
  set E1 := ∫ z, h (u + v * z) * ℓ (u + v * z) ^ 2 ∂g1
  set E2 := ∫ z, (u + v * z) * (h (u + v * z) * ℓ (u + v * z)) ∂g1
  set D := ∫ z, (u + v * z) * h (u + v * z) ∂g1
  set c := B / A with hc
  have cA : c * A = B := div_mul_cancel₀ _ A0.ne'
  have iw : Integrable (fun z => h (u + v * z) * ℓ (u + v * z) - c * h (u + v * z)) g1 := ib.sub (ia.const_mul c)
  have ew : ∫ z, (h (u + v * z) * ℓ (u + v * z) - c * h (u + v * z)) ∂g1 = 0 := by rw [integral_sub ib (ia.const_mul c), integral_const_mul]; change B - c * A = 0; rw [cA, sub_self]
  obtain ⟨x0, hx0⟩ : c ∈ range ℓ := by
    refine mem_range_of_exists_le_of_exists_ge cl ?_ ?_
    · obtain ⟨z, hz⟩ := exists_le_integral iw
      rw [ew] at hz
      refine ⟨u + v * z, le_of_mul_le_mul_left ?_ (V.pos (u + v * z))⟩
      linarith
    · obtain ⟨z, hz⟩ := exists_integral_le iw
      rw [ew] at hz
      refine ⟨u + v * z, le_of_mul_le_mul_left ?_ (V.pos (u + v * z))⟩
      linarith
  have pt (x : ℝ) : 0 ≤ -(ℓ x - c) * (ℓ x - c + L * (x - x0)) := by
    rw [← hx0]
    rcases le_total x x0 with g | g
    · have a := V.an g
      have b := up g
      simp only at b
      nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ -(ℓ x - ℓ x0 + L * (x - x0)) by linarith)]
    · have a := V.an g
      have b := up g
      simp only at b
      exact mul_nonneg (by linarith) (by linarith)
  have j := int_five ie1 ie2 id ib (ia.const_mul (-(c ^ 2 + L * c * x0))) (-1) (-L) (L * c) (2 * c + L * x0)
  have k : 0 ≤ ∫ z, (-1 * (h (u + v * z) * ℓ (u + v * z) ^ 2) + -L * ((u + v * z) * (h (u + v * z) * ℓ (u + v * z))) + L * c * ((u + v * z) * h (u + v * z)) + (2 * c + L * x0) * (h (u + v * z) * ℓ (u + v * z)) +
      -(c ^ 2 + L * c * x0) * h (u + v * z)) ∂g1 := integral_nonneg fun z => by
    have a := mul_nonneg (V.pos (u + v * z)).le (pt (u + v * z))
    refine a.trans_eq ?_
    ring
  rw [j.2, integral_const_mul] at k
  change 0 ≤ -1 * E1 + -L * E2 + L * c * D + (2 * c + L * x0) * B + -(c ^ 2 + L * c * x0) * A at k
  have e1 : B ^ 2 / A = c * B := by rw [hc]; ring
  have e2 : B * D / A = c * D := by rw [hc]; ring
  rw [e1, e2]
  have e3 : (c ^ 2 + L * c * x0) * A = c * B + L * x0 * B := by rw [← cA]; ring
  nlinarith

/-- `E G ℓ(G) = 0`. -/
theorem xl : Integrable (fun x => x * (h x * ℓ x)) g1 ∧ ∫ x, x * (h x * ℓ x) ∂g1 = 0 := by
  have ih : Integrable h g1 := by have := ln_ib V.cont.measurable V.abd 0 1; simpa using this
  have i1 : Integrable (fun x => x * h x) g1 := by have := ln_ibx V.cont.measurable V.abd 0 1; simpa using this
  have i2 : Integrable (fun x => x * (h x * ℓ x)) g1 := by have := ln_ibx V.dm V.dbd 0 1; simpa using this
  have i3 : Integrable (fun x => x * (x * h x)) g1 := by
    have := g1_sq_int.mul_bdd (c := K) V.cont.aestronglyMeasurable (Eventually.of_forall fun x => V.abd x)
    exact this.congr (Eventually.of_forall fun x => by ring)
  have d (x : ℝ) : HasDerivAt (fun x => x * h x) (h x + x * (h x * ℓ x)) x := by
    have := (hasDerivAt_id' x).mul (V.der x)
    convert! this using 1; ring
  have s := stein d i1 (ih.add i2) i3
  rw [integral_add ih i2] at s
  have q := V.sq
  have : ∫ x, x * (x * h x) ∂g1 = ∫ x, x ^ 2 * h x ∂g1 := integral_congr_ae (Eventually.of_forall fun x => by ring)
  exact ⟨i2, by linarith⟩

/-- **Comparison of Fisher informations** at two levels. -/
theorem step (up : Monotone fun x => ℓ x + L * x) (t0 : 0 < t) (t1 : t < 1) :
    ∫ x, h x * ℓ x ^ 2 ∂g1 ≤ (1 + L * (1 - t)) * ((∫ b, hsd h t b * fsd h t b ^ 2 ∂g1) / t) := by
  have st := Real.sqrt_pos.mpr t0
  have sq := Real.sq_sqrt t0.le
  have sq' := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
  have toI {F : ℝ → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ x, |F x| ≤ B) : Integrable F g1 := by have := ln_ib mF hB 0 1; simpa using this
  set A := hsd h t with hA
  set B := hsd (fun x => h x * ℓ x) t with hB
  set E1 := hsd (fun x => h x * ℓ x ^ 2) t with hE1
  set E2 := hsd (fun x => x * (h x * ℓ x)) t with hE2
  have A0 (y : ℝ) : 0 < A y := V.hpos t y
  have x2 := V.xl
  have i1 := hsd_int t0.le t1.le V.em (toI V.em V.ebd)
  have i2 := hsd_int t0.le t1.le (measurable_id'.mul V.dm) x2.1
  have i3 := hsd_yint t0.le t1.le V.dm (toI V.dm V.dbd) x2.1
  rw [x2.2, mul_zero] at i3
  change Integrable E2 g1 ∧ ∫ y, E2 y ∂g1 = ∫ x, x * (h x * ℓ x) ∂g1 at i2
  rw [x2.2] at i2
  have D (y : ℝ) : hsd (fun x => x * h x) t y = √t * y * A y + (1 - t) * B y := by
    have a := ln_ib V.cont.measurable V.abd (√t * y) √(1 - t)
    have b := ln_ib V.dm V.dbd (√t * y) √(1 - t)
    have zz : Integrable (fun z => z * h (√t * y + √(1 - t) * z)) g1 := g1_id_int.mul_bdd (c := K) (V.cont.measurable.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => V.abd _)
    have d (z : ℝ) : HasDerivAt (fun z => h (√t * y + √(1 - t) * z)) (√(1 - t) * (h (√t * y + √(1 - t) * z) * ℓ (√t * y + √(1 - t) * z))) z := by
      have := (V.der (√t * y + √(1 - t) * z)).comp z (((hasDerivAt_id' z).const_mul √(1 - t)).const_add (√t * y))
      convert! this using 1; ring
    have s := stein d a (b.const_mul _) zz
    rw [integral_const_mul] at s
    have e : hsd (fun x => x * h x) t y = ∫ z, (√t * y * h (√t * y + √(1 - t) * z) + √(1 - t) * (z * h (√t * y + √(1 - t) * z))) ∂g1 := integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e, integral_add (a.const_mul _) (zz.const_mul _), integral_const_mul, integral_const_mul, s, ← mul_assoc, ← pow_two, sq']; rfl
  have pt (y : ℝ) : E1 y ≤ (1 + L * (1 - t)) * (B y ^ 2 / A y) + (-L * E2 y + L * √t * (y * B y)) := by
    have l := V.line up (√t * y) √(1 - t)
    change E1 y - B y ^ 2 / A y ≤ -L * (E2 y - B y * hsd (fun x => x * h x) t y / A y) at l
    rw [D] at l
    have : B y * (√t * y * A y + (1 - t) * B y) / A y = √t * (y * B y) + (1 - t) * (B y ^ 2 / A y) := by have := (A0 y).ne'; field_simp
    rw [this] at l
    linarith
  have bb (y : ℝ) : |B y| ≤ K * A y := by
    have a := ln_ib V.cont.measurable V.abd (√t * y) √(1 - t)
    refine abs_integral_le_integral_abs.trans ?_
    rw [hA]; unfold hsd
    rw [← integral_const_mul]
    refine integral_mono (ln_ib V.dm V.dbd _ _).abs (a.const_mul K) fun z => ?_
    simp only
    rw [abs_mul, abs_of_pos (V.pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (V.lb _) (V.pos _).le
  have mA : Measurable A := (continuous_iff_continuousAt.mpr fun x => (V.hder t x).continuousAt).measurable
  have iA : Integrable A g1 := (hsd_int t0.le t1.le V.cont.measurable (toI V.cont.measurable V.abd)).1
  have iB : Integrable B g1 := (hsd_int t0.le t1.le V.dm (toI V.dm V.dbd)).1
  have iq : Integrable (fun y => B y ^ 2 / A y) g1 := by
    refine (iA.const_mul (K ^ 2)).mono' ((iB.aestronglyMeasurable.pow 2).div₀ mA.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (A0 y).le), div_le_iff₀ (A0 y), ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (bb y) 2
    linarith
  have j1 : Integrable (fun y => -L * E2 y) g1 := i2.1.const_mul (-L)
  have j2 : Integrable (fun y => L * √t * (y * B y)) g1 := i3.1.const_mul (L * √t)
  have j3 : Integrable (fun y => -L * E2 y + L * √t * (y * B y)) g1 := j1.add j2
  have j4 : Integrable (fun y => (1 + L * (1 - t)) * (B y ^ 2 / A y)) g1 := iq.const_mul _
  have m := integral_mono i1.1 (j4.add j3) pt
  have e : ∫ y, ((1 + L * (1 - t)) * (B y ^ 2 / A y) + (-L * E2 y + L * √t * (y * B y))) ∂g1 = (1 + L * (1 - t)) * ∫ y, B y ^ 2 / A y ∂g1 := by
    rw [integral_add j4 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, i2.2, i3.2]
    ring
  have e2 : (∫ b, A b * fsd h t b ^ 2 ∂g1) / t = ∫ y, B y ^ 2 / A y ∂g1 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := (A0 y).ne'
    simp only [V.hfsd t y]
    change A y * (√t * B y / A y) ^ 2 / t = _
    rw [div_pow, mul_pow, sq]; field_simp
  rw [e2, ← e, ← i1.2]
  exact m
end Lcv
end Full
