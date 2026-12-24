import Full.Cav
/-! Scalar functions of a smooth channel: the score of the smoothed density, the conditional mean, and their inverse coordinates. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Integration by parts for the Gaussian law. -/
theorem stein {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (i : Integrable f g1) (i' : Integrable f' g1)
    (ix : Integrable (fun x => x * f x) g1) : ∫ x, x * f x ∂g1 = ∫ x, f' x ∂g1 := by
  have d (x : ℝ) : HasDerivAt (fun x => ph x * f x) (ph x * f' x - ph x * (x * f x)) x := by
    convert! (ph_deriv x).mul (hd x) using 1; ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable d ((g1_intble.mp i').sub (g1_intble.mp ix)) (g1_intble.mp i)
  rw [integral_sub (g1_intble.mp i') (g1_intble.mp ix), ← g1_vol, ← g1_vol] at h
  linarith

theorem g1_lin : ∫ x : ℝ, x ∂g1 = 0 := by simp [g1, integral_id_gaussianReal]

theorem g1_sq_int : Integrable (fun x : ℝ => x ^ 2) g1 := by
  have := norm_sq_int (E := ℝ)
  rw [std_real] at this
  simpa using this

theorem g1_sq : ∫ x : ℝ, x ^ 2 ∂g1 = 1 := by
  have := norm_sq_mean (E := ℝ)
  rw [std_real] at this
  simpa using this

theorem g1_id_int : Integrable (fun x : ℝ => x) g1 := by
  refine (abs_g1_int).mono' (by fun_prop) (Eventually.of_forall fun x => le_rfl)

section
variable {f f1 f2 : ℝ → ℝ} {C Λ Λ' p : ℝ}

theorem gm_deriv (h : BL f C Λ) (hd : ∀ x, HasDerivAt f (f1 x) x) (h1 : BL f1 Λ Λ') (p u : ℝ) : HasDerivAt (gm f p) (gm f1 p u) u := by
  have mf := h.meas
  have mf1 := h1.meas
  have m (w : ℝ) : Measurable fun z => f (w + √(1 - p) * z) := mf.comp (by fun_prop)
  have m' : Measurable fun z => f1 (u + √(1 - p) * z) := mf1.comp (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (F := fun w z => f (w + √(1 - p) * z)) (F' := fun w z => f1 (w + √(1 - p) * z))
    (bound := fun _ => Λ) (s := univ) univ_mem (Eventually.of_forall fun w => (m w).aestronglyMeasurable)
    (Integrable.of_bound (m u).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)) m'.aestronglyMeasurable
    (Eventually.of_forall fun z w _ => h1.bd _) (integrable_const _) (Eventually.of_forall fun z w _ => ?_)).2
  exact (hd (w + √(1 - p) * z)).comp_add_const w (√(1 - p) * z)

variable (h : BL f C Λ) (hd : ∀ x, HasDerivAt f (f1 x) x) (h1 : BL f1 Λ Λ')
include h
theorem line_int (p u : ℝ) : Integrable (fun z => f (u + √(1 - p) * z)) g1 :=
  Integrable.of_bound (h.meas.comp (by fun_prop : Measurable fun z => u + √(1 - p) * z)).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)

theorem line_mul (p u : ℝ) {k : ℝ → ℝ} (hk : Integrable k g1) : Integrable (fun z => k z * f (u + √(1 - p) * z)) g1 :=
  hk.mul_bdd (h.meas.comp (by fun_prop : Measurable fun z => u + √(1 - p) * z)).aestronglyMeasurable (Eventually.of_forall fun z => h.bd _)

include hd h1
theorem gm_z (p u : ℝ) : ∫ z, z * f (u + √(1 - p) * z) ∂g1 = √(1 - p) * gm f1 p u := by
  have d (z : ℝ) : HasDerivAt (fun z => f (u + √(1 - p) * z)) (√(1 - p) * f1 (u + √(1 - p) * z)) z := by
    have := (hd (u + √(1 - p) * z)).comp z (((hasDerivAt_id z).const_mul (√(1 - p))).const_add u)
    convert! this using 1; simp; ring
  rw [stein d (line_int h p u) ((line_int h1 p u).const_mul _) (line_mul h p u g1_id_int), integral_const_mul]; rfl

theorem gm_zz {Λ'' : ℝ} (hd1 : ∀ x, HasDerivAt f1 (f2 x) x) (h2 : BL f2 Λ' Λ'') (hp : p ≤ 1) (u : ℝ) :
    ∫ z, z ^ 2 * f (u + √(1 - p) * z) ∂g1 = gm f p u + (1 - p) * gm f2 p u := by
  have d (z : ℝ) : HasDerivAt (fun z => z * f (u + √(1 - p) * z)) (f (u + √(1 - p) * z) + √(1 - p) * (z * f1 (u + √(1 - p) * z))) z := by
    have := (hasDerivAt_id z).mul ((hd (u + √(1 - p) * z)).comp z (((hasDerivAt_id z).const_mul (√(1 - p))).const_add u))
    convert! this using 1; simp; ring
  have i1 := line_mul h1 p u g1_id_int
  have e : ∫ z, z ^ 2 * f (u + √(1 - p) * z) ∂g1 = ∫ z, z * (z * f (u + √(1 - p) * z)) ∂g1 :=
    integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have i2 : Integrable (fun z => z * (z * f (u + √(1 - p) * z))) g1 :=
    (line_mul h p u g1_sq_int).congr (Eventually.of_forall fun z => by simp only; ring)
  rw [e, stein d (line_mul h p u g1_id_int) ((line_int h p u).fun_add (i1.const_mul _)) i2, integral_add (line_int h p u) (i1.const_mul _), integral_const_mul,
    gm_z h1 hd1 h2, ← mul_assoc, Real.mul_self_sqrt (by linarith)]
  rfl
end

/-- A bounded channel, bounded below, with two bounded Lipschitz derivatives. -/
structure Smo {S : Type} [MeasurableSpace S] (h h1 h2 : S → ℝ → ℝ) (c C Λ : ℝ) : Prop extends Tam h c C Λ where
  d1 : ∀ m x, HasDerivAt (h m) (h1 m x) x
  d2 : ∀ m x, HasDerivAt (h1 m) (h2 m x) x
  b1 : ∀ m, BL (h1 m) Λ Λ
  b2 : ∀ m, BL (h2 m) Λ Λ
  m0 : Measurable (Function.uncurry h)
  m1 : Measurable (Function.uncurry h1)
  m2 : Measurable (Function.uncurry h2)

variable {S : Type} [MeasurableSpace S] {h h1 h2 : S → ℝ → ℝ} {c C Λ p : ℝ}

/-- Score of the smoothed density. -/
def sc (h h1 : S → ℝ → ℝ) (p : ℝ) (m : S) (u : ℝ) : ℝ := gm (h1 m) p u / gm (h m) p u
/-- Derivative of the score. -/
def sc1 (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (m : S) (u : ℝ) : ℝ := gm (h2 m) p u / gm (h m) p u - sc h h1 p m u ^ 2
/-- Conditional mean of the hidden coordinate. -/
def rg (h h1 : S → ℝ → ℝ) (p : ℝ) (m : S) (u : ℝ) : ℝ := u + (1 - p) * sc h h1 p m u

namespace BL
variable {f g : ℝ → ℝ} {A B A' B' : ℝ}
theorem mul (hf : BL f A B) (hg : BL g A' B') : BL (fun x => f x * g x) (A * A') (A * B' + A' * B) := by
  refine ⟨fun x => by rw [abs_mul]; exact mul_le_mul (hf.bd x) (hg.bd x) (abs_nonneg _) hf.nn, fun x y => ?_⟩
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hf.bd x) (hg.lip x y) (abs_nonneg _) hf.nn
  have h2 := mul_le_mul (hg.bd y) (hf.lip x y) (abs_nonneg _) hg.nn
  linarith

theorem sub (hf : BL f A B) (hg : BL g A' B') : BL (fun x => f x - g x) (A + A') (B + B') := by
  refine ⟨fun x => (abs_sub _ _).trans (add_le_add (hf.bd x) (hg.bd x)), fun x y => ?_⟩
  have e : f x - g x - (f y - g y) = (f x - f y) - (g x - g y) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (hf.lip x y) (hg.lip x y)).trans (le_of_eq (by ring)))

theorem inv (hf : BL f A B) {k : ℝ} (hk : 0 < k) (lo : ∀ x, k ≤ f x) : BL (fun x => (f x)⁻¹) k⁻¹ (B / k ^ 2) := by
  have p (x : ℝ) : 0 < f x := hk.trans_le (lo x)
  refine ⟨fun x => by rw [abs_of_pos (inv_pos.mpr (p x))]; exact inv_anti₀ hk (lo x), fun x y => ?_⟩
  rw [inv_sub_inv (p x).ne' (p y).ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos (p x) (p y)), div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hf.nn' (abs_nonneg _)) (hf.lip x y) (by positivity) (by rw [sq]; exact mul_le_mul (lo x) (lo y) hk.le (p x).le)

theorem comp (hf : BL f A B) {k : ℝ → ℝ} {L : ℝ} (hk : ∀ x y, |k x - k y| ≤ L * |x - y|) : BL (fun x => f (k x)) A (B * L) :=
  ⟨fun _ => hf.bd _, fun x y => (hf.lip _ _).trans ((mul_le_mul_of_nonneg_left (hk x y) hf.nn').trans (le_of_eq (by ring)))⟩

theorem mono (hf : BL f A B) (ha : A ≤ A') (hb : B ≤ B') : BL f A' B' :=
  ⟨fun x => (hf.bd x).trans ha, fun x y => (hf.lip x y).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))⟩
end BL

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem gm_lo (p : ℝ) (m : S) (u : ℝ) : c ≤ gm (h m) p u := (T.gm_rng m p u).1
theorem gm_pos (p : ℝ) (m : S) (u : ℝ) : 0 < gm (h m) p u := T.pos.trans_le (T.gm_lo p m u)

theorem inv_bl (p : ℝ) (m : S) : BL (fun u => (gm (h m) p u)⁻¹) c⁻¹ (Λ / c ^ 2) := (gm_bl (T.bl m) p).inv T.pos (T.gm_lo p m)

/-- Uniform bound and Lipschitz constant for the score. -/
theorem sc_bl : ∃ K, 0 ≤ K ∧ ∀ p m, BL (sc h h1 p m) K K ∧ BL (sc1 h h1 h2 p m) K K := by
  by_cases hS : Nonempty S
  swap
  · exact ⟨0, le_rfl, fun _ m => (hS ⟨m⟩).elim⟩
  obtain ⟨m₀⟩ := hS
  have hΛ := (T.bl m₀).nn'
  have c0 := T.pos
  set a := Λ * c⁻¹
  set b := Λ * (Λ / c ^ 2) + c⁻¹ * Λ
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have e1 (p : ℝ) (m : S) : BL (sc h h1 p m) a b := (gm_bl (T.b1 m) p).mul (T.inv_bl p m)
  have e2 (p : ℝ) (m : S) : BL (sc1 h h1 h2 p m) (a + a * a) (b + (a * b + a * b)) := by
    have := ((gm_bl (T.b2 m) p).mul (T.inv_bl p m)).sub ((e1 p m).mul (e1 p m))
    have e : sc1 h h1 h2 p m = fun u => gm (h2 m) p u * (gm (h m) p u)⁻¹ - sc h h1 p m u * sc h h1 p m u := by
      funext u; simp only [sc1, div_eq_mul_inv, sq]
    rw [e]; exact this
  refine ⟨a + b + a * a + 2 * (a * b), by positivity, fun p m => ⟨(e1 p m).mono ?_ ?_, (e2 p m).mono ?_ ?_⟩⟩ <;> nlinarith [mul_nonneg a0 a0, mul_nonneg a0 b0]

theorem gm_log (p : ℝ) (m : S) (u : ℝ) : HasDerivAt (fun u => Real.log (gm (h m) p u)) (sc h h1 p m u) u :=
  (gm_deriv (T.bl m) (T.d1 m) (T.b1 m) p u).log (T.gm_pos p m u).ne'

theorem sc_deriv (p : ℝ) (m : S) (u : ℝ) : HasDerivAt (sc h h1 p m) (sc1 h h1 h2 p m u) u := by
  have hd := (gm_deriv (T.b1 m) (T.d2 m) (T.b2 m) p u).div (gm_deriv (T.bl m) (T.d1 m) (T.b1 m) p u) (T.gm_pos p m u).ne'
  have := (T.gm_pos p m u).ne'
  have e : sc1 h h1 h2 p m u = (gm (h2 m) p u * gm (h m) p u - gm (h1 m) p u * gm (h1 m) p u) / gm (h m) p u ^ 2 := by
    unfold sc1 sc; field_simp
  rw [e]; exact hd

theorem rg_deriv (p : ℝ) (m : S) (u : ℝ) : HasDerivAt (rg h h1 p m) (1 + (1 - p) * sc1 h h1 h2 p m u) u :=
  (hasDerivAt_id u).add ((T.sc_deriv p m u).const_mul (1 - p))

/-- The conditional mean. -/
theorem rg_mean (hp : p ≤ 1) (m : S) (u : ℝ) : ∫ z, (u + √(1 - p) * z) * h m (u + √(1 - p) * z) ∂g1 = rg h h1 p m u * gm (h m) p u := by
  have i1 := line_int (T.bl m) p u
  have i2 := line_mul (T.bl m) p u g1_id_int
  have e : ∫ z, (u + √(1 - p) * z) * h m (u + √(1 - p) * z) ∂g1 = ∫ z, (u * h m (u + √(1 - p) * z) + √(1 - p) * (z * h m (u + √(1 - p) * z))) ∂g1 :=
    integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [e, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, gm_z (T.bl m) (T.d1 m) (T.b1 m), ← mul_assoc,
    Real.mul_self_sqrt (by linarith)]
  have := (T.gm_pos p m u).ne'
  change u * gm (h m) p u + (1 - p) * gm (h1 m) p u = _
  unfold rg sc; field_simp

/-- The conditional variance is bounded below, so the conditional mean is strictly increasing. -/
theorem rg_slope (hp : p < 1) (m : S) (u : ℝ) : c / C ≤ 1 + (1 - p) * sc1 h h1 h2 p m u := by
  have c0 := T.pos
  have hC : 0 < C := c0.trans_le ((T.gm_rng m p u).1.trans (T.gm_rng m p u).2)
  have q0 : 0 < 1 - p := by linarith
  have τ2 : √(1 - p) * √(1 - p) = 1 - p := Real.mul_self_sqrt q0.le
  set D := gm (h m) p u with hD
  have D0 : 0 < D := T.gm_pos p m u
  set a := rg h h1 p m u with ha
  have i1 := line_int (T.bl m) p u
  have i2 := line_mul (T.bl m) p u g1_id_int
  have i3 := line_mul (T.bl m) p u g1_sq_int
  have e1 : ∫ z, (u + √(1 - p) * z - a) ^ 2 * h m (u + √(1 - p) * z) ∂g1 = (1 - p) * (1 + (1 - p) * sc1 h h1 h2 p m u) * D := by
    have e : ∫ z, (u + √(1 - p) * z - a) ^ 2 * h m (u + √(1 - p) * z) ∂g1 =
        ∫ z, ((u - a) ^ 2 * h m (u + √(1 - p) * z) + 2 * (u - a) * √(1 - p) * (z * h m (u + √(1 - p) * z)) + (1 - p) * (z ^ 2 * h m (u + √(1 - p) * z))) ∂g1 :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only; linear_combination (z ^ 2 * h m (u + √(1 - p) * z)) * τ2)
    rw [e, integral_add ((i1.const_mul _).fun_add (i2.const_mul _)) (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, gm_z (T.bl m) (T.d1 m) (T.b1 m), gm_zz (T.bl m) (T.d1 m) (T.b1 m) (T.d2 m) (T.b2 m) hp.le]
    have e3 : 2 * (u - a) * √(1 - p) * (√(1 - p) * gm (h1 m) p u) = 2 * (u - a) * (1 - p) * gm (h1 m) p u := by linear_combination (2 * (u - a) * gm (h1 m) p u) * τ2
    rw [e3, ha]
    change (u - rg h h1 p m u) ^ 2 * D + 2 * (u - rg h h1 p m u) * (1 - p) * gm (h1 m) p u + (1 - p) * (D + (1 - p) * gm (h2 m) p u) = _
    unfold rg sc1 sc
    rw [← hD]; field_simp; ring
  have e2 : (1 - p) * c ≤ ∫ z, (u + √(1 - p) * z - a) ^ 2 * h m (u + √(1 - p) * z) ∂g1 := by
    have j : Integrable (fun z : ℝ => (u - a) ^ 2 * 1 + 2 * (u - a) * √(1 - p) * z + (1 - p) * z ^ 2) g1 :=
      ((integrable_const _).fun_add (g1_id_int.const_mul _)).fun_add (g1_sq_int.const_mul _)
    have k0 : ∫ z : ℝ, ((u - a) ^ 2 * 1 + 2 * (u - a) * √(1 - p) * z + (1 - p) * z ^ 2) ∂g1 = (u - a) ^ 2 + (1 - p) := by
      rw [integral_add ((integrable_const _).fun_add (g1_id_int.const_mul _)) (g1_sq_int.const_mul _), integral_add (integrable_const _) (g1_id_int.const_mul _),
        integral_const_mul, integral_const_mul (2 * (u - a) * √(1 - p)) (fun z : ℝ => z), integral_const_mul (1 - p) (fun z : ℝ => z ^ 2), g1_lin, g1_sq]
      simp
    have i4 : Integrable (fun z => (u + √(1 - p) * z - a) ^ 2 * h m (u + √(1 - p) * z)) g1 := by
      refine (((i1.const_mul ((u - a) ^ 2)).fun_add (i2.const_mul (2 * (u - a) * √(1 - p)))).fun_add (i3.const_mul (1 - p))).congr (Eventually.of_forall fun z => ?_)
      simp only; linear_combination -(z ^ 2 * h m (u + √(1 - p) * z)) * τ2
    have h3 := integral_mono (j.const_mul c) i4 fun z => by
      have e : (u - a) ^ 2 * 1 + 2 * (u - a) * √(1 - p) * z + (1 - p) * z ^ 2 = (u + √(1 - p) * z - a) ^ 2 := by linear_combination -(z ^ 2) * τ2
      simp only
      rw [e, mul_comm]; exact mul_le_mul_of_nonneg_left (T.lo m _) (sq_nonneg _)
    rw [integral_const_mul, k0] at h3
    nlinarith [mul_nonneg c0.le (sq_nonneg (u - a))]
  rw [e1] at e2
  have e4 : c ≤ (1 + (1 - p) * sc1 h h1 h2 p m u) * D := by
    have : (1 - p) * c ≤ (1 - p) * ((1 + (1 - p) * sc1 h h1 h2 p m u) * D) := by linarith
    exact le_of_mul_le_mul_left this q0
  have e5 : 0 < 1 + (1 - p) * sc1 h h1 h2 p m u := by
    by_contra! hc
    have := mul_nonpos_of_nonpos_of_nonneg hc D0.le
    linarith
  rw [div_le_iff₀ hC]
  exact e4.trans (mul_le_mul_of_nonneg_left (T.gm_rng m p u).2 e5.le)

theorem rg_mono (hp : p < 1) (m : S) : StrictMono (rg h h1 p m) := by
  refine strictMono_of_deriv_pos fun u => ?_
  rw [(T.rg_deriv p m u).deriv]
  have c0 := T.pos
  have hC : 0 < C := c0.trans_le ((T.gm_rng m p u).1.trans (T.gm_rng m p u).2)
  exact (div_pos c0 hC).trans_le (T.rg_slope hp m u)

theorem rg_cont (p : ℝ) (m : S) : Continuous (rg h h1 p m) := continuous_iff_continuousAt.mpr fun u => (T.rg_deriv p m u).continuousAt

theorem rg_surj (m : S) : Function.Surjective (rg h h1 p m) := fun w => by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  have b (u : ℝ) : |(1 - p) * sc h h1 p m u| ≤ |1 - p| * K := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hK p m).1.bd u) (abs_nonneg _)
  refine mem_range_of_exists_le_of_exists_ge (T.rg_cont p m) ⟨w - |1 - p| * K, ?_⟩ ⟨w + |1 - p| * K, ?_⟩
  · have := (abs_le.mp (b (w - |1 - p| * K))).2; unfold rg; linarith
  · have := (abs_le.mp (b (w + |1 - p| * K))).1; unfold rg; linarith

end Smo

/-- Inverse of the conditional mean. -/
def ri (h h1 : S → ℝ → ℝ) (p : ℝ) (m : S) (w : ℝ) : ℝ := Function.invFun (rg h h1 p m) w
/-- The score as a function of the conditional mean. -/
def ks (h h1 : S → ℝ → ℝ) (p : ℝ) (m : S) (w : ℝ) : ℝ := sc h h1 p m (ri h h1 p m w)
/-- Its derivative. -/
def ks1 (h h1 h2 : S → ℝ → ℝ) (p : ℝ) (m : S) (w : ℝ) : ℝ :=
  sc1 h h1 h2 p m (ri h h1 p m w) * (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w))⁻¹

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem rg_ri (m : S) (w : ℝ) : rg h h1 p m (ri h h1 p m w) = w := Function.invFun_eq (T.rg_surj m w)
theorem ri_rg (hp : p < 1) (m : S) (u : ℝ) : ri h h1 p m (rg h h1 p m u) = u := Function.leftInverse_invFun (T.rg_mono hp m).injective u
theorem ks_rg (hp : p < 1) (m : S) (u : ℝ) : ks h h1 p m (rg h h1 p m u) = sc h h1 p m u := by rw [ks, T.ri_rg hp]
theorem ks1_rg (hp : p < 1) (m : S) (u : ℝ) : ks1 h h1 h2 p m (rg h h1 p m u) = sc1 h h1 h2 p m u * (1 + (1 - p) * sc1 h h1 h2 p m u)⁻¹ := by
  rw [ks1, T.ri_rg hp]

theorem ri_lip (hp : p < 1) (m : S) (w w' : ℝ) : |ri h h1 p m w - ri h h1 p m w'| ≤ C / c * |w - w'| := by
  have c0 := T.pos
  have hC : 0 < C := c0.trans_le ((T.gm_rng m p 0).1.trans (T.gm_rng m p 0).2)
  have key {x y : ℝ} (hxy : x ≤ y) : c / C * (y - x) ≤ rg h h1 p m y - rg h h1 p m x :=
    mul_sub_le_image_sub_of_le_deriv (fun u => (T.rg_deriv p m u).differentiableAt) (fun u => by rw [(T.rg_deriv p m u).deriv]; exact T.rg_slope hp m u) hxy
  have k2 {x y : ℝ} (hxy : x ≤ y) : y - x ≤ C / c * (rg h h1 p m y - rg h h1 p m x) := by
    have := mul_le_mul_of_nonneg_left (key hxy) (by positivity : 0 ≤ C / c)
    refine le_trans (le_of_eq ?_) this; field_simp
  rcases le_total (ri h h1 p m w) (ri h h1 p m w') with hw | hw
  · have h3 := k2 hw
    rw [T.rg_ri, T.rg_ri] at h3
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hw), abs_sub_comm]
    exact h3.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · have h3 := k2 hw
    rw [T.rg_ri, T.rg_ri] at h3
    rw [abs_of_nonneg (sub_nonneg.mpr hw)]
    exact h3.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem ri_deriv (hp : p < 1) (m : S) (w : ℝ) : HasDerivAt (ri h h1 p m) (1 + (1 - p) * sc1 h h1 h2 p m (ri h h1 p m w))⁻¹ w := by
  have c0 := T.pos
  have hC : 0 < C := c0.trans_le ((T.gm_rng m p 0).1.trans (T.gm_rng m p 0).2)
  have hl : LipschitzWith (C / c).toNNReal (ri h h1 p m) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]; exact T.ri_lip hp m x y
  exact HasDerivAt.of_local_left_inverse hl.continuous.continuousAt (T.rg_deriv p m _) ((div_pos c0 hC).trans_le (T.rg_slope hp m _)).ne'
    (Eventually.of_forall fun y => T.rg_ri m y)

theorem ks_deriv (hp : p < 1) (m : S) (w : ℝ) : HasDerivAt (ks h h1 p m) (ks1 h h1 h2 p m w) w :=
  (T.sc_deriv p m _).comp w (T.ri_deriv hp m w)

/-- Uniform bounds in the coordinate of the conditional mean. -/
theorem ks_bl (hp : p < 1) : ∃ K, 0 ≤ K ∧ ∀ m, BL (ks h h1 p m) K K ∧ BL (ks1 h h1 h2 p m) K K := by
  obtain ⟨K, K0, hK⟩ := T.sc_bl
  by_cases hS : Nonempty S
  swap
  · exact ⟨0, le_rfl, fun m => (hS ⟨m⟩).elim⟩
  obtain ⟨m₀⟩ := hS
  have c0 := T.pos
  have hC : 0 < C := c0.trans_le ((T.gm_rng m₀ p 0).1.trans (T.gm_rng m₀ p 0).2)
  have k0 : 0 < c / C := div_pos c0 hC
  have q0 : 0 < 1 - p := by linarith
  have e1 (m : S) := (hK p m).1.comp (T.ri_lip hp m)
  have s1 (m : S) : BL (fun u => 1 + (1 - p) * sc1 h h1 h2 p m u) (1 + (1 - p) * K) ((1 - p) * K) := by
    refine ⟨fun u => (abs_add_le _ _).trans ?_, fun u w => ?_⟩
    · rw [abs_one, abs_mul, abs_of_pos q0]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hK p m).2.bd u) q0.le)
    · have e : 1 + (1 - p) * sc1 h h1 h2 p m u - (1 + (1 - p) * sc1 h h1 h2 p m w) = (1 - p) * (sc1 h h1 h2 p m u - sc1 h h1 h2 p m w) := by ring
      rw [e, abs_mul, abs_of_pos q0, mul_assoc]; exact mul_le_mul_of_nonneg_left ((hK p m).2.lip u w) q0.le
  have e2 (m : S) := ((hK p m).2.mul ((s1 m).inv k0 (T.rg_slope hp m))).comp (T.ri_lip hp m)
  set a := K * (C / c)
  set b := K * (c / C)⁻¹
  set d := (K * ((1 - p) * K / (c / C) ^ 2) + (c / C)⁻¹ * K) * (C / c)
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have d0 : 0 ≤ d := by positivity
  exact ⟨K + a + b + d, by positivity, fun m => ⟨(e1 m).mono (by linarith) (by linarith), (e2 m).mono (by linarith) (by linarith)⟩⟩

theorem sc_meas (p : ℝ) : Measurable (Function.uncurry (sc h h1 p)) := (gmm_meas T.m1 p).div (gmm_meas T.m0 p)
theorem sc1_meas (p : ℝ) : Measurable (Function.uncurry (sc1 h h1 h2 p)) :=
  ((gmm_meas T.m2 p).div (gmm_meas T.m0 p)).sub ((T.sc_meas p).pow_const 2)
theorem rg_meas (p : ℝ) : Measurable (Function.uncurry (rg h h1 p)) := measurable_snd.add ((T.sc_meas p).const_mul _)
theorem ri_meas (hp : p < 1) : Measurable (Function.uncurry (ri h h1 p)) := by
  refine measurable_of_Iic fun a => ?_
  have e : Function.uncurry (ri h h1 p) ⁻¹' Iic a = {q : S × ℝ | q.2 ≤ rg h h1 p q.1 a} := by
    ext ⟨m, w⟩
    change ri h h1 p m w ≤ a ↔ w ≤ rg h h1 p m a
    rw [← (T.rg_mono hp m).le_iff_le, T.rg_ri]
  rw [e]
  exact measurableSet_le measurable_snd ((T.rg_meas p).comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, a)))
theorem ks_meas (hp : p < 1) : Measurable (Function.uncurry (ks h h1 p)) := (T.sc_meas p).comp (measurable_fst.prodMk (T.ri_meas hp))
theorem ks1_meas (hp : p < 1) : Measurable (Function.uncurry (ks1 h h1 h2 p)) := by
  have m := (T.sc1_meas p).comp (measurable_fst.prodMk (T.ri_meas hp))
  exact m.mul ((m.const_mul _).const_add _).inv
end Smo

end Full
