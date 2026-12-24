import Full.Lip
import Mathlib.Analysis.Calculus.DerivativeTest
/-! Derivatives of the entropy function in the angle, and the second order condition at its maximizer. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Average of `f` over the second coordinate after a rotation. -/
def tr (f : ℝ → ℝ) (θ B : ℝ) : ℝ := ∫ z, f (Real.cos θ * B + Real.sin θ * z) ∂g1
/-- Its derivative in the angle, for the derivative `f`. -/
def trd (f : ℝ → ℝ) (θ B : ℝ) : ℝ := ∫ z, f (Real.cos θ * B + Real.sin θ * z) * (-Real.sin θ * B + Real.cos θ * z) ∂g1

section
variable {f f1 : ℝ → ℝ} {C Λ Λ' : ℝ}

theorem g1_abs_le : ∫ x : ℝ, |x| ∂g1 ≤ 1 := by
  have h : ∫ x : ℝ, |x| ∂g1 ≤ ∫ x : ℝ, (1 + x ^ 2) / 2 ∂g1 :=
    integral_mono abs_g1_int (((integrable_const _).add g1_sq_int).div_const 2) fun x => by
      have := sq_nonneg (|x| - 1); rw [sub_sq, sq_abs] at this; simp only; linarith
  rw [integral_div, integral_add (integrable_const _) g1_sq_int, g1_sq] at h
  simp only [integral_const, probReal_univ, smul_eq_mul] at h
  linarith

theorem tr_meas (mf : Measurable f) (θ : ℝ) : Measurable (tr f θ) := by
  have : StronglyMeasurable fun p : ℝ × ℝ => f (Real.cos θ * p.1 + Real.sin θ * p.2) := (mf.comp (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := g1)).measurable

theorem trd_meas (mf : Measurable f) (θ : ℝ) : Measurable (trd f θ) := by
  have : StronglyMeasurable fun p : ℝ × ℝ => f (Real.cos θ * p.1 + Real.sin θ * p.2) * (-Real.sin θ * p.1 + Real.cos θ * p.2) :=
    ((mf.comp (by fun_prop)).mul (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := g1)).measurable

theorem tr_bd (h : BL f C Λ) (θ B : ℝ) : |tr f θ B| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := g1) (f := fun z => f (Real.cos θ * B + Real.sin θ * z)) (Eventually.of_forall fun z => h.bd _)
  rwa [probReal_univ, mul_one] at this

theorem ang (θ B z : ℝ) : |-Real.sin θ * B + Real.cos θ * z| ≤ |B| + |z| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)

theorem trd_pt (h : BL f C Λ) (θ B z : ℝ) : ‖f (Real.cos θ * B + Real.sin θ * z) * (-Real.sin θ * B + Real.cos θ * z)‖ ≤ C * (|B| + |z|) := by
  rw [norm_mul]; exact mul_le_mul (h.bd _) (ang θ B z) (abs_nonneg _) h.nn

theorem trd_int (h : BL f C Λ) (θ B : ℝ) : Integrable (fun z => f (Real.cos θ * B + Real.sin θ * z) * (-Real.sin θ * B + Real.cos θ * z)) g1 :=
  (((integrable_const |B|).add abs_g1_int).const_mul C).mono' ((h.meas.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => trd_pt h θ B z)

theorem trd_bd (h : BL f C Λ) (θ B : ℝ) : |trd f θ B| ≤ C * (|B| + 1) := by
  have h1 := norm_integral_le_of_norm_le (((integrable_const |B|).add abs_g1_int).const_mul C) (Eventually.of_forall fun z => trd_pt h θ B z)
  refine h1.trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) abs_g1_int]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [g1_abs_le]) h.nn

/-- Derivative in the angle. -/
theorem tr_th (h : BL f C Λ) (hd : ∀ x, HasDerivAt f (f1 x) x) (h1 : BL f1 Λ Λ') (θ B : ℝ) : HasDerivAt (fun θ => tr f θ B) (trd f1 θ B) θ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (F := fun θ z => f (Real.cos θ * B + Real.sin θ * z))
    (F' := fun θ z => f1 (Real.cos θ * B + Real.sin θ * z) * (-Real.sin θ * B + Real.cos θ * z))
    (bound := fun z => Λ * (|B| + |z|)) (s := univ) univ_mem (Eventually.of_forall fun w => (h.meas.comp (by fun_prop)).aestronglyMeasurable)
    (Integrable.of_bound (h.meas.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)) (trd_int h1 θ B).aestronglyMeasurable
    (Eventually.of_forall fun z w _ => trd_pt h1 w B z) (((integrable_const |B|).add abs_g1_int).const_mul Λ) (Eventually.of_forall fun z w _ => ?_)).2
  exact (hd _).comp w (((Real.hasDerivAt_cos w).mul_const B).add ((Real.hasDerivAt_sin w).mul_const z))

/-- Derivative in the variable. -/
theorem tr_u (h : BL f C Λ) (hd : ∀ x, HasDerivAt f (f1 x) x) (h1 : BL f1 Λ Λ') (θ B : ℝ) : HasDerivAt (tr f θ) (Real.cos θ * tr f1 θ B) B := by
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (x₀ := B) (F := fun B z => f (Real.cos θ * B + Real.sin θ * z))
    (F' := fun B z => f1 (Real.cos θ * B + Real.sin θ * z) * Real.cos θ)
    (bound := fun z => Λ * 1) (s := univ) univ_mem (Eventually.of_forall fun w => (h.meas.comp (by fun_prop)).aestronglyMeasurable)
    (Integrable.of_bound (h.meas.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun z => h.bd _)) ((h1.meas.comp (by fun_prop)).mul_const _).aestronglyMeasurable
    (Eventually.of_forall fun z w _ => by rw [norm_mul]; exact mul_le_mul (h1.bd _) (Real.abs_cos_le_one θ) (abs_nonneg _) h1.nn) (integrable_const _) (Eventually.of_forall fun z w _ => by
      have h3 := ((hasDerivAt_id w).const_mul (Real.cos θ)).add_const (Real.sin θ * z)
      rw [mul_one] at h3
      exact (hd _).comp w h3)).2
  rw [integral_mul_const, mul_comm] at this
  exact this

theorem rot_mp (θ : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2)) (g1.prod g1) (g1.prod g1) := by
  refine ⟨by fun_prop, ?_⟩
  have := IsGaussian.map_rotation_eq_self (μ := g1) (by simp [g1, integral_id_gaussianReal]) θ
  exact this

/-- **Integration by parts after a rotation.** -/
theorem rot_stein {V V' k : ℝ → ℝ} {K K' D D' : ℝ} (hV : ∀ x, HasDerivAt V (V' x) x) (b0 : ∀ x, |V x| ≤ K) (b1 : ∀ x, |V' x| ≤ K') (mV' : Measurable V')
    (hk : BL k D D') (θ : ℝ) : ∫ B, V B * trd k θ B ∂g1 = -Real.sin θ * ∫ B, V' B * tr k θ B ∂g1 := by
  have mV : Measurable V := (continuous_iff_continuousAt.mpr fun x => (hV x).continuousAt).measurable
  have mk := hk.meas
  have K0 : 0 ≤ K := (abs_nonneg _).trans (b0 0)
  have K0' : 0 ≤ K' := (abs_nonneg _).trans (b1 0)
  set R : ℝ × ℝ → ℝ × ℝ := fun p => (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2) with hR
  have mp : MeasurePreserving R (g1.prod g1) (g1.prod g1) := rot_mp θ
  have sc := Real.sin_sq_add_cos_sq θ
  have eR (p : ℝ × ℝ) : Real.cos θ * (R p).1 - Real.sin θ * (R p).2 = p.1 := by simp only [hR]; linear_combination p.1 * sc
  have ip : Integrable (fun p : ℝ × ℝ => K * (D * (|p.1| + |p.2|))) (g1.prod g1) :=
    (((abs_g1_int.comp_fst g1).add (abs_g1_int.comp_snd g1)).const_mul D).const_mul K
  have i1 : Integrable (fun p : ℝ × ℝ => V p.1 * (k (Real.cos θ * p.1 + Real.sin θ * p.2) * (-Real.sin θ * p.1 + Real.cos θ * p.2))) (g1.prod g1) :=
    ip.mono' ((mV.comp measurable_fst).mul ((mk.comp (by fun_prop)).mul (by fun_prop))).aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (b0 _) (trd_pt hk θ p.1 p.2) (norm_nonneg _) K0)
  have i2 : Integrable (fun p : ℝ × ℝ => V' p.1 * k (Real.cos θ * p.1 + Real.sin θ * p.2)) (g1.prod g1) :=
    Integrable.of_bound ((mV'.comp measurable_fst).mul (mk.comp (by fun_prop))).aestronglyMeasurable (K' * D) (Eventually.of_forall fun p => by
      rw [norm_mul]; exact mul_le_mul (b1 _) (hk.bd _) (abs_nonneg _) K0')
  set P : ℝ × ℝ → ℝ := fun q => V (Real.cos θ * q.1 - Real.sin θ * q.2) * (k q.1 * q.2) with hP
  set Q : ℝ × ℝ → ℝ := fun q => V' (Real.cos θ * q.1 - Real.sin θ * q.2) * k q.1 with hQ
  have mP : Measurable P := (mV.comp (by fun_prop)).mul ((mk.comp measurable_fst).mul measurable_snd)
  have mQ : Measurable Q := (mV'.comp (by fun_prop)).mul (mk.comp measurable_fst)
  have eP : (fun p => P (R p)) = fun p : ℝ × ℝ => V p.1 * (k (Real.cos θ * p.1 + Real.sin θ * p.2) * (-Real.sin θ * p.1 + Real.cos θ * p.2)) := by
    funext p; simp only [hP]; rw [eR p]
  have eQ : (fun p => Q (R p)) = fun p : ℝ × ℝ => V' p.1 * k (Real.cos θ * p.1 + Real.sin θ * p.2) := by
    funext p; simp only [hQ]; rw [eR p]
  have iP : Integrable P (g1.prod g1) := (mp.integrable_comp mP.aestronglyMeasurable).mp (by rw [Function.comp_def, eP]; exact i1)
  have iQ : Integrable Q (g1.prod g1) := (mp.integrable_comp mQ.aestronglyMeasurable).mp (by rw [Function.comp_def, eQ]; exact i2)
  have aP : ∫ p, P (R p) ∂(g1.prod g1) = ∫ q, P q ∂(g1.prod g1) := by
    conv_rhs => rw [← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable mP.aestronglyMeasurable).symm
  have aQ : ∫ p, Q (R p) ∂(g1.prod g1) = ∫ q, Q q ∂(g1.prod g1) := by
    conv_rhs => rw [← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable mQ.aestronglyMeasurable).symm
  have line (a : ℝ) : ∫ b, P (a, b) ∂g1 = -Real.sin θ * ∫ b, Q (a, b) ∂g1 := by
    have d (b : ℝ) : HasDerivAt (fun b => V (Real.cos θ * a - Real.sin θ * b) * k a) (V' (Real.cos θ * a - Real.sin θ * b) * -(Real.sin θ * 1) * k a) b :=
      ((hV _).comp b (((hasDerivAt_id b).const_mul (Real.sin θ)).const_sub (Real.cos θ * a))).mul_const (k a)
    have j0 : Integrable (fun b => V (Real.cos θ * a - Real.sin θ * b) * k a) g1 :=
      (Integrable.of_bound (mV.comp (by fun_prop)).aestronglyMeasurable K (Eventually.of_forall fun b => b0 _)).mul_const _
    have j1 : Integrable (fun b => V' (Real.cos θ * a - Real.sin θ * b) * -(Real.sin θ * 1) * k a) g1 :=
      ((Integrable.of_bound (mV'.comp (by fun_prop)).aestronglyMeasurable K' (Eventually.of_forall fun b => b1 _)).mul_const _).mul_const _
    have j2 : Integrable (fun b => b * (V (Real.cos θ * a - Real.sin θ * b) * k a)) g1 :=
      g1_id_int.mul_bdd (c := K * D) ((mV.comp (by fun_prop)).mul_const _).aestronglyMeasurable (Eventually.of_forall fun b => by
        rw [norm_mul]; exact mul_le_mul (b0 _) (hk.bd _) (abs_nonneg _) K0)
    have := stein d j0 j1 j2
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun b => ?_)) (this.trans (integral_congr_ae (Eventually.of_forall fun b => ?_)))
    · simp only [hP]; ring
    · simp only [hQ]; ring
  have l1 : ∫ B, V B * trd k θ B ∂g1 = ∫ p, P (R p) ∂(g1.prod g1) := by
    rw [eP, integral_prod _ i1]
    exact integral_congr_ae (Eventually.of_forall fun B => (integral_const_mul _ _).symm)
  have l2 : ∫ B, V' B * tr k θ B ∂g1 = ∫ p, Q (R p) ∂(g1.prod g1) := by
    rw [eQ, integral_prod _ i2]
    exact integral_congr_ae (Eventually.of_forall fun B => (integral_const_mul _ _).symm)
  rw [l1, l2, aP, aQ, integral_prod _ iP, integral_prod _ iQ, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall line)
end

section
variable {S : Type} [MeasurableSpace S] {h h1 h2 : S → ℝ → ℝ} {c C Λ : ℝ}

/-- Score after a rotation. -/
def ts (h h1 : S → ℝ → ℝ) (θ : ℝ) (m : S) (B : ℝ) : ℝ := tr (h1 m) θ B / tr (h m) θ B
/-- Its derivative, up to a factor. -/
def ts1 (h h1 h2 : S → ℝ → ℝ) (θ : ℝ) (m : S) (B : ℝ) : ℝ := tr (h2 m) θ B / tr (h m) θ B - ts h h1 θ m B ^ 2

namespace Smo
variable (T : Smo h h1 h2 c C Λ)
include T

theorem tr_rng (m : S) (θ B : ℝ) : c ≤ tr (h m) θ B ∧ tr (h m) θ B ≤ C := by
  have hm := (T.bl m).meas
  refine ⟨avg_lo (Integrable.of_bound (hm.comp (by fun_prop : Measurable fun z => Real.cos θ * B + Real.sin θ * z)).aestronglyMeasurable C (Eventually.of_forall fun z => (T.bl m).bd _)) fun z => T.lo m _, ?_⟩
  exact (le_abs_self _).trans (tr_bd (T.bl m) θ B)

theorem tr_pos (m : S) (θ B : ℝ) : 0 < tr (h m) θ B := T.pos.trans_le (T.tr_rng m θ B).1

theorem ts_bd (m : S) (θ B : ℝ) : |ts h h1 θ m B| ≤ Λ / c := by
  rw [ts, abs_div, abs_of_pos (T.tr_pos m θ B)]
  exact div_le_div₀ (T.b1 m).nn (tr_bd (T.b1 m) θ B) T.pos (T.tr_rng m θ B).1

theorem ts1_bd (m : S) (θ B : ℝ) : |ts1 h h1 h2 θ m B| ≤ Λ / c + (Λ / c) ^ 2 := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (T.tr_pos m θ B)]
    exact div_le_div₀ (T.b2 m).nn (tr_bd (T.b2 m) θ B) T.pos (T.tr_rng m θ B).1
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (T.ts_bd m θ B) 2

theorem ts_meas (θ : ℝ) (m : S) : Measurable (ts h h1 θ m) := (tr_meas (T.b1 m).meas θ).div (tr_meas (T.bl m).meas θ)
theorem ts1_meas (θ : ℝ) (m : S) : Measurable (ts1 h h1 h2 θ m) := ((tr_meas (T.b2 m).meas θ).div (tr_meas (T.bl m).meas θ)).sub ((T.ts_meas θ m).pow_const 2)

theorem ts_deriv (θ : ℝ) (m : S) (B : ℝ) : HasDerivAt (ts h h1 θ m) (Real.cos θ * ts1 h h1 h2 θ m B) B := by
  have hn := (T.tr_pos m θ B).ne'
  have hd := (tr_u (T.b1 m) (T.d2 m) (T.b2 m) θ B).div (tr_u (T.bl m) (T.d1 m) (T.b1 m) θ B) hn
  have e : Real.cos θ * ts1 h h1 h2 θ m B = (Real.cos θ * tr (h2 m) θ B * tr (h m) θ B - tr (h1 m) θ B * (Real.cos θ * tr (h1 m) θ B)) / tr (h m) θ B ^ 2 := by
    unfold ts1 ts; field_simp
  rw [e]; exact hd

/-- Derivative of the entropy for one mark. -/
theorem d_ent (m : S) (θ : ℝ) : HasDerivAt (fun θ => ∫ B, klFun (tr (h m) θ B) ∂g1) (-Real.sin θ * ∫ B, Real.cos θ * ts h h1 θ m B * tr (h1 m) θ B ∂g1) θ := by
  have L0 : 0 ≤ Λ := (T.b1 m).nn
  have lb (θ B : ℝ) : |Real.log (tr (h m) θ B)| ≤ lk c C := by
    have r := T.tr_rng m θ B
    have a1 := Real.log_le_log T.pos r.1
    have a2 := Real.log_le_log (T.tr_pos m θ B) r.2
    rw [abs_le, lk]
    constructor <;> linarith [neg_abs_le (Real.log c), le_abs_self (Real.log C), abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  have h3 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (x₀ := θ) (F := fun θ B => klFun (tr (h m) θ B))
    (F' := fun θ B => Real.log (tr (h m) θ B) * trd (h1 m) θ B)
    (bound := fun B => lk c C * (Λ * (|B| + 1))) (s := univ) univ_mem
    (Eventually.of_forall fun w => (measurable_klFun.comp (tr_meas (T.bl m).meas w)).aestronglyMeasurable)
    (Integrable.of_bound (measurable_klFun.comp (tr_meas (T.bl m).meas θ)).aestronglyMeasurable _ (Eventually.of_forall fun B => T.kl_bd (T.tr_rng m θ B).1 (T.tr_rng m θ B).2))
    ((tr_meas (T.bl m).meas θ).log.mul (trd_meas (T.b1 m).meas θ)).aestronglyMeasurable
    (Eventually.of_forall fun B w _ => by rw [norm_mul]; exact mul_le_mul (lb w B) (trd_bd (T.b1 m) w B) (abs_nonneg _) (lk_nn c C))
    (((abs_g1_int.add (integrable_const 1)).const_mul Λ).const_mul _)
    (Eventually.of_forall fun B w _ => HasDerivAt.comp (h₂ := klFun) (h := fun θ => tr (h m) θ B) w (hasDerivAt_klFun (T.tr_pos m w B).ne') (tr_th (T.bl m) (T.d1 m) (T.b1 m) w B))).2
  have dl (B : ℝ) : HasDerivAt (fun B => Real.log (tr (h m) θ B)) (Real.cos θ * ts h h1 θ m B) B := by
    have := (tr_u (T.bl m) (T.d1 m) (T.b1 m) θ B).log (T.tr_pos m θ B).ne'
    rwa [mul_div_assoc] at this
  rw [rot_stein dl (lb θ) (K' := 1 * (Λ / c)) (fun B => by rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one θ) (T.ts_bd m θ B) (abs_nonneg _) zero_le_one)
    ((T.ts_meas θ m).const_mul _) (T.b1 m) θ] at h3
  exact h3

/-- Derivative of the mean squared score for one mark. -/
theorem d_scr (m : S) (θ : ℝ) : HasDerivAt (fun θ => ∫ B, ts h h1 θ m B * tr (h1 m) θ B ∂g1)
    (-Real.sin θ * ∫ B, 2 * Real.cos θ * ts1 h h1 h2 θ m B ^ 2 * tr (h m) θ B ∂g1) θ := by
  have L0 : 0 ≤ Λ := (T.b1 m).nn
  have c0 := T.pos
  have hS := T.ts_bd m
  have hS1 := T.ts1_bd m
  have m0 := fun θ => tr_meas (T.bl m).meas θ
  have m1 := fun θ => tr_meas (T.b1 m).meas θ
  have m2 := fun θ => tr_meas (T.b2 m).meas θ
  have mS := fun θ => T.ts_meas θ m
  have mS1 := T.ts1_meas θ m
  have b1 (θ B : ℝ) : ‖2 * ts h h1 θ m B * trd (h2 m) θ B‖ ≤ 2 * (Λ / c) * (Λ * (|B| + 1)) := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hS θ B) zero_le_two) (trd_bd (T.b2 m) θ B) (abs_nonneg _) (by positivity)
  have b2 (θ B : ℝ) : ‖-ts h h1 θ m B ^ 2 * trd (h1 m) θ B‖ ≤ (Λ / c) ^ 2 * (Λ * (|B| + 1)) := by
    rw [norm_mul, norm_neg, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS θ B) 2) (trd_bd (T.b1 m) θ B) (abs_nonneg _) (by positivity)
  have ib : Integrable (fun B : ℝ => Λ * (|B| + 1)) g1 := (abs_g1_int.add (integrable_const 1)).const_mul Λ
  have i1 : Integrable (fun B => 2 * ts h h1 θ m B * trd (h2 m) θ B) g1 :=
    (ib.const_mul (2 * (Λ / c))).mono' (((mS θ).const_mul 2).mul (trd_meas (T.b2 m).meas θ)).aestronglyMeasurable (Eventually.of_forall (b1 θ))
  have i2 : Integrable (fun B => -ts h h1 θ m B ^ 2 * trd (h1 m) θ B) g1 :=
    (ib.const_mul ((Λ / c) ^ 2)).mono' (((mS θ).pow_const 2).neg.mul (trd_meas (T.b1 m).meas θ)).aestronglyMeasurable (Eventually.of_forall (b2 θ))
  have h3 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g1) (x₀ := θ) (F := fun θ B => ts h h1 θ m B * tr (h1 m) θ B)
    (F' := fun θ B => 2 * ts h h1 θ m B * trd (h2 m) θ B + -ts h h1 θ m B ^ 2 * trd (h1 m) θ B)
    (bound := fun B => 2 * (Λ / c) * (Λ * (|B| + 1)) + (Λ / c) ^ 2 * (Λ * (|B| + 1))) (s := univ) univ_mem
    (Eventually.of_forall fun w => ((mS w).mul (m1 w)).aestronglyMeasurable)
    (Integrable.of_bound ((mS θ).mul (m1 θ)).aestronglyMeasurable (Λ / c * Λ) (Eventually.of_forall fun B => by
      rw [norm_mul]; exact mul_le_mul (hS θ B) (tr_bd (T.b1 m) θ B) (abs_nonneg _) (by positivity)))
    (i1.add i2).aestronglyMeasurable
    (Eventually.of_forall fun B w _ => (norm_add_le _ _).trans (add_le_add (b1 w B) (b2 w B)))
    ((ib.const_mul _).add (ib.const_mul _))
    (Eventually.of_forall fun B w _ => by
      have hn := (T.tr_pos m w B).ne'
      have a1 := tr_th (T.b1 m) (T.d2 m) (T.b2 m) w B
      have a0 := tr_th (T.bl m) (T.d1 m) (T.b1 m) w B
      have := (a1.div a0 hn).mul a1
      convert! this using 1
      simp only [ts, Pi.div_apply]; field_simp; ring)).2
  have V1 (B : ℝ) : HasDerivAt (fun B => 2 * ts h h1 θ m B) (2 * (Real.cos θ * ts1 h h1 h2 θ m B)) B := (T.ts_deriv θ m B).const_mul 2
  have V2 (B : ℝ) : HasDerivAt (fun B => -ts h h1 θ m B ^ 2) (-(2 * ts h h1 θ m B * (Real.cos θ * ts1 h h1 h2 θ m B))) B := by
    have := ((T.ts_deriv θ m B).pow 2).neg
    convert! this using 1; push_cast; ring
  have cb (B : ℝ) : |Real.cos θ * ts1 h h1 h2 θ m B| ≤ 1 * (Λ / c + (Λ / c) ^ 2) := by
    rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one θ) (hS1 θ B) (abs_nonneg _) zero_le_one
  have r1 := rot_stein V1 (K := 2 * (Λ / c)) (K' := 2 * (1 * (Λ / c + (Λ / c) ^ 2))) (fun B => by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hS θ B) zero_le_two)
    (fun B => by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (cb B) zero_le_two) ((mS1.const_mul _).const_mul _) (T.b2 m) θ
  have r2 := rot_stein V2 (K := (Λ / c) ^ 2) (K' := 2 * (Λ / c) * (1 * (Λ / c + (Λ / c) ^ 2))) (fun B => by rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS θ B) 2)
    (fun B => by
      rw [abs_neg, abs_mul]
      exact mul_le_mul (by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hS θ B) zero_le_two) (cb B) (abs_nonneg _) (by positivity))
    (((mS θ).const_mul 2).mul (mS1.const_mul _)).neg (T.b1 m) θ
  have j1 : Integrable (fun B => 2 * (Real.cos θ * ts1 h h1 h2 θ m B) * tr (h2 m) θ B) g1 :=
    Integrable.of_bound (((mS1.const_mul _).const_mul _).mul (m2 θ)).aestronglyMeasurable (2 * (1 * (Λ / c + (Λ / c) ^ 2)) * Λ) (Eventually.of_forall fun B => by
      rw [norm_mul]
      exact mul_le_mul (by rw [Real.norm_eq_abs, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (cb B) zero_le_two) (tr_bd (T.b2 m) θ B) (abs_nonneg _) (by positivity))
  have j2 : Integrable (fun B => -(2 * ts h h1 θ m B * (Real.cos θ * ts1 h h1 h2 θ m B)) * tr (h1 m) θ B) g1 :=
    Integrable.of_bound ((((mS θ).const_mul 2).mul (mS1.const_mul _)).neg.mul (m1 θ)).aestronglyMeasurable (2 * (Λ / c) * (1 * (Λ / c + (Λ / c) ^ 2)) * Λ) (Eventually.of_forall fun B => by
      rw [norm_mul]
      refine mul_le_mul ?_ (tr_bd (T.b1 m) θ B) (abs_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_neg, abs_mul]
      exact mul_le_mul (by rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hS θ B) zero_le_two) (cb B) (abs_nonneg _) (by positivity))
  rw [integral_add i1 i2, r1, r2, ← mul_add, ← integral_add j1 j2] at h3
  convert! h3 using 3
  funext B
  have hn := (T.tr_pos m θ B).ne'
  simp only [ts1, ts]; field_simp; ring

end Smo
end

end Full
