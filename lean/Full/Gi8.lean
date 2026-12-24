import Full.Gi7
import Full.Main1
import Full.Fe5
/-! **Averages over all rows**: the conditional second moment of a weighted average of residuals, the effect of replacing the posterior mean by a nearby vector, and the operator norm of the sample. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ}

/-- Average absolute covariance. -/
def Qf (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ : S → ℝ → ℝ) (ω : Dt S E n) : ℝ := (∑ i, ∑ j, |xc ch ρ n t χ ω i j|) / (n:ℝ) ^ 2

theorem Qf_nn (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ : S → ℝ → ℝ) (ω : Dt S E n) : 0 ≤ Qf ch ρ n t χ ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)

theorem Qf_meas (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) : Measurable (Qf ch ρ n t χ) :=
  (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => (xc_meas ch hρ n t mχ i j).abs).div_const _

/-- **Conditional second moment** of a weighted average of centered rows. -/
theorem var_avg (ch : Chan π h) (hρ : Sph ρ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hn : 0 < n) (ω : Dt S E n) {c : Fin n → ℝ} (hc : ∑ i, c i ^ 2 ≤ n) :
    ∫ v, ((∑ i, c i * (xr χ ω i v - xa ch ρ n t χ ω i)) / n) ^ 2 ∂(dp ch ρ n t ω) ≤ √(2 * K ^ 2 * Qf ch ρ n t χ ω) := by
  have := (dp_sph ch n t hρ ω).prob
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have mr (i : Fin n) : Measurable (xr χ ω i) := xr_meas' mχ i ω
  have ir (i : Fin n) : Integrable (xr χ ω i) (dp ch ρ n t ω) := Integrable.of_bound (mr i).aestronglyMeasurable K (Eventually.of_forall fun v => bχ _ _)
  have ir2 (i j : Fin n) : Integrable (fun v => xr χ ω j v * xr χ ω i v) (dp ch ρ n t ω) := Integrable.of_bound ((mr j).mul (mr i)).aestronglyMeasurable (K * K) (Eventually.of_forall fun v => by
    rw [norm_mul]; exact mul_le_mul (bχ _ _) (bχ _ _) (norm_nonneg _) hK)
  have J (i j : Fin n) : Integrable (fun v => (xr χ ω j v - xa ch ρ n t χ ω j) * (xr χ ω i v - xa ch ρ n t χ ω i)) (dp ch ρ n t ω) ∧
      ∫ v, (xr χ ω j v - xa ch ρ n t χ ω j) * (xr χ ω i v - xa ch ρ n t χ ω i) ∂(dp ch ρ n t ω) = xc ch ρ n t χ ω i j := by
    set a := xa ch ρ n t χ ω j with ha
    set b := xa ch ρ n t χ ω i with hb
    have i1 : Integrable (fun v => xr χ ω j v * xr χ ω i v - b * xr χ ω j v) (dp ch ρ n t ω) := (ir2 i j).sub ((ir j).const_mul b)
    have i2 : Integrable (fun v => a * xr χ ω i v - a * b) (dp ch ρ n t ω) := ((ir i).const_mul a).sub (integrable_const _)
    have e (v : E) : (xr χ ω j v - a) * (xr χ ω i v - b) = (xr χ ω j v * xr χ ω i v - b * xr χ ω j v) - (a * xr χ ω i v - a * b) := by ring
    simp only [e]
    refine ⟨i1.sub i2, ?_⟩
    rw [integral_sub i1 i2, integral_sub (ir2 i j) ((ir j).const_mul b), integral_sub ((ir i).const_mul a) (integrable_const _), integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 : ∫ v, xr χ ω j v ∂(dp ch ρ n t ω) = a := rfl
    have h2 : ∫ v, xr χ ω i v ∂(dp ch ρ n t ω) = b := rfl
    rw [h1, h2, xc, ← ha, ← hb]; ring
  have e1 : ∫ v, ((∑ i, c i * (xr χ ω i v - xa ch ρ n t χ ω i)) / n) ^ 2 ∂(dp ch ρ n t ω) = (∑ i, ∑ j, c i * c j * xc ch ρ n t χ ω i j) / (n:ℝ) ^ 2 := by
    have e (v : E) : ((∑ i, c i * (xr χ ω i v - xa ch ρ n t χ ω i)) / n) ^ 2 = (∑ i, ∑ j, c i * c j * ((xr χ ω j v - xa ch ρ n t χ ω j) * (xr χ ω i v - xa ch ρ n t χ ω i))) / (n:ℝ) ^ 2 := by
      rw [div_pow, sq (∑ i, _), Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (J i j).1.const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (J i j).1.const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, (J i j).2]
  rw [e1]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) (fun q => c q.1 * c q.2) fun q => xc ch ρ n t χ ω q.1 q.2
  have e2 : ∑ q : Fin n × Fin n, c q.1 * c q.2 * xc ch ρ n t χ ω q.1 q.2 = ∑ i, ∑ j, c i * c j * xc ch ρ n t χ ω i j := Fintype.sum_prod_type _
  have e3 : ∑ q : Fin n × Fin n, (c q.1 * c q.2) ^ 2 = (∑ i, c i ^ 2) * ∑ i, c i ^ 2 := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ q : Fin n × Fin n, xc ch ρ n t χ ω q.1 q.2 ^ 2 ≤ 2 * K ^ 2 * ((n:ℝ) ^ 2 * Qf ch ρ n t χ ω) := by
    have : (n:ℝ) ^ 2 * Qf ch ρ n t χ ω = ∑ q : Fin n × Fin n, |xc ch ρ n t χ ω q.1 q.2| := by
      rw [Qf, mul_div_cancel₀ _ (by positivity), Fintype.sum_prod_type]
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right ((xc_bd ch hρ n t bχ ω q.1 q.2).trans (le_of_eq (by ring))) (abs_nonneg _)
  rw [e2, e3] at cs
  have s0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q0 := Qf_nn ch ρ n t χ ω
  have cs' : (∑ i, ∑ j, c i * c j * xc ch ρ n t χ ω i j) ^ 2 ≤ ((n:ℝ) ^ 2) ^ 2 * (2 * K ^ 2 * Qf ch ρ n t χ ω) := by
    refine cs.trans ((mul_le_mul (mul_le_mul hc hc s0 n0.le) e4 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Weighted average of centered rows. -/
def fa1 (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ : S → ℝ → ℝ) (c : Fin n → ℝ) (ω : Dt S E n) (v : E) : ℝ := (∑ i, c i * (xr χ ω i v - xa ch ρ n t χ ω i)) / n

theorem fa1_meas (ch : Chan π h) (hρ : Sph ρ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) {Ξ : Type} [MeasurableSpace Ξ] {c : Dt S E n × Ξ → Fin n → ℝ} (mc : Measurable c) :
    Measurable fun x : (E × Dt S E n) × Ξ => fa1 ch ρ n t χ (c (x.1.2, x.2)) x.1.2 x.1.1 := by
  unfold fa1
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  have g1 : Measurable fun x : (E × Dt S E n) × Ξ => (x.1.2, x.2) := by fun_prop
  have g2 : Measurable fun x : (E × Dt S E n) × Ξ => (x.1.2, x.1.1) := by fun_prop
  have g3 : Measurable fun x : (E × Dt S E n) × Ξ => x.1.2 := by fun_prop
  have a1 : Measurable fun x : (E × Dt S E n) × Ξ => c (x.1.2, x.2) i := (measurable_pi_apply i).comp (mc.comp g1)
  have a2 : Measurable fun x : (E × Dt S E n) × Ξ => xr χ x.1.2 i x.1.1 := (xr_meas mχ i).comp g2
  have a3 : Measurable fun x : (E × Dt S E n) × Ξ => xa ch ρ n t χ x.1.2 i := (xa_meas ch hρ n t mχ i).comp g3
  exact a1.mul (a2.sub a3)

/-- One data set. -/
theorem fa1_pt (ch : Chan π h) (hρ : Sph ρ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hn : 0 < n) (ω : Dt S E n) {c : Fin n → ℝ} (hc : ∑ i, c i ^ 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ v, ENNReal.ofReal (fa1 ch ρ n t χ c ω v ^ 2) ∂(dp ch ρ n t ω) ≤ ENNReal.ofReal (ε + 2 * K ^ 2 * Qf ch ρ n t χ ω / (4 * ε)) := by
  have := (dp_sph ch n t hρ ω).prob
  have mv : Measurable (fa1 ch ρ n t χ c ω) := (Finset.measurable_fun_sum _ fun i _ => ((xr_meas' mχ i ω).sub_const _).const_mul _).div_const _
  have bv (v : E) : |fa1 ch ρ n t χ c ω v| ≤ (∑ i, |c i| * (K + K)) / n := by
    rw [fa1, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (Nat.cast_nonneg _)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (bχ _ _) (xa_bd ch hρ n t bχ ω i))) (abs_nonneg _)
  have iv : Integrable (fun v => fa1 ch ρ n t χ c ω v ^ 2) (dp ch ρ n t ω) :=
    Integrable.of_bound (mv.pow_const 2).aestronglyMeasurable (((∑ i, |c i| * (K + K)) / n) ^ 2) (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (bv v) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal iv (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((var_avg ch hρ t mχ bχ hK hn ω hc).trans (lin_sqrt ?_ hε))
  exact mul_nonneg (by positivity) (Qf_nn ch ρ n t χ ω)

/-- The same after averaging over the data, the direction and further randomness. -/
theorem f1_mb (ch : Chan π h) (hρ : Sph ρ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hn : 0 < n) {Ξ : Type} [MeasurableSpace Ξ] {κ : Measure Ξ} [IsProbabilityMeasure κ]
    {c : Dt S E n × Ξ → Fin n → ℝ} (mc : Measurable c) (hc : ∀ x, ∑ i, c x i ^ 2 ≤ n) {q ε : ℝ} (hq : Mb (dl ch ρ n t) (Qf ch ρ n t χ) q) (hε : 0 < ε) :
    Mb ((jd ch ρ n t).prod κ) (fun x => fa1 ch ρ n t χ (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2) (ε + 2 * K ^ 2 * q / (4 * ε)) := by
  have := jd_prob ch hρ n t
  have := dl_prob ch n t hρ
  have q0 : 0 ≤ q := (integral_nonneg fun ω => Qf_nn ch ρ n t χ ω).trans hq.2
  have mG := (fa1_meas ch hρ t mχ mc).pow_const 2
  refine Mb.of_lint mG (fun _ => sq_nonneg _) (by positivity) ?_
  rw [lintegral_prod_symm _ mG.ennreal_ofReal.aemeasurable]
  have I : Integrable (fun ω => ε + 2 * K ^ 2 * Qf ch ρ n t χ ω / (4 * ε)) (dl ch ρ n t) := (integrable_const _).add ((hq.1.const_mul _).div_const _)
  have J : ∫⁻ ω, ENNReal.ofReal (ε + 2 * K ^ 2 * Qf ch ρ n t χ ω / (4 * ε)) ∂(dl ch ρ n t) ≤ ENNReal.ofReal (ε + 2 * K ^ 2 * q / (4 * ε)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall fun ω => by have := Qf_nn ch ρ n t χ ω; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (integrable_const _) ((hq.1.const_mul _).div_const _), integral_const, probReal_univ, one_smul, integral_div, integral_const_mul]
    have := hq.2
    gcongr
  have b (ξ : Ξ) : ∫⁻ x, ENNReal.ofReal (fa1 ch ρ n t χ (c (x.2, ξ)) x.2 x.1 ^ 2) ∂(jd ch ρ n t) ≤ ENNReal.ofReal (ε + 2 * K ^ 2 * q / (4 * ε)) := by
    have mq : Measurable fun x : E × Dt S E n => ENNReal.ofReal (fa1 ch ρ n t χ (c (x.2, ξ)) x.2 x.1 ^ 2) := by
      have := Measurable.comp (g := fun x : (E × Dt S E n) × Ξ => ENNReal.ofReal (fa1 ch ρ n t χ (c (x.1.2, x.2)) x.1.2 x.1.1 ^ 2)) (f := fun x => (x, ξ)) mG.ennreal_ofReal measurable_prodMk_right
      exact this
    rw [jd_po ch hρ n t mq]
    exact (lintegral_mono fun ω => fa1_pt ch hρ t mχ bχ hK hn ω (hc (ω, ξ)) hε).trans J
  exact (lintegral_mono b).trans (by simp)

/-- Product of a weight with bounded residuals. -/
theorem wres_bd (hn : 0 < n) {c r : Fin n → ℝ} (hc : ∑ i, c i ^ 2 ≤ n) {W : ℝ} (hr : ∀ i, |r i| ≤ K) (hW : (∑ i, |r i|) / n ≤ W) : |(∑ i, c i * r i) / n| ≤ √(K * W) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hr ⟨0, hn⟩)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c r
  rw [div_le_iff₀ n0] at hW
  have e : ∑ i, r i ^ 2 ≤ K * (W * n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW K0)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)
  refine Real.abs_le_sqrt ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have := cs.trans (mul_le_mul hc e (Finset.sum_nonneg fun _ _ => sq_nonneg _) n0.le)
  linarith

/-- Average product of the rows with a short vector. -/
theorem row_avg (hn : 0 < n) {x : Fin n → E} {B : ℝ} (hB : ‖rm x‖ ^ 2 ≤ B * n) (w : E) : (∑ i, |⟪x i, w⟫|) / n ≤ √B * ‖w‖ := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have B0 : 0 ≤ B := by
    by_contra hh
    have := mul_neg_of_neg_of_pos (not_le.mp hh) n0
    linarith [sq_nonneg ‖rm x‖]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) fun i => |⟪x i, w⟫|
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cs
  have a := (rm_sum x w).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  rw [div_le_iff₀ n0]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine cs.trans ((mul_le_mul_of_nonneg_left a n0.le).trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt B0]; ring

/-- **Replacement of the posterior mean** by a nearby vector in the average prediction error. -/
theorem f3_bd (hn : 0 < n) {x : Fin n → S × E} {B : ℝ} (hB : ‖rm fun i => (x i).2‖ ^ 2 ≤ B * n) {a : Fin n → ℝ} {y w : E} {s : ℝ} (hK : 0 ≤ K) {η A A' : ℝ} (hA : ∀ m y y', |H m y - H m y'| ≤ η + A * |y - y'|)
    (hA' : ∀ m y y', |θ m y - θ m y'| ≤ η + A' * |y - y'|) (A0 : 0 ≤ A) (A0' : 0 ≤ A') (near : ∀ m y, |H m y - k m (y / √p)| ≤ 2 * K * θ m y) (hp : 0 < p) {P P' : ℝ}
    (hP : (∑ i, |a i - H (x i).1 (s * ⟪(x i).2, y⟫)|) / n ≤ P) (hP' : (∑ i, |0 - θ (x i).1 (s * ⟪(x i).2, y⟫)|) / n ≤ P') :
    (∑ i, |a i - k (x i).1 ⟪(x i).2, w⟫|) / n ≤ P + (η + A * (√B * ‖s • y - √p • w‖)) + 2 * K * (P' + (η + A' * (√B * ‖s • y - √p • w‖))) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have s0 := Real.sqrt_pos.mpr hp
  have ra := row_avg hn hB (s • y - √p • w)
  have e (i : Fin n) : ⟪(x i).2, s • y - √p • w⟫ = s * ⟪(x i).2, y⟫ - √p * ⟪(x i).2, w⟫ := by rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have pt (i : Fin n) : |a i - k (x i).1 ⟪(x i).2, w⟫| ≤ |a i - H (x i).1 (s * ⟪(x i).2, y⟫)| + (η + A * |⟪(x i).2, s • y - √p • w⟫|) + 2 * K * (|0 - θ (x i).1 (s * ⟪(x i).2, y⟫)| + (η + A' * |⟪(x i).2, s • y - √p • w⟫|)) := by
    have h1 := hA (x i).1 (s * ⟪(x i).2, y⟫) (√p * ⟪(x i).2, w⟫)
    have h2 := hA' (x i).1 (√p * ⟪(x i).2, w⟫) (s * ⟪(x i).2, y⟫)
    have h3 := near (x i).1 (√p * ⟪(x i).2, w⟫)
    rw [mul_div_cancel_left₀ _ s0.ne'] at h3
    rw [abs_sub_comm (√p * _)] at h2
    rw [e]
    have h4 : θ (x i).1 (√p * ⟪(x i).2, w⟫) ≤ |0 - θ (x i).1 (s * ⟪(x i).2, y⟫)| + (η + A' * |s * ⟪(x i).2, y⟫ - √p * ⟪(x i).2, w⟫|) := by
      rw [zero_sub, abs_neg]
      linarith [le_abs_self (θ (x i).1 (√p * ⟪(x i).2, w⟫) - θ (x i).1 (s * ⟪(x i).2, y⟫)), le_abs_self (θ (x i).1 (s * ⟪(x i).2, y⟫))]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * K)
    have t1 := abs_sub_le (a i) (H (x i).1 (s * ⟪(x i).2, y⟫)) (k (x i).1 ⟪(x i).2, w⟫)
    have t2 := abs_sub_le (H (x i).1 (s * ⟪(x i).2, y⟫)) (H (x i).1 (√p * ⟪(x i).2, w⟫)) (k (x i).1 ⟪(x i).2, w⟫)
    linarith
  have sm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => pt i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sm
  rw [div_le_iff₀ n0] at hP hP' ra ⊢
  have m1 := mul_le_mul_of_nonneg_left ra A0
  have m2 := mul_le_mul_of_nonneg_left ra A0'
  have m3 := mul_le_mul_of_nonneg_left (add_le_add hP' (add_le_add (le_refl ((n:ℝ) * η)) m2)) (by positivity : 0 ≤ 2 * K)
  refine sm.trans ((add_le_add (add_le_add hP (add_le_add le_rfl m1)) m3).trans (le_of_eq ?_))
  ring
end

/-- **Operator norm of the sample**, in mean square, with a side observation of any strength. -/
theorem op_jd (ch : Chan π h) (hl : 0 < l) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ × ℕ in Rg l, ∀ t : ℝ≥0, Mb (jd ch (sphU (Ed k.1)) k.2 t) (fun q => ‖rm fun i => (q.2.1 i).2‖ ^ 2) (B * k.2) := by
  have := mark_prob ch
  obtain ⟨B, B0, hB⟩ := be_op hl
  have i0 : Integrable (fun q : S × ℝ => q.2 ^ 2) (markLaw π h) := (mark_intble ch).mpr (ch.m2_int.congr (Eventually.of_forall fun q => mul_comm _ _))
  set m := ∫ q, q.2 ^ 2 ∂(markLaw π h)
  have m0 : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2 * m + 2 * B, by positivity, ?_⟩
  filter_upwards [Rg.up hl, Rg.pos (l := l), (Rg.dim hl).eventually_ge_atTop 1] with k h2 k0 d1 t
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have := hρ.prob
  have n1 : 1 ≤ k.2 := by exact_mod_cast k0
  have mR : Measurable fun x : Fin k.2 → S × Ed k.1 => ‖rm fun i => (x i).2‖ ^ 2 := (rm_meas.comp (by fun_prop : Measurable fun (x : Fin k.2 → S × Ed k.1) i => (x i).2)).pow_const 2
  -- without side observation
  have M : Mb (smp π h k.1 k.2) (fun q => ‖rm fun i => (q.2 i).2‖ ^ 2) ((2 * m + 2 * B) * k.2) := by
    have i1 : Mb (Measure.pi fun _ : Fin k.2 => markLaw π h) (fun q => ∑ i, (q i).2 ^ 2) (m * k.2) := Mb.pi_sum (F := fun q : S × ℝ => q.2 ^ 2) ⟨i0, le_rfl⟩ k.2
    have i2 : Mb (Measure.pi fun _ : Fin k.2 => stdGaussian (Ed k.1)) (fun w => ‖rm w‖ ^ 2) (B * k.2) := hB k.1 k.2 n1 h2
    have i3 := (((i1.fst (ν := Measure.pi fun _ : Fin k.2 => stdGaussian (Ed k.1))).cmul (a := 2) (by norm_num)).add ((i2.snd (μ := Measure.pi fun _ : Fin k.2 => markLaw π h)).cmul (a := 2) (by norm_num))).snd (μ := sphU (Ed k.1))
    have i4 : Mb ((sphU (Ed k.1)).prod ((Measure.pi fun _ : Fin k.2 => markLaw π h).prod (Measure.pi fun _ : Fin k.2 => stdGaussian (Ed k.1)))) (fun q => ‖rm fun i => ((smf q).2 i).2‖ ^ 2) (2 * (m * k.2) + 2 * (B * k.2)) := by
      refine i3.mono (mR.comp (measurable_snd.comp smf_meas)).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) ((Measure.quasiMeasurePreserving_fst.ae hρ.nm).mono fun q hq => ?_)
      exact sgw_op hq (fun i => (q.2.1 i).2) q.2.2
    have m1 : Measurable fun q : Ed k.1 × (Fin k.2 → S × Ed k.1) => ‖rm fun i => (q.2 i).2‖ ^ 2 := mR.comp measurable_snd
    refine ⟨(integrable_map_measure m1.aestronglyMeasurable smf_meas.aemeasurable).mpr i4.1, ?_⟩
    rw [smp, integral_map smf_meas.aemeasurable m1.aestronglyMeasurable]
    exact i4.2.trans (le_of_eq (by ring))
  have mF : Measurable fun q : Ed k.1 × Dt S (Ed k.1) k.2 => ‖rm fun i => (q.2.1 i).2‖ ^ 2 := mR.comp (by fun_prop : Measurable fun q : Ed k.1 × Dt S (Ed k.1) k.2 => q.2.1)
  refine Mb.of_lint mF (fun _ => sq_nonneg _) (by positivity) ?_
  have e : ∫⁻ q, ENNReal.ofReal (‖rm fun i => (q.2.1 i).2‖ ^ 2) ∂(jd ch (sphU (Ed k.1)) k.2 t) = ∫⁻ q, ENNReal.ofReal (‖rm fun i => (q.2 i).2‖ ^ 2) ∂(smp π h k.1 k.2) := by
    have m1 : Measurable fun q : Ed k.1 × (Fin k.2 → S × Ed k.1) => ENNReal.ofReal (‖rm fun i => (q.2 i).2‖ ^ 2) := (mR.comp measurable_snd).ennreal_ofReal
    rw [jd_lint ch hρ k.2 t mF.ennreal_ofReal, smp_lint ch m1]
    refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
    have := rt_prob ch hv
    have := st_prob (E := Ed k.1) t hv
    have m2 : Measurable fun ω : Dt S (Ed k.1) k.2 => ENNReal.ofReal (‖rm fun i => (ω.1 i).2‖ ^ 2) := (mR.comp measurable_fst).ennreal_ofReal
    simp only
    rw [lintegral_prod _ m2.aemeasurable]
    simp
  rw [e, ← ofReal_integral_eq_lintegral_ofReal M.1 (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal M.2
end Full
