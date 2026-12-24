import Full.Un2
/-! **One more observation**: the loss of a wrong model is bounded by the increment of the relative entropy. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f s g : ℝ → ℝ} {v w : E}

/-- `a log (a / b)`. -/
def lrt (a b : ℝ) : ℝ := a * (Real.log a - Real.log b)

theorem lrt_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : (√a - √b) ^ 2 ≤ lrt a b - a + b := by
  have sb := Real.sq_sqrt hb.le
  have sa := Real.sq_sqrt ha
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp [lrt, sb]
  · have pa := Real.sqrt_pos.mpr h
    have pb := Real.sqrt_pos.mpr hb
    have l := Real.log_le_sub_one_of_pos (div_pos pb pa)
    rw [Real.log_div pb.ne' pa.ne', Real.log_sqrt hb.le, Real.log_sqrt ha] at l
    have m := mul_le_mul_of_nonneg_left l h.le
    have e : a * (√b / √a - 1) = √a * √b - a := by
      have q : a / √a = √a := by rw [div_eq_iff pa.ne', ← sq, sa]
      rw [mul_sub, mul_one, mul_div_assoc', mul_comm a, mul_div_assoc, q]; ring
    rw [e] at m
    unfold lrt; nlinarith

/-- **The comparison used for one step.** -/
theorem one_cmp {a b t y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 < t) : y * a ≤ y * b + t * (y ^ 2 * a + y ^ 2 * b) + (2 * t)⁻¹ * (lrt a b - a + b) := by
  have h := lrt_ge ha hb
  have sb := Real.sq_sqrt hb.le
  have sa := Real.sq_sqrt ha
  have h1 : (2 * t)⁻¹ * (√a - √b) ^ 2 ≤ (2 * t)⁻¹ * (lrt a b - a + b) := mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : y * (a - b) ≤ t / 2 * (y ^ 2 * (√a + √b) ^ 2) + (2 * t)⁻¹ * (√a - √b) ^ 2 := by
    have e : y * (a - b) = y * ((√a + √b) * (√a - √b)) := by rw [← sa, ← sb]; ring_nf; rw [Real.sqrt_sq (Real.sqrt_nonneg a), Real.sqrt_sq (Real.sqrt_nonneg b)]
    rw [e]
    have := sq_nonneg (t * (y * (√a + √b)) - (√a - √b))
    have k : t / 2 * (y ^ 2 * (√a + √b) ^ 2) + (2 * t)⁻¹ * (√a - √b) ^ 2 - y * ((√a + √b) * (√a - √b)) = (2 * t)⁻¹ * (t * (y * (√a + √b)) - (√a - √b)) ^ 2 := by field_simp; ring
    have := mul_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2 * t)) this
    linarith
  have h3 : (√a + √b) ^ 2 ≤ 2 * (a + b) := by nlinarith [sq_nonneg (√a - √b)]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg y)) (by positivity : 0 ≤ t / 2)
  linarith

/-- One row without marks as an experiment. -/
def rx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : Dns f) : Ex E where
  Ω := E
  ms := inferInstance
  P := stdGaussian E
  L := fun x v => f ⟪x, v⟫
  J := ∫ x, klFun (f x) ∂g1
  prob := inferInstance
  meas := by have := D.meas; fun_prop
  nn := fun x v => D.nn _
  one := fun v hv => (D.row hv 0).1.2
  ent := fun v hv => (ip_mp hv).integrable_comp_of_integrable D.ent
  le := fun v hv => le_of_eq (by
    have M := ip_mp hv
    have := integral_map (μ := stdGaussian E) (f := fun y => klFun (f y)) M.measurable.aemeasurable (measurable_klFun.comp D.meas).aestronglyMeasurable
    rw [M.map_eq] at this
    exact this.symm)

theorem bd_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ} (iA : Integrable A μ) (mB : Measurable B) {c C : ℝ} (c0 : 0 < c) (hB : ∀ q, c ≤ B q ∧ B q ≤ C) : Integrable (fun q => A q * Real.log (B q)) μ := by
  refine (iA.norm.mul_const (|Real.log c| + |Real.log C|)).mono' (iA.1.mul (Real.measurable_log.comp mB).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have s0 := c0.trans_le (hB x).1
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Real.log_le_log c0 (hB x).1, neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [Real.log_le_log s0 (hB x).2, le_abs_self (Real.log C), abs_nonneg (Real.log c)]

theorem Ex.ev_log (e : Ex E) {ρ : Measure E} (hρ : Sph ρ) : Integrable (fun ω => e.ev ρ ω * Real.log (e.ev ρ ω)) e.P :=
  (((e.inf_int hρ).add (e.ev_int hρ)).sub (integrable_const 1)).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply, Pi.sub_apply, klFun]; ring)

theorem mean_rng {ρ : Measure E} [IsProbabilityMeasure ρ] {k : E → ℝ} (mk : Measurable k) {c C : ℝ} (h : ∀ v, c ≤ k v ∧ k v ≤ C) : Integrable k ρ ∧ c ≤ ∫ v, k v ∂ρ ∧ ∫ v, k v ∂ρ ≤ C := by
  have i : Integrable k ρ := Integrable.of_bound mk.aestronglyMeasurable (|c| + |C|) (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h v).1, (h v).2, neg_abs_le c, le_abs_self C, abs_nonneg c, abs_nonneg C])
  refine ⟨i, ?_, ?_⟩
  · simpa using integral_mono (integrable_const c) i fun v => (h v).1
  · simpa using integral_mono i (integrable_const C) fun v => (h v).2

/-- **One step.** `L` is the likelihood of the past under the true model and `κ` under the working model. If `w` is chosen from the past such that the working model predicts a nonpositive mean
of `⟪x, w⟫` for the next row `x`, then the true mean is bounded by the increment of the relative entropy. -/
theorem one_step (e : Ex E) (D : Dns f) (S : Bdd s) {ρ : Measure E} (hρ : Sph ρ) {κ : e.Ω → E → ℝ} (mκ : Measurable (Function.uncurry κ)) {c C : ℝ} (c0 : 0 < c) (hκ : ∀ ω v, c ≤ κ ω v ∧ κ ω v ≤ C)
    {w : e.Ω → E} (mw : Measurable w) (w2 : ∀ ω, ‖w ω‖ ≤ 2) (hw : ∀ ω, m1d s * ∫ v, κ ω v * ⟪v, w ω⟫ ∂ρ ≤ 0) {t : ℝ} (ht : 0 < t) :
    m1d f * ∫ ω, ∫ v, e.L ω v * ⟪v, w ω⟫ ∂ρ ∂e.P ≤ 4 * t * (2 + m2d f + m2d s) +
      (2 * t)⁻¹ * (∫ q : e.Ω × E, lrt (∫ v, e.L q.1 v * f ⟪q.2, v⟫ ∂ρ) (∫ v, κ q.1 v * s ⟪q.2, v⟫ ∂ρ) ∂(e.P.prod (stdGaussian E)) - ∫ ω, lrt (∫ v, e.L ω v ∂ρ) (∫ v, κ ω v ∂ρ) ∂e.P) := by
  have := hρ.prob
  have mf := D.meas
  have ms := S.meas
  have mL := e.meas
  obtain ⟨cs, Cs, cs0, hs⟩ := S.bd
  have Mf := D.m2_nn
  have Ms := S.dns.m2_nn
  have κ0 (ω : e.Ω) (v : E) : 0 ≤ κ ω v := c0.le.trans (hκ ω v).1
  set Λ : e.Ω → ℝ := fun ω => ∫ v, e.L ω v ∂ρ with hΛ
  set Κ : e.Ω → ℝ := fun ω => ∫ v, κ ω v ∂ρ with hΚ
  set A : e.Ω × E → ℝ := fun q => ∫ v, e.L q.1 v * f ⟪q.2, v⟫ ∂ρ with hA
  set B : e.Ω × E → ℝ := fun q => ∫ v, κ q.1 v * s ⟪q.2, v⟫ ∂ρ with hB
  have mΛ : Measurable Λ := e.ev_meas ρ
  have mΚ : Measurable Κ := (mκ.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have mA : Measurable A := by
    have : Measurable fun q : (e.Ω × E) × E => e.L q.1.1 q.2 * f ⟪q.1.2, q.2⟫ := by
      have a : Measurable fun q : (e.Ω × E) × E => e.L q.1.1 q.2 := mL.comp (by fun_prop : Measurable fun q : (e.Ω × E) × E => (q.1.1, q.2))
      fun_prop
    exact (this.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have mB : Measurable B := by
    have : Measurable fun q : (e.Ω × E) × E => κ q.1.1 q.2 * s ⟪q.1.2, q.2⟫ := by
      have a : Measurable fun q : (e.Ω × E) × E => κ q.1.1 q.2 := mκ.comp (by fun_prop : Measurable fun q : (e.Ω × E) × E => (q.1.1, q.2))
      fun_prop
    exact (this.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have mκ' (ω : e.Ω) : Measurable (κ ω) := mκ.comp measurable_prodMk_left
  have Λ0 (ω : e.Ω) : 0 ≤ Λ ω := e.ev_nn ρ ω
  have A0 (q : e.Ω × E) : 0 ≤ A q := integral_nonneg fun v => mul_nonneg (e.nn _ _) (D.nn _)
  have Κr (ω : e.Ω) := mean_rng (ρ := ρ) (mκ' ω) (hκ ω)
  have Κ0 (ω : e.Ω) : 0 < Κ ω := c0.trans_le (Κr ω).2.1
  have C0 (ω : e.Ω) : 0 ≤ C := (Κ0 ω).le.trans (Κr ω).2.2
  have Br (q : e.Ω × E) : c * cs ≤ B q ∧ B q ≤ C * Cs := (mean_rng (ρ := ρ) (k := fun v => κ q.1 v * s ⟪q.2, v⟫) (by have := mκ' q.1; fun_prop) fun v =>
    ⟨mul_le_mul (hκ _ _).1 (hs _).1 cs0.le (κ0 _ _), mul_le_mul (hκ _ _).2 (hs _).2 (S.pos _).le (C0 q.1)⟩).2
  have B0 (q : e.Ω × E) : 0 < B q := (mul_pos c0 cs0).trans_le (Br q).1
  -- moments of the next row
  have G1 : ∀ᵐ ω ∂e.P, Integrable (e.L ω) ρ := e.good hρ
  have G1' : ∀ᵐ ω ∂e.P, _ := G1.mono fun ω h => D.mix hρ (e.meas_right ω) (e.nn ω) h (w ω)
  have G2 (ω : e.Ω) := S.dns.mix hρ (mκ' ω) (κ0 ω) (Κr ω).1 (w ω)
  have w4 (ω : e.Ω) : ‖w ω‖ ^ 2 ≤ 4 := by nlinarith [w2 ω, norm_nonneg (w ω)]
  set π := e.P.prod (stdGaussian E) with hπ
  set y : e.Ω × E → ℝ := fun q => ⟪q.2, w q.1⟫ with hy
  have my : Measurable y := by fun_prop
  set A' : e.Ω × E → ℝ := fun q => Λ q.1 / Κ q.1 * B q with hA'
  have mA' : Measurable A' := ((mΛ.comp measurable_fst).div (mΚ.comp measurable_fst)).mul mB
  have A'0 (q : e.Ω × E) : 0 ≤ A' q := mul_nonneg (div_nonneg (Λ0 _) (Κ0 _).le) (B0 q).le
  have iΛ : Integrable Λ e.P := e.ev_int hρ
  have Λ1 : ∫ ω, Λ ω ∂e.P = 1 := e.ev_one hρ
  have iA : Integrable A π := (e.mul (rx E D)).ev_int hρ
  have A1 : ∫ q, A q ∂π = 1 := (e.mul (rx E D)).ev_one hρ
  have iAl : Integrable (fun q => A q * Real.log (A q)) π := (e.mul (rx E D)).ev_log hρ
  have iA2 : Integrable (fun q => y q ^ 2 * A q) π := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨G1'.mono fun ω h => h.2.2.1, (iΛ.const_mul (4 * (1 + m2d f))).mono' (by fun_prop : Measurable fun q : e.Ω × E => ‖y q ^ 2 * A q‖).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (G1'.mono fun ω h => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have : ∫ x, ‖y (ω, x) ^ 2 * A (ω, x)‖ ∂(stdGaussian E) = ∫ x, ⟪x, w ω⟫ ^ 2 * ∫ v, e.L ω v * f ⟪x, v⟫ ∂ρ ∂(stdGaussian E) :=
      integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (A0 _)))
    rw [this]
    exact h.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w4 ω) (by linarith)) (Λ0 ω))
  have A2 : ∫ q, y q ^ 2 * A q ∂π ≤ 4 * (1 + m2d f) := by
    rw [integral_prod _ iA2]
    have := integral_mono_ae iA2.integral_prod_left (iΛ.const_mul (4 * (1 + m2d f))) (G1'.mono fun ω h => h.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w4 ω) (by linarith)) (Λ0 ω)))
    rwa [integral_const_mul, Λ1, mul_one] at this
  have A'x (ω : e.Ω) : Integrable (fun x => A' (ω, x)) (stdGaussian E) ∧ ∫ x, A' (ω, x) ∂(stdGaussian E) = Λ ω := by
    refine ⟨(G2 ω).1.1.const_mul (Λ ω / Κ ω), ?_⟩
    have : ∫ x, A' (ω, x) ∂(stdGaussian E) = Λ ω / Κ ω * ∫ x : E, ∫ v, κ ω v * s ⟪x, v⟫ ∂ρ ∂(stdGaussian E) := integral_const_mul (Λ ω / Κ ω) fun x : E => ∫ v, κ ω v * s ⟪x, v⟫ ∂ρ
    rw [this, (G2 ω).1.2]; exact div_mul_cancel₀ _ (Κ0 ω).ne'
  have A'y (ω : e.Ω) : Integrable (fun x => y (ω, x) ^ 2 * A' (ω, x)) (stdGaussian E) ∧ ∫ x, y (ω, x) ^ 2 * A' (ω, x) ∂(stdGaussian E) ≤ 4 * (1 + m2d s) * Λ ω := by
    have e1 (x : E) : y (ω, x) ^ 2 * A' (ω, x) = Λ ω / Κ ω * (⟪x, w ω⟫ ^ 2 * ∫ v, κ ω v * s ⟪x, v⟫ ∂ρ) := by simp only [hy, hA', hB]; ring
    simp only [e1]
    refine ⟨(G2 ω).2.2.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ((G2 ω).2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w4 ω) (by linarith)) (Κ0 ω).le)) (div_nonneg (Λ0 ω) (Κ0 ω).le)).trans (le_of_eq ?_)
    have := (Κ0 ω).ne'
    change Λ ω / Κ ω * (4 * (1 + m2d s) * Κ ω) = _
    field_simp
  have iA' : Integrable A' π := by
    rw [integrable_prod_iff mA'.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun ω => (A'x ω).1, iΛ.congr (Eventually.of_forall fun ω => ?_)⟩
    simp only
    rw [← (A'x ω).2]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (A'0 _)).symm)
  have A'1 : ∫ q, A' q ∂π = 1 := by
    rw [integral_prod _ iA', ← Λ1]
    exact integral_congr_ae (Eventually.of_forall fun ω => (A'x ω).2)
  have iA2' : Integrable (fun q => y q ^ 2 * A' q) π := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨Eventually.of_forall fun ω => (A'y ω).1, (iΛ.const_mul (4 * (1 + m2d s))).mono' (by fun_prop : Measurable fun q : e.Ω × E => ‖y q ^ 2 * A' q‖).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (A'y ω).2
    exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (A'0 _)))
  have A2' : ∫ q, y q ^ 2 * A' q ∂π ≤ 4 * (1 + m2d s) := by
    rw [integral_prod _ iA2']
    have := integral_mono_ae iA2'.integral_prod_left (iΛ.const_mul (4 * (1 + m2d s))) (Eventually.of_forall fun ω => (A'y ω).2)
    rwa [integral_const_mul, Λ1, mul_one] at this
  have frst {H : e.Ω × E → ℝ} (mH : Measurable H) (H0 : ∀ q, 0 ≤ H q) (i1 : Integrable H π) (i2 : Integrable (fun q => y q ^ 2 * H q) π) : Integrable (fun q => y q * H q) π := by
    refine (i1.add i2).mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (H0 q), Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs (y q), sq_nonneg (|y q| - 1), H0 q]
  have iA1 := frst mA A0 iA iA2
  have iA1' := frst mA' A'0 iA' iA2'
  have V1 : ∫ q, y q * A q ∂π = m1d f * ∫ ω, ∫ v, e.L ω v * ⟪v, w ω⟫ ∂ρ ∂e.P := by
    rw [integral_prod _ iA1, ← integral_const_mul]
    exact integral_congr_ae (G1'.mono fun ω h => h.2.1.2)
  have V2 : ∫ q, y q * A' q ∂π ≤ 0 := by
    rw [integral_prod _ iA1']
    refine integral_nonpos fun ω => ?_
    have e1 (x : E) : y (ω, x) * A' (ω, x) = Λ ω / Κ ω * (⟪x, w ω⟫ * ∫ v, κ ω v * s ⟪x, v⟫ ∂ρ) := by simp only [hy, hA', hB]; ring
    simp only [e1]
    rw [integral_const_mul, (G2 ω).2.1.2]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Λ0 ω) (Κ0 ω).le) (hw ω)
  -- entropies
  have iH : Integrable (fun q => lrt (A q) (B q)) π := (iAl.sub (bd_int iA mB (mul_pos c0 cs0) Br)).congr (Eventually.of_forall fun q => by simp only [Pi.sub_apply, lrt]; ring)
  have ih : Integrable (fun ω => lrt (Λ ω) (Κ ω)) e.P := ((e.ev_log hρ).sub (bd_int iΛ mΚ c0 fun ω => (Κr ω).2)).congr (Eventually.of_forall fun ω => by simp only [Pi.sub_apply, lrt]; rw [mul_sub]; rfl)
  have mdl : Measurable fun q : e.Ω × E => Real.log (Λ q.1) - Real.log (Κ q.1) := (Real.measurable_log.comp (mΛ.comp measurable_fst)).sub (Real.measurable_log.comp (mΚ.comp measurable_fst))
  have iD : Integrable (fun q => A q * (Real.log (Λ q.1) - Real.log (Κ q.1))) π := by
    have mD : Measurable fun q : e.Ω × E => A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) := mA.mul mdl
    rw [integrable_prod_iff mD.aestronglyMeasurable]
    refine ⟨G1'.mono fun ω h => h.1.1.mul_const (Real.log (Λ ω) - Real.log (Κ ω)), ih.norm.congr (G1'.mono fun ω h => ?_)⟩
    simp only [norm_mul, Real.norm_of_nonneg (A0 _)]
    rw [integral_mul_const]
    have : ∫ x, A (ω, x) ∂(stdGaussian E) = Λ ω := h.1.2
    rw [this, lrt, norm_mul, Real.norm_of_nonneg (Λ0 ω)]
  have VD : ∫ q, A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) ∂π = ∫ ω, lrt (Λ ω) (Κ ω) ∂e.P := by
    rw [integral_prod _ iD]
    refine integral_congr_ae (G1'.mono fun ω h => ?_)
    simp only
    rw [integral_mul_const]
    have : ∫ x, A (ω, x) ∂(stdGaussian E) = Λ ω := h.1.2
    rw [this, lrt]
  have iE : Integrable (fun q => (lrt (A q) (B q) - A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) - A q + A' q)) π := ((iH.sub iD).sub iA).add iA'
  have pt : ∀ᵐ q ∂π, y q * A q ≤ y q * A' q + t * (y q ^ 2 * A q + y q ^ 2 * A' q) + (2 * t)⁻¹ * (lrt (A q) (B q) - A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) - A q + A' q) := by
    have : ∀ᵐ q ∂π, Integrable (e.L q.1) ρ := Measure.quasiMeasurePreserving_fst.ae G1
    filter_upwards [this] with q hq
    rcases (Λ0 q.1).eq_or_lt with h | h
    · have z := (integral_eq_zero_iff_of_nonneg (e.nn q.1) hq).mp h.symm
      have a : A q = 0 := integral_eq_zero_of_ae (z.mono fun v hv => by simp only [hv, Pi.zero_apply, zero_mul])
      have b : A' q = 0 := by simp only [hA', ← h, zero_div, zero_mul]
      rw [a, b]; simp [lrt]
    · have a : 0 < A' q := mul_pos (div_pos h (Κ0 _)) (B0 q)
      have l : lrt (A q) (A' q) = lrt (A q) (B q) - A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) := by
        simp only [lrt, hA']
        rw [Real.log_mul (div_pos h (Κ0 _)).ne' (B0 q).ne', Real.log_div h.ne' (Κ0 _).ne']; ring
      rw [← l]; exact one_cmp (A0 q) a ht
  have I1 : Integrable (fun q => y q ^ 2 * A q + y q ^ 2 * A' q) π := iA2.add iA2'
  have I2 : Integrable (fun q => y q * A' q + t * (y q ^ 2 * A q + y q ^ 2 * A' q)) π := iA1'.add (I1.const_mul t)
  have fin := integral_mono_ae iA1 (I2.add (iE.const_mul _)) pt
  simp only [Pi.add_apply] at fin
  have j1 : Integrable (fun q => lrt (A q) (B q) - A q * (Real.log (Λ q.1) - Real.log (Κ q.1))) π := iH.sub iD
  have j2 : Integrable (fun q => lrt (A q) (B q) - A q * (Real.log (Λ q.1) - Real.log (Κ q.1)) - A q) π := j1.sub iA
  rw [V1, integral_add I2 (iE.const_mul _), integral_add iA1' (I1.const_mul t), integral_const_mul, integral_const_mul, integral_add iA2 iA2', integral_add j2 iA', integral_sub j1 iA,
    integral_sub iH iD, VD, A1, A'1] at fin
  have q1 := mul_le_mul_of_nonneg_left (add_le_add A2 A2') ht.le
  linarith
end Full
