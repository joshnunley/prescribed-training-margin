import Full.Fg1
/-! **`I` is nondecreasing** on `[0, 1)`, for every law of the scalar with a second moment. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {c c' : ℝ}

theorem phs_meas (h : c ^ 2 < 1) : Measurable (phs ν c) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  exact (msc_cont (M := ν.map fun x => c * x) (by linarith)).measurable

theorem phs_L2 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {B : X → ℝ} (h : c ^ 2 < 1) (mB : Measurable B) (hB : MemLp B 2 μ) : MemLp (fun ω => phs ν c (B ω)) 2 μ := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  exact msc_L2 (M := ν.map fun x => c * x) (by linarith) mB hB

/-- The score against a function of the observation. -/
theorem phs_tw (hν : MemLp (fun x : ℝ => x) 2 ν) (h : c ^ 2 < 1) {ψ : ℝ → ℝ} (mψ : Measurable ψ) (hψ : MemLp (fun p => ψ (Bsc c (1 - c ^ 2) p)) 2 (ν.prod g1)) :
    (1 - c ^ 2) * ∫ p, phs ν c (Bsc c (1 - c ^ 2) p) * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) = ∫ p, (c * p.1 - c ^ 2 * Bsc c (1 - c ^ 2) p) * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) := by
  have t := msc_tower hν (c := c) (q := 1 - c ^ 2) (by linarith) mψ hψ
  have b2 := Bsc_L2 hν c (1 - c ^ 2)
  have mb := Bsc_meas hν c (1 - c ^ 2)
  have g2 : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν.prod g1) := hν.comp_measurePreserving measurePreserving_fst
  have i1 : Integrable (fun p : ℝ × ℝ => p.1 * ψ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := g2.integrable_mul hψ
  have i2 : Integrable (fun p : ℝ × ℝ => Bsc c (1 - c ^ 2) p * ψ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := b2.integrable_mul hψ
  have i3 : Integrable (fun p : ℝ × ℝ => phs ν c (Bsc c (1 - c ^ 2) p) * ψ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := (phs_L2 h mb b2).integrable_mul hψ
  have e1 : ∫ p, ((1 - (1 - c ^ 2)) * Bsc c (1 - c ^ 2) p + (1 - c ^ 2) * msc (ν.map fun x => c * x) (1 - c ^ 2) (Bsc c (1 - c ^ 2) p)) * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) =
      c ^ 2 * ∫ p, Bsc c (1 - c ^ 2) p * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) + (1 - c ^ 2) * ∫ p, phs ν c (Bsc c (1 - c ^ 2) p) * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [phs]; ring)
  have e2 : ∫ p, (c * p.1 - c ^ 2 * Bsc c (1 - c ^ 2) p) * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) = c * ∫ p, p.1 * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) - c ^ 2 * ∫ p, Bsc c (1 - c ^ 2) p * ψ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  rw [e2, t, e1]; ring

/-- **Two levels of the observation**: `E φ_c'(X) φ_c(Y) = (c' / c) E φ_c(Y)²` for `Y = (c / c') X + √(1 - (c / c')²) N`. -/
theorem phs_two (hν : MemLp (fun x : ℝ => x) 2 ν) (h0 : 0 < c) (h : c < c') (h1 : c' < 1) :
    Ihc ν c / c ^ 2 ≤ Ihc ν c' / c' ^ 2 := by
  have h0' := h0.trans h
  have q' : c' ^ 2 < 1 := by nlinarith
  have q : c ^ 2 < 1 := by nlinarith
  have cc : c ^ 2 < c' ^ 2 := by nlinarith
  set a := c / c' with ha
  have a0 : 0 < a := div_pos h0 h0'
  have ac : a * c' = c := div_mul_cancel₀ _ h0'.ne'
  have a1 : a ^ 2 < 1 := by rw [ha, div_pow, div_lt_one (by positivity)]; exact cc
  set b := √(1 - a ^ 2) with hb
  have b2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  set r := √(1 - c ^ 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have r2 : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  set r' := √(1 - c' ^ 2) with hr'
  have r0' : 0 < r' := Real.sqrt_pos.mpr (by linarith)
  have r2' : r' ^ 2 = 1 - c' ^ 2 := Real.sq_sqrt (by linarith)
  -- the rotation
  set t := (a * r' / r) ^ 2 with ht
  have st : √t = a * r' / r := Real.sqrt_sq (by positivity)
  have t1 : 1 - t = (b / r) ^ 2 := by
    rw [ht, div_pow, div_pow, b2, mul_pow, r2', r2, eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith : (1 - c ^ 2) ≠ 0), ← ac]; ring
  have st' : √(1 - t) = b / r := by rw [t1]; exact Real.sqrt_sq (by positivity)
  have R := rot_pair (π := ν) (p := t) (by positivity) (by have := sq_nonneg (b / r); linarith)
  rw [st, st'] at R
  set Ω := (ν.prod g1).prod g1
  have mb := Bsc_meas hν c (1 - c ^ 2)
  have mb' := Bsc_meas hν c' (1 - c' ^ 2)
  have m1 := phs_meas (ν := ν) q
  have m1' := phs_meas (ν := ν) q'
  have X2 : MemLp (fun ω : (ℝ × ℝ) × ℝ => Bsc c' (1 - c' ^ 2) ω.1) 2 Ω := (Bsc_L2 hν c' _).comp_measurePreserving measurePreserving_fst
  have N2 : MemLp (fun ω : (ℝ × ℝ) × ℝ => ω.2) 2 Ω := g1_ml2.comp_measurePreserving measurePreserving_snd
  have Y2 : MemLp (fun ω : (ℝ × ℝ) × ℝ => a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) 2 Ω := (X2.const_mul a).add (N2.const_mul b)
  have mX : Measurable fun ω : (ℝ × ℝ) × ℝ => Bsc c' (1 - c' ^ 2) ω.1 := mb'.comp measurable_fst
  have mY : Measurable fun ω : (ℝ × ℝ) × ℝ => a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2 := by fun_prop
  have F2 := phs_L2 (ν := ν) q' mX X2
  have G2 := phs_L2 (ν := ν) q mY Y2
  -- the second observation has the law of the model at the level `c`
  have eY (ω : (ℝ × ℝ) × ℝ) : a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2 = Bsc c (1 - c ^ 2) (ω.1.1, a * r' / r * ω.1.2 + b / r * ω.2) := by
    simp only [Bsc]
    rw [← hr, ← hr', ← ac]; field_simp; ring
  have en (ω : (ℝ × ℝ) × ℝ) : ω.1.2 = a * r' / r * (a * r' / r * ω.1.2 + b / r * ω.2) - b / r * (-(b / r) * ω.1.2 + a * r' / r * ω.2) := by
    have : a * r' / r * (a * r' / r * ω.1.2 + b / r * ω.2) - b / r * (-(b / r) * ω.1.2 + a * r' / r * ω.2) = ((a * r' / r) ^ 2 + (b / r) ^ 2) * ω.1.2 := by ring
    rw [this, ← t1]; ring
  set φ := phs ν c with hφ
  set φ' := phs ν c' with hφ'
  have B2 := Bsc_L2 hν c (1 - c ^ 2)
  have P2 := phs_L2 (ν := ν) q mb B2
  have g2 : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν.prod g1) := hν.comp_measurePreserving measurePreserving_fst
  have z2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (ν.prod g1) := g1_ml2.comp_measurePreserving measurePreserving_snd
  have j1 : Integrable (fun p : ℝ × ℝ => p.1 * φ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := g2.integrable_mul P2
  have j2 : Integrable (fun p : ℝ × ℝ => p.2 * φ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := z2.integrable_mul P2
  have j0 : Integrable (fun p : ℝ × ℝ => φ (Bsc c (1 - c ^ 2) p)) (ν.prod g1) := P2.integrable one_le_two
  set T1 := ∫ p, p.1 * φ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1)
  set T3 := ∫ p, p.2 * φ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1)
  -- second moment at the level `c`
  have k3 : Ihc ν c = c * T1 - c ^ 2 / r * T3 := by
    have k := phs_tw hν q m1 P2
    have e : ∫ p, (c * p.1 - c ^ 2 * Bsc c (1 - c ^ 2) p) * φ (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1) = c * (1 - c ^ 2) * T1 - c ^ 2 * r * T3 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (j1.const_mul _) (j2.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Bsc]; ring
    rw [e] at k
    have k' : (1 - c ^ 2) * Ihc ν c = c * (1 - c ^ 2) * T1 - c ^ 2 * r * T3 := by
      rw [← k]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun p => pow_two _)
    have : (1 - c ^ 2) * (c * T1 - c ^ 2 / r * T3) = c * (1 - c ^ 2) * T1 - c ^ 2 * r * T3 := by rw [← r2]; field_simp
    exact mul_left_cancel₀ (by linarith : (1 - c ^ 2) ≠ 0) (k'.trans this.symm)
  -- second moment of the second observation
  have k4 : ∫ ω, φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) ^ 2 ∂Ω = Ihc ν c := by
    have m : Measurable fun q : (ℝ × ℝ) × ℝ => φ (Bsc c (1 - c ^ 2) q.1) ^ 2 := ((m1.comp mb).comp measurable_fst).pow_const 2
    have w := (mpint R m).2
    simp only [← eY] at w
    rw [w]
    exact integral_fun_fst (μ := ν.prod g1) (ν := g1) (fun p => φ (Bsc c (1 - c ^ 2) p) ^ 2) |>.trans (by simp only [probReal_univ, one_smul]; rfl)
  have k5 : ∫ ω, φ' (Bsc c' (1 - c' ^ 2) ω.1) ^ 2 ∂Ω = Ihc ν c' :=
    integral_fun_fst (μ := ν.prod g1) (ν := g1) (fun p => φ' (Bsc c' (1 - c' ^ 2) p) ^ 2) |>.trans (by simp only [probReal_univ, one_smul]; rfl)
  -- the mixed moment
  have k6 : ∫ ω, φ' (Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) ∂Ω = c' * T1 - c' ^ 2 * a / r * T3 := by
    have iF : Integrable (fun ω : (ℝ × ℝ) × ℝ => φ' (Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2)) Ω := F2.integrable_mul G2
    have W2 : MemLp (fun ω : (ℝ × ℝ) × ℝ => c' * ω.1.1 - c' ^ 2 * Bsc c' (1 - c' ^ 2) ω.1) 2 Ω := ((g2.comp_measurePreserving measurePreserving_fst).const_mul c').sub (X2.const_mul (c' ^ 2))
    have iW : Integrable (fun ω : (ℝ × ℝ) × ℝ => (c' * ω.1.1 - c' ^ 2 * Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2)) Ω := W2.integrable_mul G2
    have s1 : (1 - c' ^ 2) * ∫ ω, φ' (Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) ∂Ω = ∫ ω, (c' * ω.1.1 - c' ^ 2 * Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) ∂Ω := by
      rw [integral_prod_symm _ iF, integral_prod_symm _ iW, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have L : MemLp (fun p : ℝ × ℝ => a * Bsc c' (1 - c' ^ 2) p + b * z) 2 (ν.prod g1) := ((Bsc_L2 hν c' _).const_mul a).add (memLp_const _)
      exact phs_tw hν q' (ψ := fun x => φ (a * x + b * z)) (m1.comp (by fun_prop)) (phs_L2 q (by fun_prop) L)
    have m : Measurable fun q : (ℝ × ℝ) × ℝ => (c' * q.1.1 - c' ^ 2 * (c' * q.1.1 + r' * (a * r' / r * q.1.2 - b / r * q.2))) * φ (Bsc c (1 - c ^ 2) q.1) := by
      have k : Measurable fun q : (ℝ × ℝ) × ℝ => φ (Bsc c (1 - c ^ 2) q.1) := (m1.comp mb).comp measurable_fst
      exact Measurable.mul (by fun_prop) k
    have w := (mpint R m).2
    have e (ω : (ℝ × ℝ) × ℝ) : (c' * ω.1.1 - c' ^ 2 * (c' * ω.1.1 + r' * (a * r' / r * (a * r' / r * ω.1.2 + b / r * ω.2) - b / r * (-(b / r) * ω.1.2 + a * r' / r * ω.2)))) * φ (Bsc c (1 - c ^ 2) (ω.1.1, a * r' / r * ω.1.2 + b / r * ω.2)) =
        (c' * ω.1.1 - c' ^ 2 * Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) := by
      rw [← en, ← eY]; rfl
    rw [integral_congr_ae (Eventually.of_forall e)] at w
    have l1 : Integrable (fun q : (ℝ × ℝ) × ℝ => q.1.1 * φ (Bsc c (1 - c ^ 2) q.1)) Ω := j1.comp_fst g1
    have l2 : Integrable (fun q : (ℝ × ℝ) × ℝ => q.1.2 * φ (Bsc c (1 - c ^ 2) q.1)) Ω := j2.comp_fst g1
    have l3 : Integrable (fun q : (ℝ × ℝ) × ℝ => φ (Bsc c (1 - c ^ 2) q.1) * q.2) Ω := j0.mul_prod g1_id_int
    have n1 : ∫ q : (ℝ × ℝ) × ℝ, q.1.1 * φ (Bsc c (1 - c ^ 2) q.1) ∂Ω = T1 := integral_fun_fst (μ := ν.prod g1) (ν := g1) (fun p => p.1 * φ (Bsc c (1 - c ^ 2) p)) |>.trans (by simp [T1])
    have n2 : ∫ q : (ℝ × ℝ) × ℝ, q.1.2 * φ (Bsc c (1 - c ^ 2) q.1) ∂Ω = T3 := integral_fun_fst (μ := ν.prod g1) (ν := g1) (fun p => p.2 * φ (Bsc c (1 - c ^ 2) p)) |>.trans (by simp [T3])
    have n3 : ∫ q : (ℝ × ℝ) × ℝ, φ (Bsc c (1 - c ^ 2) q.1) * q.2 ∂Ω = 0 := (integral_prod_mul (μ := ν.prod g1) (ν := g1) (fun p => φ (Bsc c (1 - c ^ 2) p)) fun x => x).trans (by rw [g1_lin, mul_zero])
    have l12 : Integrable (fun q : (ℝ × ℝ) × ℝ => c' * (1 - c' ^ 2) * (q.1.1 * φ (Bsc c (1 - c ^ 2) q.1)) - c' ^ 2 * r' * (a * r' / r) * (q.1.2 * φ (Bsc c (1 - c ^ 2) q.1))) Ω := (l1.const_mul _).sub (l2.const_mul _)
    have e3 : ∫ q : (ℝ × ℝ) × ℝ, (c' * q.1.1 - c' ^ 2 * (c' * q.1.1 + r' * (a * r' / r * q.1.2 - b / r * q.2))) * φ (Bsc c (1 - c ^ 2) q.1) ∂Ω = c' * (1 - c' ^ 2) * T1 - c' ^ 2 * r' * (a * r' / r) * T3 := by
      have : ∫ q : (ℝ × ℝ) × ℝ, (c' * (1 - c' ^ 2) * (q.1.1 * φ (Bsc c (1 - c ^ 2) q.1)) - c' ^ 2 * r' * (a * r' / r) * (q.1.2 * φ (Bsc c (1 - c ^ 2) q.1)) + c' ^ 2 * r' * (b / r) * (φ (Bsc c (1 - c ^ 2) q.1) * q.2)) ∂Ω =
          c' * (1 - c' ^ 2) * T1 - c' ^ 2 * r' * (a * r' / r) * T3 := by
        rw [integral_add l12 (l3.const_mul _), integral_sub (l1.const_mul _) (l2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, n1, n2, n3]; ring
      rw [← this]
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    have s2 := s1.trans (w.trans e3)
    have : (1 - c' ^ 2) * (c' * T1 - c' ^ 2 * a / r * T3) = c' * (1 - c' ^ 2) * T1 - c' ^ 2 * r' * (a * r' / r) * T3 := by
      have : c' ^ 2 * r' * (a * r' / r) * T3 = c' ^ 2 * (a / r) * T3 * r' ^ 2 := by ring
      rw [this, r2']; ring
    exact mul_left_cancel₀ (by linarith : (1 - c' ^ 2) ≠ 0) (s2.trans this.symm)
  -- comparison
  have k7 : 0 ≤ ∫ ω, (φ' (Bsc c' (1 - c' ^ 2) ω.1) - a⁻¹ * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2)) ^ 2 ∂Ω := integral_nonneg fun _ => sq_nonneg _
  have i1 : Integrable (fun ω : (ℝ × ℝ) × ℝ => φ' (Bsc c' (1 - c' ^ 2) ω.1) ^ 2) Ω := F2.integrable_sq
  have i2 : Integrable (fun ω : (ℝ × ℝ) × ℝ => φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2) ^ 2) Ω := G2.integrable_sq
  have i3 : Integrable (fun ω : (ℝ × ℝ) × ℝ => φ' (Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2)) Ω := F2.integrable_mul G2
  have i13 : Integrable (fun ω : (ℝ × ℝ) × ℝ => φ' (Bsc c' (1 - c' ^ 2) ω.1) ^ 2 - 2 * a⁻¹ * (φ' (Bsc c' (1 - c' ^ 2) ω.1) * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2))) Ω := i1.sub (i3.const_mul _)
  have e : ∫ ω, (φ' (Bsc c' (1 - c' ^ 2) ω.1) - a⁻¹ * φ (a * Bsc c' (1 - c' ^ 2) ω.1 + b * ω.2)) ^ 2 ∂Ω = Ihc ν c' - 2 * a⁻¹ * (c' * T1 - c' ^ 2 * a / r * T3) + a⁻¹ ^ 2 * Ihc ν c := by
    rw [← k5, ← k4, ← k6, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i3.const_mul _), ← integral_add i13 (i2.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have e2 : c' * T1 - c' ^ 2 * a / r * T3 = a⁻¹ * Ihc ν c := by rw [k3, ← ac]; field_simp
  rw [e, e2] at k7
  have e3 : a⁻¹ ^ 2 * Ihc ν c ≤ Ihc ν c' := by nlinarith
  have e4 : a⁻¹ ^ 2 = c' ^ 2 / c ^ 2 := by rw [ha, inv_div, div_pow]
  rw [e4] at e3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left e3 (sq_nonneg c)
  have h5 : c ^ 2 * (c' ^ 2 / c ^ 2 * Ihc ν c) = Ihc ν c * c' ^ 2 := by field_simp
  linarith

theorem int_sq_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ} (h : MemLp F 2 μ) : (∫ ω, F ω ∂μ) ^ 2 ≤ ∫ ω, F ω ^ 2 ∂μ := by
  have v := variance_nonneg F μ
  rw [variance_eq_sub h] at v
  have : (μ[F ^ 2] : ℝ) = ∫ ω, F ω ^ 2 ∂μ := rfl
  linarith

/-- **`I` is nondecreasing.** -/
theorem Isd_mono {f : ℝ → ℝ} (C : Cls f) : MonotoneOn (Isd f) (Ico 0 1) := by
  have := C.mlw_prob
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have t0 : 0 < t := hs.1.trans_lt hst
  have st := Real.sqrt_pos.mpr t0
  have s1 : √t < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [ht.2])
  have sq := Real.sq_sqrt t0.le
  rcases hs.1.eq_or_lt with rfl | s0
  · have q : 0 < 1 - √t ^ 2 := by rw [sq]; linarith [ht.2]
    have m := msc_mean C.mlw_L2 (c := √t) (q := 1 - √t ^ 2) q (by ring)
    have b2 := phs_L2 (ν := mlw f) (c := √t) (by linarith) (Bsc_meas C.mlw_L2 √t (1 - √t ^ 2)) (Bsc_L2 C.mlw_L2 √t (1 - √t ^ 2))
    have v := int_sq_le b2
    change (∫ p, phs (mlw f) √t (Bsc √t (1 - √t ^ 2) p) ∂((mlw f).prod g1)) ^ 2 ≤ Ihc (mlw f) √t at v
    have e : ∫ p, phs (mlw f) √t (Bsc √t (1 - √t ^ 2) p) ∂((mlw f).prod g1) = √t * ∫ x, x ∂(mlw f) := m
    rw [e, mul_pow, sq] at v
    rw [Isd_eq C t0 ht.2, le_div_iff₀ t0, Isd, if_pos rfl]
    have e2 : ∫ x, x ∂(mlw f) = ∫ x, x * f x ∂g1 := by rw [C.mlw_int]; exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [e2] at v; linarith
  · have := phs_two C.mlw_L2 (Real.sqrt_pos.mpr s0) (Real.sqrt_lt_sqrt s0.le hst) s1
    rwa [sq, Real.sq_sqrt s0.le, ← Isd_eq C s0 hs.2, ← Isd_eq C t0 ht.2] at this
end Full
