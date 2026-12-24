import Full.Fb2
/-! **Identities of the scalar model.** For the score `φ` of `B = c G + √q N` with `c² + q = 1`: `E N φ(B) = √q E φ'(B)`, `c (E G φ(B) - c E φ'(B)) = E φ(B)²` and `E φ(B) = c E G`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M ν : Measure ℝ} [IsProbabilityMeasure M] [IsProbabilityMeasure ν] {q c x : ℝ}

/-- The observation. -/
def Bsc (c q : ℝ) (p : ℝ × ℝ) : ℝ := c * p.1 + √q * p.2

theorem msc_lin (hq : 0 < q) : ∃ C, 0 ≤ C ∧ (∀ x, |msc M q x| ≤ C * (1 + |x|)) ∧ ∀ x, |msd M q x| ≤ C * (1 + x ^ 2) := by
  set L := 2 * -Real.log (zm0 M q 0) with hL
  have L0 : 0 ≤ L := by
    have := Real.log_nonpos (zm0_pos (M := M) hq 0).le (zm0_le hq 0)
    rw [hL]; linarith
  have h1 (x : ℝ) : |msc M q x| ≤ (2 + 2 / q ^ 2 + 2 / q * L) * (1 + |x|) := by
    have g := msc_grow (M := M) hq x
    have a : |msc M q x - x| ≤ 1 + 2 / q ^ 2 + 2 / q * L + (1 + 2 / q ^ 2) * |x| := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      refine g.trans ?_
      have e : 2 / q * (x ^ 2 / q + L) = 2 / q ^ 2 * |x| ^ 2 + 2 / q * L := by rw [sq_abs]; field_simp
      rw [← hL, e]
      set A := 2 / q ^ 2
      set B := 2 / q * L
      have A0 : 0 ≤ A := by positivity
      have B0 : 0 ≤ B := by positivity
      have x0 := abs_nonneg x
      have t1 : 0 ≤ A * |x| ^ 2 := by positivity
      have t2 : 0 ≤ A ^ 2 * |x| ^ 2 := by positivity
      have t3 : 0 ≤ (1 + A + B) * ((1 + A) * |x|) := by positivity
      nlinarith [sq_nonneg A, sq_nonneg B, mul_nonneg A0 B0, sq_nonneg |x|]
    have b := abs_add_le (msc M q x - x) x
    rw [sub_add_cancel] at b
    have x0 := abs_nonneg x
    have B0 : 0 ≤ 2 / q * L * |x| := by positivity
    nlinarith
  have h2 (x : ℝ) : |msd M q x| ≤ (1 + 1 / q + 4 / q ^ 2 + 4 / q * L) * (1 + x ^ 2) := by
    refine (msd_grow (M := M) hq x).trans ?_
    have e : 4 / q * (x ^ 2 / q + L) = 4 / q ^ 2 * x ^ 2 + 4 / q * L := by field_simp
    rw [← hL, e]
    have t1 : 0 ≤ (1 + 1 / q + 4 / q * L) * x ^ 2 := by positivity
    have t2 : 0 ≤ 4 / q ^ 2 := by positivity
    nlinarith
  refine ⟨max (2 + 2 / q ^ 2 + 2 / q * L) (1 + 1 / q + 4 / q ^ 2 + 4 / q * L), le_max_of_le_left (by positivity), fun x => ?_, fun x => ?_⟩
  · exact (h1 x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (h2 x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {B : X → ℝ}

theorem msc_L2 (hq : 0 < q) (mB : Measurable B) (hB : MemLp B 2 μ) : MemLp (fun ω => msc M q (B ω)) 2 μ := by
  obtain ⟨C, C0, h, _⟩ := msc_lin (M := M) hq
  have d1 : MemLp (fun ω => |B ω|) 2 μ := hB.norm
  have d2 : MemLp (fun ω => 1 + |B ω|) 2 μ := (memLp_const (1:ℝ)).add d1
  have d : MemLp (fun ω => C * (1 + |B ω|)) 2 μ := d2.const_mul C
  have m : Measurable fun ω => msc M q (B ω) := (msc_cont hq).measurable.comp mB
  refine MemLp.of_le d m.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  have p : 0 ≤ C * (1 + |B ω|) := mul_nonneg C0 (by positivity)
  exact (h (B ω)).trans (Real.norm_of_nonneg p).ge

theorem msd_L1 (hq : 0 < q) (mB : Measurable B) (hB : MemLp B 2 μ) : Integrable (fun ω => msd M q (B ω)) μ := by
  obtain ⟨C, C0, _, h⟩ := msc_lin (M := M) hq
  have d : Integrable (fun ω => C * (1 + B ω ^ 2)) μ := ((integrable_const 1).add hB.integrable_sq).const_mul C
  have m : Measurable fun ω => msd M q (B ω) := (msd_cont hq).measurable.comp mB
  exact d.mono' m.aestronglyMeasurable (Eventually.of_forall fun ω => h _)

theorem mpint {Y : Type} [MeasurableSpace Y] {μ' : Measure Y} {T : X → Y} (h : MeasurePreserving T μ μ') {F : Y → ℝ} (mF : Measurable F) : (Integrable F μ' ↔ Integrable (fun x => F (T x)) μ) ∧ ∫ x, F (T x) ∂μ = ∫ y, F y ∂μ' :=
  ⟨(h.integrable_comp mF.aestronglyMeasurable).symm, by rw [← h.map_eq, integral_map h.measurable.aemeasurable mF.aestronglyMeasurable]⟩
end

/-- Integration by parts in one normal variable. -/
theorem msc_stein (hq : 0 < q) (u s : ℝ) : Integrable (fun z => z * msc M q (u + s * z)) g1 ∧ ∫ z, z * msc M q (u + s * z) ∂g1 = s * ∫ z, msd M q (u + s * z) ∂g1 := by
  have hB : MemLp (fun z : ℝ => u + s * z) 2 g1 := (memLp_const u).add (g1_ml2.const_mul s)
  have mB : Measurable fun z : ℝ => u + s * z := by fun_prop
  have i1 := msc_L2 (M := M) hq mB hB
  have i2 := msd_L1 (M := M) hq mB hB
  have i3 : Integrable (fun z => z * msc M q (u + s * z)) g1 := g1_ml2.integrable_mul i1
  refine ⟨i3, ?_⟩
  rw [stein (f := fun z => msc M q (u + s * z)) (f' := fun z => s * msd M q (u + s * z)) (fun z => ?_) (i1.integrable one_le_two) (i2.const_mul s) i3, integral_const_mul]
  have h := (msc_der (M := M) hq (u + s * z)).comp z (((hasDerivAt_id z).const_mul s).const_add u)
  exact h.congr_deriv (by ring)

section
variable (hν : MemLp (fun x : ℝ => x) 2 ν)
include hν

theorem Bsc_L2 (c q : ℝ) : MemLp (Bsc c q) 2 (ν.prod g1) :=
  ((hν.comp_measurePreserving measurePreserving_fst).const_mul c).add ((g1_ml2.comp_measurePreserving measurePreserving_snd).const_mul √q)

theorem Bsc_meas (c q : ℝ) : Measurable (Bsc c q) := by unfold Bsc; fun_prop

/-- The posterior mean for the law of `c G`. -/
theorem msc_tower (hq : 0 < q) {ψ : ℝ → ℝ} (mψ : Measurable ψ) (hψ : MemLp (fun p => ψ (Bsc c q p)) 2 (ν.prod g1)) :
    c * ∫ p, p.1 * ψ (Bsc c q p) ∂(ν.prod g1) = ∫ p, ((1 - q) * Bsc c q p + q * msc (ν.map fun x => c * x) q (Bsc c q p)) * ψ (Bsc c q p) ∂(ν.prod g1) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have mb := Bsc_meas hν c q
  have cm := msc_cont (M := ν.map fun x => c * x) hq
  have mT : MeasurePreserving (fun p : ℝ × ℝ => (c * p.1, p.2)) (ν.prod g1) ((ν.map fun x => c * x).prod g1) :=
    MeasurePreserving.prod (⟨by fun_prop, rfl⟩ : MeasurePreserving (fun x => c * x) ν (ν.map fun x => c * x)) (MeasurePreserving.id g1)
  have g2 : MemLp (fun p : ℝ × ℝ => c * p.1) 2 (ν.prod g1) := (hν.comp_measurePreserving measurePreserving_fst).const_mul c
  have b2 := Bsc_L2 hν c q
  have s2 := msc_L2 (M := ν.map fun x => c * x) hq mb b2
  have i1 : Integrable (fun p : ℝ × ℝ => c * p.1 * ψ (Bsc c q p)) (ν.prod g1) := g2.integrable_mul hψ
  have i2 : Integrable (fun p : ℝ × ℝ => ((1 - q) * Bsc c q p + q * msc (ν.map fun x => c * x) q (Bsc c q p)) * ψ (Bsc c q p)) (ν.prod g1) := ((b2.const_mul (1 - q)).add (s2.const_mul q)).integrable_mul hψ
  have cm' := cm.measurable
  have j1 := mpint mT (F := fun p : ℝ × ℝ => p.1 * ψ (p.1 + √q * p.2)) (by fun_prop)
  have j2 := mpint mT (F := fun p : ℝ × ℝ => ((1 - q) * (p.1 + √q * p.2) + q * msc (ν.map fun x => c * x) q (p.1 + √q * p.2)) * ψ (p.1 + √q * p.2)) (by fun_prop)
  have h := post_mean (M := ν.map fun x => c * x) hq mψ (j1.1.mpr i1) (j2.1.mpr i2)
  rw [← j1.2, ← j2.2] at h
  refine Eq.trans ?_ h
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)

/-- Integration by parts for the scalar model. -/
theorem msc_st (hq : 0 < q) : ∫ p, p.2 * msc M q (Bsc c q p) ∂(ν.prod g1) = √q * ∫ p, msd M q (Bsc c q p) ∂(ν.prod g1) := by
  have mb := Bsc_meas hν c q
  have b2 := Bsc_L2 hν c q
  have i1 : Integrable (fun p : ℝ × ℝ => p.2 * msc M q (Bsc c q p)) (ν.prod g1) := (g1_ml2.comp_measurePreserving measurePreserving_snd).integrable_mul (msc_L2 (M := M) hq mb b2)
  rw [integral_prod _ i1, integral_prod _ (msd_L1 (M := M) hq mb b2), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g => (msc_stein (M := M) hq (c * g) √q).2)

/-- **The main identity.** -/
theorem msc_main (hq : 0 < q) (hc : c ^ 2 + q = 1) :
    c * (∫ p, p.1 * msc (ν.map fun x => c * x) q (Bsc c q p) ∂(ν.prod g1) - c * ∫ p, msd (ν.map fun x => c * x) q (Bsc c q p) ∂(ν.prod g1)) = ∫ p, msc (ν.map fun x => c * x) q (Bsc c q p) ^ 2 ∂(ν.prod g1) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have mb := Bsc_meas hν c q
  have b2 := Bsc_L2 hν c q
  have cm := (msc_cont (M := ν.map fun x => c * x) hq).measurable
  have s2 := msc_L2 (M := ν.map fun x => c * x) hq mb b2
  have t := msc_tower hν (c := c) hq cm s2
  have s := msc_st (M := ν.map fun x => c * x) hν (c := c) hq
  have g2 : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν.prod g1) := hν.comp_measurePreserving measurePreserving_fst
  have z2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (ν.prod g1) := g1_ml2.comp_measurePreserving measurePreserving_snd
  set φ := msc (ν.map fun x => c * x) q
  have i1 : Integrable (fun p : ℝ × ℝ => p.1 * φ (Bsc c q p)) (ν.prod g1) := g2.integrable_mul s2
  have i2 : Integrable (fun p : ℝ × ℝ => p.2 * φ (Bsc c q p)) (ν.prod g1) := z2.integrable_mul s2
  have i3 : Integrable (fun p : ℝ × ℝ => φ (Bsc c q p) ^ 2) (ν.prod g1) := s2.integrable_sq
  have e : ∫ p, ((1 - q) * Bsc c q p + q * φ (Bsc c q p)) * φ (Bsc c q p) ∂(ν.prod g1) = (1 - q) * c * ∫ p, p.1 * φ (Bsc c q p) ∂(ν.prod g1) + (1 - q) * √q * ∫ p, p.2 * φ (Bsc c q p) ∂(ν.prod g1) + q * ∫ p, φ (Bsc c q p) ^ 2 ∂(ν.prod g1) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _),
      ← integral_add (f := fun p => (1 - q) * c * (p.1 * φ (Bsc c q p)) + (1 - q) * √q * (p.2 * φ (Bsc c q p))) ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Bsc]; ring
  rw [e, s] at t
  have sq := Real.mul_self_sqrt hq.le
  have c2 : 1 - q = c ^ 2 := by linarith
  rw [c2] at t
  set I := ∫ p, p.1 * φ (Bsc c q p) ∂(ν.prod g1)
  set J := ∫ p, msd (ν.map fun x => c * x) q (Bsc c q p) ∂(ν.prod g1)
  set K := ∫ p, φ (Bsc c q p) ^ 2 ∂(ν.prod g1)
  have t' : q * (c * I) = q * (c ^ 2 * J + K) := by
    have : c ^ 2 * √q * (√q * J) = c ^ 2 * (q * J) := by rw [mul_assoc, ← mul_assoc √q, sq]
    have h1 : q * (c * I) = c * I - c ^ 2 * (c * I) := by rw [show q = 1 - c ^ 2 by linarith]; ring
    rw [h1]; linarith
  have t2 := mul_left_cancel₀ hq.ne' t'
  linarith

/-- The mean of the score. -/
theorem msc_mean (hq : 0 < q) (hc : c ^ 2 + q = 1) : ∫ p, msc (ν.map fun x => c * x) q (Bsc c q p) ∂(ν.prod g1) = c * ∫ x, x ∂ν := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have mb := Bsc_meas hν c q
  have b2 := Bsc_L2 hν c q
  have s2 := msc_L2 (M := ν.map fun x => c * x) hq mb b2
  have t := msc_tower hν (c := c) hq (ψ := fun _ => 1) measurable_const (memLp_const 1)
  have g2 : MemLp (fun p : ℝ × ℝ => p.1) 2 (ν.prod g1) := hν.comp_measurePreserving measurePreserving_fst
  have z2 : MemLp (fun p : ℝ × ℝ => p.2) 2 (ν.prod g1) := g1_ml2.comp_measurePreserving measurePreserving_snd
  simp only [mul_one] at t
  have b1 := b2.integrable one_le_two
  have f1 : ∫ p : ℝ × ℝ, p.1 ∂(ν.prod g1) = ∫ x, x ∂ν := (mpint (measurePreserving_fst (μ := ν) (ν := g1)) measurable_id).2
  have f2 : ∫ p : ℝ × ℝ, p.2 ∂(ν.prod g1) = ∫ x, x ∂g1 := (mpint (measurePreserving_snd (μ := ν) (ν := g1)) measurable_id).2
  have m1 : ∫ p, Bsc c q p ∂(ν.prod g1) = c * ∫ x, x ∂ν := by
    unfold Bsc
    rw [integral_add ((g2.integrable one_le_two).const_mul c) ((z2.integrable one_le_two).const_mul √q), integral_const_mul, integral_const_mul, f1, f2, g1_lin]; ring
  rw [integral_add (b1.const_mul _) ((s2.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, m1, f1] at t
  have c2 : 1 - q = c ^ 2 := by linarith
  refine mul_left_cancel₀ hq.ne' ?_
  linarith
end
end Full
