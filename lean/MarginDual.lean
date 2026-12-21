import MarginCost

open MeasureTheory Filter
noncomputable section
namespace TrainingMargin.Cost

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F H D : Ω → ℝ} {l : ℝ}

def dualValue (μ : Measure Ω) (H F : Ω → ℝ) (l : ℝ) :=
  (∫ x, max 0 (H x - l*F x) ^ 2 ∂μ) - l^2 * ∫ x, F x ^ 2 ∂μ

private theorem identity (f : MemLp F 2 μ) (d : Allowed μ F H D) (l : ℝ) :
    (∫ x, (D x - l*F x)^2 ∂μ) = (∫ x, D x ^ 2 ∂μ) + l^2 * ∫ x, F x ^ 2 ∂μ := by
  have a : Integrable (fun x => F x * D x) μ := f.integrable_mul d.square
  have b : Integrable (fun x => D x ^ 2) μ := by
    simp only [sq]; exact d.square.integrable_mul d.square
  have c : Integrable (fun x => F x ^ 2) μ := by
    simp only [sq]; exact f.integrable_mul f
  have e (x) : (D x - l*F x)^2 = D x^2 - 2*l*(F x * D x) + l^2 * F x^2 := by ring
  simp_rw [e]
  have z : Integrable (fun x => D x^2-2*l*(F x*D x)) μ := b.sub (a.const_mul (2*l))
  rw [integral_add z (c.const_mul (l^2)),
    integral_sub b (a.const_mul _),integral_const_mul,integral_const_mul,d.orth,mul_zero,sub_zero]

theorem lower (f : MemLp F 2 μ) (h : MemLp H 2 μ) (d : Allowed μ F H D) (l : ℝ) :
    dualValue μ H F l ≤ ∫ x, D x ^ 2 ∂μ := by
  rw [dualValue,sub_le_iff_le_add, ← identity f d]
  have u : MemLp (fun _ : Ω => (0:ℝ)) 2 μ := MemLp.zero
  have a : MemLp (fun x => max 0 (H x - l*F x)) 2 μ :=
    u.sup (h.sub (f.const_mul l))
  have b : MemLp (fun x => D x - l*F x) 2 μ := d.square.sub (f.const_mul l)
  apply integral_mono_ae (by simp only [sq]; exact a.integrable_mul a)
    (by simp only [sq]; exact b.integrable_mul b)
  filter_upwards [d.lower] with x hx
  rcases le_total 0 (H x-l*F x) with e|e
  · rw [max_eq_right e]
    exact pow_le_pow_left₀ e (by linarith only [hx]) _
  · rw [max_eq_left e]
    simpa using sq_nonneg (D x-l*F x)

theorem attained (f : MemLp F 2 μ) (h : MemLp H 2 μ)
    (eq : ∫ x, F x * clipped H F l x ∂μ = 0) :
    dualValue μ H F l = (∫ x, clipped H F l x ^ 2 ∂μ) ∧
      ∀ t, dualValue μ H F t ≤ dualValue μ H F l := by
  have d := root f h eq
  have e : dualValue μ H F l = (∫ x, clipped H F l x ^ 2 ∂μ) := by
    rw [dualValue,sub_eq_iff_eq_add, ← identity f d]
    apply integral_congr_ae
    filter_upwards with x
    unfold clipped
    rcases le_total (H x) (l*F x) with r|r
    · rw [max_eq_right r,sub_self,max_eq_left (sub_nonpos.mpr r)]
    · rw [max_eq_left r,max_eq_right (sub_nonneg.mpr r)]
  exact ⟨e,fun t => (lower f h d t).trans_eq e.symm⟩

end TrainingMargin.Cost

#print axioms TrainingMargin.Cost.lower
#print axioms TrainingMargin.Cost.attained
