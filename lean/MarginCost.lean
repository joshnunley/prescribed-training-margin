import MarginCone

open MeasureTheory Filter
noncomputable section
namespace TrainingMargin.Cost
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F H D : Ω → ℝ} {l : ℝ}

/-- H is the random hurdle bκ(t) - N'. -/
structure Allowed (μ : Measure Ω) (F H D : Ω → ℝ) : Prop where
  square : MemLp D 2 μ
  lower : H ≤ᵐ[μ] D
  orth : ∫ x, F x * D x ∂μ = 0

def clipped (H F : Ω → ℝ) (l : ℝ) (x : Ω) := max (H x) (l * F x)

private theorem prod {A B : Ω → ℝ} (a : MemLp A 2 μ) (b : MemLp B 2 μ) :
    Integrable (fun x => A x * B x) μ := a.integrable_mul b

private theorem square {A : Ω → ℝ} (a : MemLp A 2 μ) :
    Integrable (fun x => A x ^ 2) μ := by
  simpa only [sq] using prod a a

theorem necessary (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : 0 ≤ᵐ[μ] F)
    (d : Allowed μ F H D) : ∫ x, F x * H x ∂μ ≤ 0 := by
  rw [← d.orth]
  apply integral_mono_ae (prod f h) (prod f d.square)
  filter_upwards [pos,d.lower] with x hx hd
  exact mul_le_mul_of_nonneg_left hd hx

theorem boundary (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x)
    (eq : ∫ x, F x * H x ∂μ = 0) (d : Allowed μ F H D) : D =ᵐ[μ] H := by
  have z : (fun x => F x * D x - F x * H x) =ᵐ[μ] 0 := by
    have nn : 0 ≤ᵐ[μ] (fun x => F x * D x - F x * H x) := by
      filter_upwards [pos,d.lower] with x hx hd
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hd hx.le)
    apply (integral_eq_zero_iff_of_nonneg_ae nn ((prod f d.square).sub (prod f h))).mp
    rw [integral_sub (prod f d.square) (prod f h),d.orth,eq,sub_zero]
  filter_upwards [z,pos] with x hx hp
  exact mul_left_cancel₀ hp.ne' (sub_eq_zero.mp hx)

theorem root (f : MemLp F 2 μ) (h : MemLp H 2 μ)
    (eq : ∫ x, F x * clipped H F l x ∂μ = 0) : Allowed μ F H (clipped H F l) :=
  ⟨h.sup (f.const_mul l),Eventually.of_forall fun _ => le_max_left _ _,eq⟩

private theorem local_gap (b u d : ℝ) (hd : b ≤ d) :
    max b u ^ 2 + (d - max b u) ^ 2 ≤ d ^ 2 - 2 * u * (d - max b u) := by
  rcases le_total b u with hb|hb
  · rw [max_eq_right hb]
    exact le_of_eq (by ring)
  · rw [max_eq_left hb]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]

theorem root_gap (f : MemLp F 2 μ) (h : MemLp H 2 μ)
    (eq : ∫ x, F x * clipped H F l x ∂μ = 0) (d : Allowed μ F H D) :
    (∫ x, clipped H F l x ^ 2 ∂μ) + (∫ x, (D x - clipped H F l x) ^ 2 ∂μ) ≤
      ∫ x, D x ^ 2 ∂μ := by
  have r := (root f h eq).square
  have hd : MemLp (fun x => D x - clipped H F l x) 2 μ := d.square.sub r
  have dz : ∫ x, F x * (D x - clipped H F l x) ∂μ = 0 := by
    simp only [mul_sub,integral_sub (prod f d.square) (prod f r),d.orth,eq,sub_zero]
  rw [← integral_add (square r) (square hd)]
  have hi := (prod f hd).const_mul (2*l)
  refine le_trans (b := ∫ x, D x ^ 2 - 2*l*(F x*(D x - clipped H F l x)) ∂μ) ?_ ?_
  · apply integral_mono_ae ((square r).add (square hd)) ((square d.square).sub hi)
    filter_upwards [d.lower] with x hx
    change clipped H F l x ^ 2 + (D x - clipped H F l x) ^ 2 ≤ D x ^ 2 - 2*l*(F x*(D x - clipped H F l x))
    rw [← mul_assoc, mul_assoc 2 l]
    exact local_gap _ (l*F x) _ hx
  · rw [integral_sub (square d.square) hi,integral_const_mul,dz,mul_zero,sub_zero]

end TrainingMargin.Cost

#print axioms TrainingMargin.Cost.necessary
#print axioms TrainingMargin.Cost.boundary
#print axioms TrainingMargin.Cost.root
#print axioms TrainingMargin.Cost.root_gap
