import MarginCone

open scoped RealInnerProductSpace
noncomputable section
namespace TrainingMargin.Adaptive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- w is a convolved density, h the convolved empirical law, b the
    minimizing component of the linearization and p any competing mixture. -/
theorem linearization {w h b p : E} {C t : ℝ}
    (ht : 0 ≤ t) (hb : ‖b-w‖^2 ≤ C) (best : ⟪w-h,b⟫ ≤ ⟪w-h,p⟫) :
    ‖w+t • (b-w)-h‖^2 - ‖p-h‖^2 ≤
      (1-t)*(‖w-h‖^2 - ‖p-h‖^2) + C*t^2 := by
  have b1 : ⟪w-h,b-w⟫ ≤ ⟪w-h,p-w⟫ := by
    rw [inner_sub_right,inner_sub_right]
    linarith only [best]
  have e : p-h = (w-h)+(p-w) := by abel
  have r := congrArg (fun v => ‖v‖^2) e
  rw [norm_add_sq_real] at r
  rw [show w + t • (b-w) - h = (w-h)+t • (b-w) by abel,
    norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left b1 ht, mul_le_mul_of_nonneg_left hb (sq_nonneg t),
    mul_nonneg ht (sq_nonneg ‖p-w‖),congrArg (fun x => t*x) r]

theorem fit_rate (g : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (step : ∀ j : ℕ, g (j+1) ≤ (1-2/((j:ℝ)+2))*g j + C*(2/((j:ℝ)+2))^2)
    (n : ℕ) : g (n+1) ≤ 4*C/((n:ℝ)+3) := by
  induction n with
  | zero =>
    have h := step 0
    norm_num at h ⊢
    linarith
  | succ n ih =>
    have h := step (n+1)
    push_cast at h ⊢
    have k : 0 ≤ 1-2/((n:ℝ)+1+2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih k) _).trans ?_)
    rw [show (n:ℝ)+1+2 = (n:ℝ)+3 by ring]
    field_simp
    linarith only [hc]

theorem selection {ι : Type*} {trueError observed : ι → ℝ} {i : ι} {ε : ℝ}
    (uniform : ∀ j, |observed j - trueError j| ≤ ε)
    (best : ∀ j, observed i ≤ observed j) (j : ι) :
    trueError i ≤ trueError j + 2*ε := by
  linarith only [(abs_le.mp (uniform i)).1,best j,(abs_le.mp (uniform j)).2]

omit [InnerProductSpace ℝ E] in
/-- Only a geometric bound on accepted residuals and a per-step movement
    estimate enter the path estimate. It holds for an arbitrary horizon. -/
theorem path {w : ℕ → E} {r : ℕ → ℝ} {C ρ : ℝ} (hc : 0 ≤ C)
    (hq : ρ < 1) (nn : ∀ n, 0 ≤ r n)
    (moves : ∀ n, ‖w (n+1) - w n‖ ≤ C*r n)
    (contract : ∀ n, r (n+1) ≤ ρ*r n) (n : ℕ) :
    ‖w n - w 0‖ ≤ C*r 0/(1-ρ) := by
  have h (i) : (1-ρ)*‖w i - w 0‖ + C*r i ≤ C*r 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have d := (norm_sub_le_norm_sub_add_norm_sub (w (i+1)) (w i) (w 0)).trans
        (add_le_add_left (moves i) _)
      linarith only [ih,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hq.le),
        mul_le_mul_of_nonneg_left (contract i) hc]
  rw [le_div_iff₀ (sub_pos.mpr hq)]
  linarith only [h n,mul_nonneg hc (nn n)]

end TrainingMargin.Adaptive

#print axioms TrainingMargin.Adaptive.linearization
#print axioms TrainingMargin.Adaptive.fit_rate
#print axioms TrainingMargin.Adaptive.selection
#print axioms TrainingMargin.Adaptive.path
