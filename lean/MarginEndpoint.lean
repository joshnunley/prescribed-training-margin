import MarginCone

open Filter Real
open scoped Topology
noncomputable section
namespace TrainingMargin.Endpoint

/-- ε is the margin relaxation and h the nonnegative shift of the right root.
    The remainder is divided by ε+h², so no prior estimate h=O(√ε) is needed. -/
theorem displacement {ε h : ℕ → ℝ} {A B : ℝ}
    (he : ∀ n, 0 < ε n) (hh : ∀ n, 0 ≤ h n) (hb : 0 < B)
    (taylor : Tendsto (fun n => (B*h n^2/2-A*ε n)/(ε n+h n^2)) atTop (𝓝 0)) :
    Tendsto (fun n => h n/√(ε n)) atTop (𝓝 (√(2*A/B))) := by
  let r n := (B*h n^2/2-A*ε n)/(ε n+h n^2)
  have hr : Tendsto r atTop (𝓝 0) := taylor
  have hpos : 0 < B/2 := by positivity
  have ht := (tendsto_const_nhds (x := A) |>.add hr).div
    (tendsto_const_nhds (x := B/2) |>.sub hr) (by linarith)
  rw [add_zero,sub_zero,show A/(B/2)=2*A/B by ring] at ht
  apply ht.sqrt.congr'
  filter_upwards [hr.eventually (gt_mem_nhds hpos)] with n hn
  have hp := he n
  have dp : 0 < ε n + h n ^ 2 := by positivity
  have d : 0 < B/2 - r n := sub_pos.mpr hn
  have e : (A+r n)/(B/2-r n) = h n ^ 2 / ε n := by
    rw [div_eq_div_iff d.ne' hp.ne']
    have q : r n * (ε n + h n^2) = B*h n^2/2-A*ε n := div_mul_cancel₀ _ dp.ne'
    linarith only [q]
  change √((A+r n)/(B/2-r n)) = _
  rw [e,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hh n)]

theorem risk {ε h gain : ℕ → ℝ} {A B D : ℝ}
    (he : ∀ n, 0 < ε n) (hh : ∀ n, 0 < h n) (hb : 0 < B)
    (taylor : Tendsto (fun n => (B*h n^2/2-A*ε n)/(ε n+h n^2)) atTop (𝓝 0))
    (slope : Tendsto (fun n => gain n / h n) atTop (𝓝 D)) :
    Tendsto (fun n => gain n/√(ε n)) atTop (𝓝 (D*√(2*A/B))) := by
  apply (slope.mul (displacement he (fun n => (hh n).le) hb taylor)).congr'
  filter_upwards with n
  exact div_mul_div_cancel₀ (hh n).ne'

end TrainingMargin.Endpoint

#print axioms TrainingMargin.Endpoint.displacement
#print axioms TrainingMargin.Endpoint.risk
