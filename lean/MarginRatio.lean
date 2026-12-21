import MarginCone

open Set Real
noncomputable section
namespace TrainingMargin.Information

def slope (q : ℝ) := (q + log (1 - q)) / 2

theorem falling : StrictAntiOn slope (Ico 0 1) := by
  intro x hx y hy h
  have X : 0 < 1-x := sub_pos.mpr hx.2
  have Y : 0 < 1-y := sub_pos.mpr hy.2
  have ne : (1-y)/(1-x) ≠ 1 := ne_of_lt ((div_lt_one X).mpr (by linarith))
  have A := log_lt_sub_one_of_pos (div_pos Y X) ne
  rw [log_div Y.ne' X.ne'] at A
  have B : (1-y)/(1-x) ≤ 1+x-y := (div_le_iff₀ X).mpr (by
    nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr h.le)])
  unfold slope
  linarith

def optimal (Ψ : ℝ → ℝ) (r q : ℝ) : Prop :=
  q ∈ Ico (0 : ℝ) 1 ∧ ∀ x ∈ Ico (0 : ℝ) 1, Ψ x + r*slope x ≤ Ψ q + r*slope q

theorem ordered {Ψ : ℝ → ℝ} {r s p q : ℝ}
    (hr : r < s) (hp : optimal Ψ r p) (hq : optimal Ψ s q) : q ≤ p := by
  by_contra! h
  have diff := falling hp.1 hq.1 h
  linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr diff), hp.2 q hq.1, hq.2 p hp.1]

/-- r denotes d/n in the limit. No differentiability of Ψ is required. -/
theorem exceptional (Ψ : ℝ → ℝ) :
    {r | ∃ p q, optimal Ψ r p ∧ optimal Ψ r q ∧ p < q}.Countable := by
  let band (r : ℝ) := {z | ∃ p q, optimal Ψ r p ∧ optimal Ψ r q ∧ z ∈ Ioo p q}
  apply Set.PairwiseDisjoint.countable_of_isOpen (s := band)
  · intro r _ s _ h
    apply Set.disjoint_left.mpr
    rintro z ⟨p,q,hp,hq,hz⟩ ⟨a,b,ha,hb,hy⟩
    rcases lt_or_gt_of_ne h with h|h
    · exact (ordered h hp hb).not_gt (hz.1.trans hy.2)
    · exact (ordered h ha hq).not_gt (hy.1.trans hz.2)
  · intro r _
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨p,q,hp,hq,hz⟩
    exact ⟨Ioo p q,fun _ hy => ⟨p,q,hp,hq,hy⟩,isOpen_Ioo,hz⟩
  · rintro r ⟨p,q,hp,hq,h⟩
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr h
    exact ⟨z,p,q,hp,hq,hz⟩

theorem stationary {p a r : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : a/(2*p) + r/2*(1-1/(1-p)) = 0) : a = r*p^2/(1-p) := by
  have : 0 < 1-p := sub_pos.mpr hq
  field_simp at h ⊢
  linarith only [h]

/-- The elementary bound used after evaluating the scalar side channel. -/
theorem lower_flow {S q s : ℝ} (hs : 0 ≤ S) (hq : q < 1) :
    (q + log (1-q) + s*q)/2 ≤ (S - log (1+S))/2 - q*(S-s)/2 := by
  have x : 0 < 1-q := sub_pos.mpr hq
  have y : 0 < 1+S := by positivity
  have a := log_le_sub_one_of_pos (mul_pos x y)
  rw [log_mul x.ne' y.ne'] at a
  linarith only [a]

end TrainingMargin.Information

#print axioms TrainingMargin.Information.falling
#print axioms TrainingMargin.Information.ordered
#print axioms TrainingMargin.Information.exceptional
#print axioms TrainingMargin.Information.stationary
#print axioms TrainingMargin.Information.lower_flow
