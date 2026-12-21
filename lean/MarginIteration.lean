import MarginCone

open Filter Set
open scoped Topology
noncomputable section
namespace TrainingMargin.Iteration

def step (I : ℝ → ℝ) (r s : ℝ) := I s / (I s + r)

variable {I : ℝ → ℝ} {s t p r : ℝ}

/-- The logistic score's differential inequality makes (1-s) I(s) antitone. -/
theorem logistic (reg : ∀ x ∈ Ioo (0:ℝ) 1, ∃ b, HasDerivAt I b x ∧
    (1-x)*b ≤ I x) : AntitoneOn (fun x => (1-x)*I x) (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro x hx
    obtain ⟨b,h,_⟩ := reg x hx
    exact ((continuousAt_const.sub continuousAt_id).mul h.continuousAt).continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    obtain ⟨b,h,_⟩ := reg x hx
    exact (((hasDerivAt_id' x).const_sub 1).mul h).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    obtain ⟨b,h,hb⟩ := reg x hx
    have he : HasDerivAt (fun x => (1-x)*I x) (-1*I x+(1-x)*b) x :=
      ((hasDerivAt_id' x).const_sub 1).mul h
    rw [he.deriv]
    linarith only [hb]

/-- For probit, threshold and independent flips, U is the positive
    Gaussian average including the constant factor 4 α² ρ. -/
theorem threshold {ρ : ℝ} {U : ℝ → ℝ} (hρ' : ρ ≤ 1)
    (rep : ∀ x ∈ Ioo (0:ℝ) 1, I x = U x / (1-ρ*x))
    (pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ U x)
    (mono : AntitoneOn U (Ioo 0 1)) :
    AntitoneOn (fun x => (1-x)*I x) (Ioo 0 1) := by
  intro x hx y hy h
  have dx : 0 < 1-ρ*x := sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left hx.1.le hρ') hx.2)
  have dy : 0 < 1-ρ*y := sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left hy.1.le hρ') hy.2)
  dsimp only
  rw [rep x hx,rep y hy,← mul_div_assoc,← mul_div_assoc]
  apply le_trans (b := (1-y)*U x/(1-ρ*y))
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mono hx hy h) (sub_nonneg.mpr hy.2.le)) dy.le
  · rw [div_le_div_iff₀ dy dx]
    linarith only [mul_nonneg (pos x hx) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hρ'))]

theorem easy (hr : 0 < r) (hp : p ∈ Ioo (0:ℝ) 1)
    (positive : ∀ x ∈ Ico (0:ℝ) 1, 0 < I x)
    (mono : AntitoneOn (fun x => (1-x)*I x) (Ioo 0 1))
    (fixed : (1-p)*I p = r*p) :
    (∀ x ∈ Ico (0:ℝ) p, x < step I r x) ∧
    (∀ x ∈ Ioo p 1, step I r x < x) := by
  constructor
  · rintro x ⟨hx,h⟩
    have px := positive x ⟨hx,h.trans hp.2⟩
    rw [step,lt_div_iff₀ (by positivity)]
    rcases hx.eq_or_lt with e|l
    · subst x; rw [zero_mul]; exact px
    · have z : (1-p)*I p ≤ (1-x)*I x := mono ⟨l,h.trans hp.2⟩ hp h.le
      linarith only [z,fixed,mul_lt_mul_of_pos_left h hr]
  · rintro x ⟨hx,h⟩
    have px := positive x ⟨(hp.1.trans hx).le,h⟩
    rw [step,div_lt_iff₀ (by positivity)]
    have z : (1-x)*I x ≤ (1-p)*I p := mono hp ⟨hp.1.trans hx,h⟩ hx.le
    linarith only [z,fixed,mul_lt_mul_of_pos_left hx hr]

theorem converge {T : ℝ → ℝ} {x : ℕ → ℝ} (hp : 0 ≤ p)
    (ct : ContinuousOn T (Icc 0 p)) (mo : MonotoneOn T (Icc 0 p))
    (fx : T p = p) (lt : ∀ y ∈ Ico 0 p, y < T y)
    (x0 : x 0 = 0) (rec : ∀ n, x (n+1) = T (x n)) :
    Tendsto x atTop (𝓝 p) := by
  have inc (y) (hy : y ∈ Icc (0:ℝ) p) : y ≤ T y := by
    rcases hy.2.eq_or_lt with h|h
    · rw [h,fx]
    · exact (lt y ⟨hy.1,h⟩).le
  have mem (n) : x n ∈ Icc (0:ℝ) p := by
    induction n with
    | zero => rw [x0]; exact ⟨le_rfl,hp⟩
    | succ n ih =>
      rw [rec]
      exact ⟨ih.1.trans (inc _ ih), (mo ih ⟨hp,le_rfl⟩ ih.2).trans fx.le⟩
  have hx : Monotone x := monotone_nat_of_le_succ fun n => by rw [rec]; exact inc _ (mem n)
  have h := tendsto_atTop_ciSup hx ⟨p,by rintro _ ⟨n,rfl⟩; exact (mem n).2⟩
  have m := isClosed_Icc.mem_of_tendsto h (Eventually.of_forall mem)
  have a := (ct _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall mem⟩)
  have b : Tendsto (T ∘ x) atTop (𝓝 (⨆ n,x n)) :=
    (h.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall rec)
  have eq := tendsto_nhds_unique b a
  rcases m.2.eq_or_lt with e|e
  · rwa [← e]
  · exact False.elim ((lt _ ⟨m.1,e⟩).ne eq)

end TrainingMargin.Iteration

#print axioms TrainingMargin.Iteration.logistic
#print axioms TrainingMargin.Iteration.threshold
#print axioms TrainingMargin.Iteration.easy
#print axioms TrainingMargin.Iteration.converge
