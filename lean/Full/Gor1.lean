import Full.Score
import Mathlib.Analysis.SpecialFunctions.Sigmoid
/-! **Gaussian comparison for minima of maxima**, first part: the smooth test function and integration by parts in one coordinate. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
namespace Gor

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Smooth version of the indicator of `x ≤ 0`. -/
def sf (β x : ℝ) : ℝ := Real.sigmoid (-β * x)
/-- Smooth version of the event that all values of the list `i` are negative. -/
def U (β : ℝ) (z : I → J → ℝ) (i : I) : ℝ := ∏ j, sf β (z i j)
/-- Smooth version of the event that every list of `T` has a positive value. -/
def Q (β : ℝ) (T : Finset I) (z : I → J → ℝ) : ℝ := ∏ i ∈ T, (1 - U β z i)
/-- First derivatives. -/
def f1 (β : ℝ) (p : I × J) (z : I → J → ℝ) : ℝ := β * (Q β (Finset.univ.erase p.1) z * (U β z p.1 * (1 - sf β (z p.1 p.2))))
/-- Second derivatives. -/
def f2 (β : ℝ) (p q : I × J) (z : I → J → ℝ) : ℝ :=
  if q.1 = p.1 then β * (Q β (Finset.univ.erase p.1) z * (-β * U β z p.1 * (1 - sf β (z p.1 q.2)) * (1 - sf β (z p.1 p.2)) + if q.2 = p.2 then β * U β z p.1 * (sf β (z p.1 p.2) * (1 - sf β (z p.1 p.2))) else 0))
  else β * (β * (Q β ((Finset.univ.erase p.1).erase q.1) z * (U β z q.1 * (1 - sf β (z q.1 q.2)))) * (U β z p.1 * (1 - sf β (z p.1 p.2))))

theorem sf_0 (β x : ℝ) : 0 ≤ sf β x := Real.sigmoid_nonneg _
theorem sf_1 (β x : ℝ) : sf β x ≤ 1 := Real.sigmoid_le_one _
theorem U_0 (β : ℝ) (z : I → J → ℝ) (i : I) : 0 ≤ U β z i := Finset.prod_nonneg fun _ _ => sf_0 _ _
theorem U_1 (β : ℝ) (z : I → J → ℝ) (i : I) : U β z i ≤ 1 := Finset.prod_le_one (fun _ _ => sf_0 _ _) fun _ _ => sf_1 _ _
theorem Q_0 (β : ℝ) (T : Finset I) (z : I → J → ℝ) : 0 ≤ Q β T z := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (U_1 β z i)
theorem Q_1 (β : ℝ) (T : Finset I) (z : I → J → ℝ) : Q β T z ≤ 1 := Finset.prod_le_one (fun i _ => sub_nonneg.mpr (U_1 β z i)) fun i _ => by linarith [U_0 β z i]

theorem sf_deriv (β : ℝ) {x : ℝ → ℝ} {x' s : ℝ} (h : HasDerivAt x x' s) : HasDerivAt (fun s => sf β (x s)) (-β * (sf β (x s) * (1 - sf β (x s))) * x') s := by
  have := (Real.hasDerivAt_sigmoid (-β * x s)).comp s (h.const_mul (-β))
  refine this.congr_deriv ?_
  simp only [sf]; ring

theorem U_deriv (β : ℝ) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ} (h : ∀ i j, HasDerivAt (fun s => z s i j) (z' i j) s) (i : I) :
    HasDerivAt (fun s => U β (z s) i) (-β * U β (z s) i * ∑ j, (1 - sf β (z s i j)) * z' i j) s := by
  have := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset J)) fun j _ => sf_deriv β (h i j)
  refine this.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [U, ← Finset.mul_prod_erase Finset.univ (fun j => sf β (z s i j)) (Finset.mem_univ j), smul_eq_mul]; ring

theorem Q_deriv (β : ℝ) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ} (h : ∀ i j, HasDerivAt (fun s => z s i j) (z' i j) s) (T : Finset I) :
    HasDerivAt (fun s => Q β T (z s)) (∑ i ∈ T, β * (Q β (T.erase i) (z s) * U β (z s) i) * ∑ j, (1 - sf β (z s i j)) * z' i j) s := by
  have := HasDerivAt.fun_finsetProd (u := T) fun i _ => (U_deriv β h i).const_sub 1
  refine this.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_eq_mul, Q]; ring

/-- First derivative of the test function along a curve. -/
theorem Q_d1 (β : ℝ) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ} (h : ∀ i j, HasDerivAt (fun s => z s i j) (z' i j) s) :
    HasDerivAt (fun s => Q β Finset.univ (z s)) (∑ p : I × J, f1 β p (z s) * z' p.1 p.2) s := by
  refine (Q_deriv β h Finset.univ).congr_deriv ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [f1]; ring

/-- Second derivatives of the test function along a curve. -/
theorem f1_d (β : ℝ) {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ} (h : ∀ i j, HasDerivAt (fun s => z s i j) (z' i j) s) (p : I × J) :
    HasDerivAt (fun s => f1 β p (z s)) (∑ q : I × J, f2 β p q (z s) * z' q.1 q.2) s := by
  have a := (((Q_deriv β h (Finset.univ.erase p.1)).mul ((U_deriv β h p.1).mul ((sf_deriv β (h p.1 p.2)).const_sub 1))).const_mul β)
  refine a.congr_deriv ?_
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1)]
  have e1 : ∑ j, f2 β p (p.1, j) (z s) * z' p.1 j = β * (Q β (Finset.univ.erase p.1) (z s) * (-β * U β (z s) p.1 * (1 - sf β (z s p.1 p.2)) * ∑ j, (1 - sf β (z s p.1 j)) * z' p.1 j)) +
      β * (Q β (Finset.univ.erase p.1) (z s) * (β * U β (z s) p.1 * (sf β (z s p.1 p.2) * (1 - sf β (z s p.1 p.2))))) * z' p.1 p.2 := by
    have (j : J) : f2 β p (p.1, j) (z s) * z' p.1 j = β * (Q β (Finset.univ.erase p.1) (z s) * (-β * U β (z s) p.1 * (1 - sf β (z s p.1 p.2)) * ((1 - sf β (z s p.1 j)) * z' p.1 j))) +
        if j = p.2 then β * (Q β (Finset.univ.erase p.1) (z s) * (β * U β (z s) p.1 * (sf β (z s p.1 p.2) * (1 - sf β (z s p.1 p.2))))) * z' p.1 j else 0 := by
      rw [f2, if_pos rfl]
      by_cases c : j = p.2
      · rw [if_pos c, if_pos c]; ring
      · rw [if_neg c, if_neg c]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [← Finset.mul_sum]
  have e2 : ∑ i ∈ Finset.univ.erase p.1, ∑ j, f2 β p (i, j) (z s) * z' i j = β * ((∑ i ∈ Finset.univ.erase p.1, β * (Q β ((Finset.univ.erase p.1).erase i) (z s) * U β (z s) i) * ∑ j, (1 - sf β (z s i j)) * z' i j) *
      (U β (z s) p.1 * (1 - sf β (z s p.1 p.2)))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [f2, if_neg (Finset.ne_of_mem_erase hi)]; ring
  rw [e1, e2]
  simp only [Pi.mul_apply]
  ring

theorem f1_bd {β : ℝ} (hβ : 0 ≤ β) (p : I × J) (z : I → J → ℝ) : |f1 β p z| ≤ β := by
  have a := Q_0 β (Finset.univ.erase p.1) z
  have b := Q_1 β (Finset.univ.erase p.1) z
  have c := U_0 β z p.1
  have d := U_1 β z p.1
  have e := sf_0 β (z p.1 p.2)
  have e' := sf_1 β (z p.1 p.2)
  have g : U β z p.1 * (1 - sf β (z p.1 p.2)) ≤ 1 := mul_le_one₀ d (by linarith) (by linarith)
  have g0 : 0 ≤ U β z p.1 * (1 - sf β (z p.1 p.2)) := mul_nonneg c (by linarith)
  rw [f1, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hβ (mul_le_one₀ b g0 g)

theorem f2_nn {β : ℝ} (hβ : 0 ≤ β) {p q : I × J} (hpq : q.1 ≠ p.1) (z : I → J → ℝ) : 0 ≤ f2 β p q z := by
  rw [f2, if_neg hpq]
  have a := Q_0 β ((Finset.univ.erase p.1).erase q.1) z
  have c := U_0 β z p.1
  have d := U_0 β z q.1
  have e : 0 ≤ 1 - sf β (z p.1 p.2) := sub_nonneg.mpr (sf_1 _ _)
  have e' : 0 ≤ 1 - sf β (z q.1 q.2) := sub_nonneg.mpr (sf_1 _ _)
  positivity

theorem f2_bd (β : ℝ) (p q : I × J) (z : I → J → ℝ) : |f2 β p q z| ≤ 2 * β ^ 2 := by
  have m {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
  have s1 (x : ℝ) : |sf β x| ≤ 1 := abs_le.mpr ⟨by linarith [sf_0 β x], sf_1 _ _⟩
  have s2 (x : ℝ) : |1 - sf β x| ≤ 1 := abs_le.mpr ⟨by linarith [sf_1 β x], by linarith [sf_0 β x]⟩
  have u (i : I) : |U β z i| ≤ 1 := abs_le.mpr ⟨by linarith [U_0 β z i], U_1 _ _ _⟩
  have qq (T : Finset I) : |Q β T z| ≤ 1 := abs_le.mpr ⟨by linarith [Q_0 β T z], Q_1 _ _ _⟩
  unfold f2
  split_ifs with c1 c2
  · have e : β * (Q β (Finset.univ.erase p.1) z * (-β * U β z p.1 * (1 - sf β (z p.1 q.2)) * (1 - sf β (z p.1 p.2)) + β * U β z p.1 * (sf β (z p.1 p.2) * (1 - sf β (z p.1 p.2))))) =
        β ^ 2 * (Q β (Finset.univ.erase p.1) z * (U β z p.1 * (sf β (z p.1 p.2) * (1 - sf β (z p.1 p.2)))) - Q β (Finset.univ.erase p.1) z * (U β z p.1 * ((1 - sf β (z p.1 q.2)) * (1 - sf β (z p.1 p.2))))) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sq_nonneg β)
    linarith [m (qq (Finset.univ.erase p.1)) (m (u p.1) (m (s1 (z p.1 p.2)) (s2 (z p.1 p.2)))), m (qq (Finset.univ.erase p.1)) (m (u p.1) (m (s2 (z p.1 q.2)) (s2 (z p.1 p.2))))]
  · have e : β * (Q β (Finset.univ.erase p.1) z * (-β * U β z p.1 * (1 - sf β (z p.1 q.2)) * (1 - sf β (z p.1 p.2)) + 0)) = -(β ^ 2 * (Q β (Finset.univ.erase p.1) z * (U β z p.1 * ((1 - sf β (z p.1 q.2)) * (1 - sf β (z p.1 p.2)))))) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((m (qq _) (m (u _) (m (s2 _) (s2 _)))).trans one_le_two) (sq_nonneg β)
  · have e : β * (β * (Q β ((Finset.univ.erase p.1).erase q.1) z * (U β z q.1 * (1 - sf β (z q.1 q.2)))) * (U β z p.1 * (1 - sf β (z p.1 p.2)))) =
        β ^ 2 * (Q β ((Finset.univ.erase p.1).erase q.1) z * ((U β z q.1 * (1 - sf β (z q.1 q.2))) * (U β z p.1 * (1 - sf β (z p.1 p.2))))) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((m (qq _) (m (m (u _) (s2 _)) (m (u _) (s2 _)))).trans one_le_two) (sq_nonneg β)

section meas
variable {Ω : Type} [MeasurableSpace Ω] {z : Ω → I → J → ℝ}
theorem sf_meas (β : ℝ) {x : Ω → ℝ} (h : Measurable x) : Measurable fun ω => sf β (x ω) := (continuous_iff_continuousAt.mpr fun x => (Real.hasDerivAt_sigmoid x).continuousAt).measurable.comp (h.const_mul _)
theorem U_meas (β : ℝ) (h : ∀ i j, Measurable fun ω => z ω i j) (i : I) : Measurable fun ω => U β (z ω) i := Finset.measurable_fun_prod _ fun j _ => sf_meas β (h i j)
theorem Q_meas (β : ℝ) (h : ∀ i j, Measurable fun ω => z ω i j) (T : Finset I) : Measurable fun ω => Q β T (z ω) := Finset.measurable_fun_prod _ fun i _ => (U_meas β h i).const_sub 1
theorem f1_meas (β : ℝ) (h : ∀ i j, Measurable fun ω => z ω i j) (p : I × J) : Measurable fun ω => f1 β p (z ω) :=
  ((Q_meas β h _).mul ((U_meas β h _).mul ((sf_meas β (h _ _)).const_sub 1))).const_mul β
theorem f2_meas (β : ℝ) (h : ∀ i j, Measurable fun ω => z ω i j) (p q : I × J) : Measurable fun ω => f2 β p q (z ω) := by
  unfold f2
  split_ifs
  · exact ((Q_meas β h _).mul (((((U_meas β h _).const_mul _).mul ((sf_meas β (h _ _)).const_sub 1)).mul ((sf_meas β (h _ _)).const_sub 1)).add
      (((U_meas β h _).const_mul _).mul ((sf_meas β (h _ _)).mul ((sf_meas β (h _ _)).const_sub 1))))).const_mul β
  · exact ((Q_meas β h _).mul (((((U_meas β h _).const_mul _).mul ((sf_meas β (h _ _)).const_sub 1)).mul ((sf_meas β (h _ _)).const_sub 1)).add measurable_const)).const_mul β
  · exact ((((Q_meas β h _).mul ((U_meas β h _).mul ((sf_meas β (h _ _)).const_sub 1))).const_mul β).mul ((U_meas β h _).mul ((sf_meas β (h _ _)).const_sub 1))).const_mul β
end meas

/-! ### Integration by parts in one coordinate -/

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- Replacing one coordinate by an independent copy preserves the law. -/
theorem upd_mp (r : ρ) : MeasurePreserving (fun q : (ρ → ℝ) × ℝ => Function.update q.1 r q.2) ((Measure.pi fun _ : ρ => g1).prod g1) (Measure.pi fun _ : ρ => g1) := by
  have m : Measurable fun q : (ρ → ℝ) × ℝ => Function.update q.1 r q.2 := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases c : i = r
    · subst c; simpa using measurable_snd
    · simp only [Function.update_of_ne c]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have e : (fun q : (ρ → ℝ) × ℝ => Function.update q.1 r q.2) ⁻¹' (univ.pi s) = (univ.pi (Function.update s r univ)) ×ˢ s r := by
    ext q
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro H
      refine ⟨fun i => ?_, by simpa using H r⟩
      by_cases c : i = r
      · subst c; simp
      · simpa [Function.update_of_ne c] using H i
    · intro H i
      by_cases c : i = r
      · subst c; simpa using H.2
      · simpa [Function.update_of_ne c] using H.1 i
  rw [e, Measure.prod_prod, Measure.pi_pi]
  have e2 : ∏ i, g1 (Function.update s r univ i) = ∏ i ∈ Finset.univ.erase r, g1 (s i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e2, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun i => g1 (s i)) (Finset.mem_univ r)

theorem coord_int (r : ρ) : Integrable (fun ω : ρ → ℝ => ω r) (Measure.pi fun _ : ρ => g1) :=
  (measurePreserving_eval (fun _ : ρ => g1) r).integrable_comp_of_integrable g1_id_int

theorem pi_ibp (r : ρ) {F F' : (ρ → ℝ) → ℝ} {K K' : ℝ} (mF : Measurable F) (mF' : Measurable F') (bF : ∀ ω, |F ω| ≤ K) (bF' : ∀ ω, |F' ω| ≤ K')
    (hd : ∀ ω s, HasDerivAt (fun s => F (Function.update ω r s)) (F' (Function.update ω r s)) s) :
    ∫ ω, ω r * F ω ∂(Measure.pi fun _ : ρ => g1) = ∫ ω, F' ω ∂(Measure.pi fun _ : ρ => g1) := by
  have P := upd_mp r
  have i1 : Integrable (fun ω : ρ → ℝ => ω r * F ω) (Measure.pi fun _ : ρ => g1) := (coord_int r).mul_bdd (c := K) mF.aestronglyMeasurable (Eventually.of_forall fun ω => bF ω)
  have i2 : Integrable F' (Measure.pi fun _ : ρ => g1) := Integrable.of_bound mF'.aestronglyMeasurable K' (Eventually.of_forall fun ω => bF' ω)
  have j1 := P.integrable_comp_of_integrable i1
  have j2 := P.integrable_comp_of_integrable i2
  rw [← P.map_eq, integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact i1.1), integral_map P.measurable.aemeasurable (by rw [P.map_eq]; exact i2.1)]
  refine (integral_prod _ j1).trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (integral_prod _ j2).symm)
  have mu : Measurable fun s : ℝ => Function.update ω r s := measurable_update ω
  have k1 : Integrable (fun s => F (Function.update ω r s)) g1 := Integrable.of_bound (mF.comp mu).aestronglyMeasurable K (Eventually.of_forall fun s => bF _)
  have k2 : Integrable (fun s => F' (Function.update ω r s)) g1 := Integrable.of_bound (mF'.comp mu).aestronglyMeasurable K' (Eventually.of_forall fun s => bF' _)
  have k3 : Integrable (fun s => s * F (Function.update ω r s)) g1 := g1_id_int.mul_bdd (c := K) (mF.comp mu).aestronglyMeasurable (Eventually.of_forall fun s => bF _)
  have := stein (hd ω) k1 k2 k3
  simpa using this
end Gor
end Full
