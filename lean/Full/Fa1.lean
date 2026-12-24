import Full.Un2
import Full.Lln
import Full.Scl
/-! **Fresh replies of a Gaussian matrix.** The product of the matrix with a unit vector may be replaced by an independent Gaussian vector, for products on both sides. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Combination of the rows with weights `q`, the product of the transposed matrix with `q`. -/
def bk (x : Fin n → E) (q : Ed n) : E := ∑ i, q i • x i

theorem bk_rm (x : Fin n → E) (q : Ed n) (w : E) : ⟪bk x q, w⟫ = ⟪q, rm x w⟫ := by
  rw [bk, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, rm_apply]
  simp [mul_comm]

/-- The matrix with a new reply `g` to the vector `q`. -/
def rpb (q : Ed n) (g : E) (x : Fin n → E) (i : Fin n) : E := q i • g + (x i - q i • bk x q)

/-- The matrix with a new reply `b` to the vector `e`. -/
def rpf (e : E) (b : Fin n → ℝ) (x : Fin n → E) (i : Fin n) : E := b i • e + (x i - ⟪x i, e⟫ • e)

theorem bk_meas2 : Measurable fun p : Ed n × (Fin n → E) => bk p.2 p.1 := by unfold bk; fun_prop

theorem rpb_meas : Measurable fun p : Ed n × E × (Fin n → E) => rpb p.1 p.2.1 p.2.2 := by unfold rpb bk; fun_prop

theorem rpf_meas : Measurable fun p : E × (Fin n → ℝ) × (Fin n → E) => rpf p.1 p.2.1 p.2.2 := by unfold rpf; fun_prop

theorem rpb_inner (q : Ed n) (g : E) (x t : Fin n → E) : ∑ i, ⟪rpb q g x i, t i⟫ = ⟪g, bk t q⟫ + ∑ i, ⟪x i, t i - q i • bk t q⟫ := by
  have a1 : ∑ i, q i * ⟪g, t i⟫ = ⟪g, bk t q⟫ := by rw [bk, inner_sum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  have a2 : ∑ i, q i * ⟪bk x q, t i⟫ = ⟪bk x q, bk t q⟫ := by
    conv_rhs => rw [bk.eq_1 t, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  have a3 : ∑ i, q i * ⟪x i, bk t q⟫ = ⟪bk x q, bk t q⟫ := by
    conv_rhs => rw [bk.eq_1 x, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
  simp only [rpb, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [a1, a2, a3]

theorem rpb_norm {q : Ed n} (hq : ‖q‖ = 1 ∨ q = 0) (t : Fin n → E) : ∑ i, ‖t i - q i • bk t q‖ ^ 2 = ∑ i, ‖t i‖ ^ 2 - ‖bk t q‖ ^ 2 := by
  have a3 : ∑ i, q i * ⟪t i, bk t q⟫ = ‖bk t q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rw [bk.eq_1, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, bk]
  have a4 : (∑ i, q i ^ 2) * ‖bk t q‖ ^ 2 = ‖bk t q‖ ^ 2 := by
    rcases hq with h | h
    · rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow, one_mul]
    · subst h; simp [bk]
  have e (i : Fin n) : ‖t i - q i • bk t q‖ ^ 2 = ‖t i‖ ^ 2 - 2 * (q i * ⟪t i, bk t q⟫) + q i ^ 2 * ‖bk t q‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a3, ← Finset.sum_mul, a4]; ring

/-- The characteristic function of a Gaussian matrix. -/
theorem be_exp (t : Fin n → E) : ∫ x, Complex.exp (((∑ i, ⟪x i, t i⟫ : ℝ) : ℂ) * Complex.I) ∂(Measure.pi fun _ : Fin n => stdGaussian E) = Complex.exp (((-(∑ i, ‖t i‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  have m : Measurable (WithLp.toLp 2 : (Fin n → E) → PiLp 2 fun _ : Fin n => E) := (MeasurableEquiv.toLp 2 (Fin n → E)).measurable
  have h := charFun_stdGaussian (E := PiLp 2 fun _ : Fin n => E) (WithLp.toLp 2 t)
  rw [← mat_std, charFun_apply, integral_map m.aemeasurable (by fun_prop)] at h
  have e : (-(‖(WithLp.toLp 2 t : PiLp 2 fun _ : Fin n => E)‖ : ℂ) ^ 2 / 2) = ((-(∑ i, ‖t i‖ ^ 2) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]; push_cast; rfl
  rw [e] at h
  exact h

/-- **A fresh reply on the left.** -/
theorem rpb_law {q : Ed n} (hq : ‖q‖ = 1 ∨ q = 0) : ((stdGaussian E).prod (Measure.pi fun _ : Fin n => stdGaussian E)).map (fun p => rpb q p.1 p.2) = Measure.pi fun _ : Fin n => stdGaussian E := by
  have m : Measurable (WithLp.toLp 2 : (Fin n → E) → PiLp 2 fun _ : Fin n => E) := (MeasurableEquiv.toLp 2 (Fin n → E)).measurable
  have mr : Measurable fun p : E × (Fin n → E) => rpb q p.1 p.2 := rpb_meas.comp (measurable_const.prodMk measurable_id)
  have i1 : IsProbabilityMeasure (((stdGaussian E).prod (Measure.pi fun _ : Fin n => stdGaussian E)).map (fun p => rpb q p.1 p.2)) := Measure.isProbabilityMeasure_map mr.aemeasurable
  refine (MeasurableEquiv.toLp 2 (Fin n → E)).map_measurableEquiv_injective ?_
  change Measure.map (WithLp.toLp 2) _ = Measure.map (WithLp.toLp 2) _
  have i2 := Measure.isProbabilityMeasure_map (μ := ((stdGaussian E).prod (Measure.pi fun _ : Fin n => stdGaussian E)).map (fun p => rpb q p.1 p.2)) m.aemeasurable
  have i3 := Measure.isProbabilityMeasure_map (μ := Measure.pi fun _ : Fin n => stdGaussian E) m.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, charFun_apply, integral_map m.aemeasurable (by fun_prop), integral_map m.aemeasurable (by fun_prop), integral_map mr.aemeasurable (by fun_prop)]
  have e2 : ∫ x, Complex.exp (((⟪(WithLp.toLp 2 x : PiLp 2 fun _ : Fin n => E), t⟫ : ℝ) : ℂ) * Complex.I) ∂(Measure.pi fun _ : Fin n => stdGaussian E) = _ := be_exp fun i => t i
  rw [e2]
  have e1 (p : E × (Fin n → E)) : Complex.exp (((⟪(WithLp.toLp 2 (rpb q p.1 p.2) : PiLp 2 fun _ : Fin n => E), t⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((⟪p.1, bk (fun i => t i) q⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (((∑ i, ⟪p.2 i, t i - q i • bk (fun i => t i) q⟫ : ℝ) : ℂ) * Complex.I) := by
    have : (⟪(WithLp.toLp 2 (rpb q p.1 p.2) : PiLp 2 fun _ : Fin n => E), t⟫ : ℝ) = _ := rpb_inner q p.1 p.2 fun i => t i
    rw [this, ← Complex.exp_add]; push_cast; ring_nf
  simp_rw [e1]
  rw [integral_prod_mul (μ := stdGaussian E) (ν := Measure.pi fun _ : Fin n => stdGaussian E) (fun g => Complex.exp (((⟪g, bk (fun i => t i) q⟫ : ℝ) : ℂ) * Complex.I))
    (fun x => Complex.exp (((∑ i, ⟪x i, t i - q i • bk (fun i => t i) q⟫ : ℝ) : ℂ) * Complex.I)), be_exp fun i => t i - q i • bk (fun i => t i) q, rpb_norm hq, ← charFun_apply, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **A fresh reply on the right.** -/
theorem rpf_law {e : E} (he : ‖e‖ = 1 ∨ e = 0) : ((Measure.pi fun _ : Fin n => g1).prod (Measure.pi fun _ : Fin n => stdGaussian E)).map (fun p => rpf e p.1 p.2) = Measure.pi fun _ : Fin n => stdGaussian E := by
  rcases he with h | h
  · have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ E (Fin n) (fun _ => g1) (fun _ => stdGaussian E)).symm
    have h1 := measurePreserving_pi (fun _ : Fin n => g1.prod (stdGaussian E)) (fun _ : Fin n => stdGaussian E) fun _ => spl_mp h
    exact (h1.comp h2).map_eq
  · subst h
    have : (fun p : (Fin n → ℝ) × (Fin n → E) => rpf (0 : E) p.1 p.2) = Prod.snd := by funext p i; simp [rpf]
    rw [this, Measure.map_snd_prod, measure_univ, one_smul]

/-- Replacing one term of an independent sequence by an independent copy preserves the law. -/
theorem updI_mp {T : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (r : ℕ) :
    MeasurePreserving (fun q : (ℕ → T) × T => Function.update q.1 r q.2) ((Measure.infinitePi fun _ : ℕ => μ).prod μ) (Measure.infinitePi fun _ : ℕ => μ) := by
  have m : Measurable fun q : (ℕ → T) × T => Function.update q.1 r q.2 := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases c : i = r
    · subst c; simpa using measurable_snd
    · simp only [Function.update_of_ne c]; exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hr : r ∈ s
  · have e : (fun q : (ℕ → T) × T => Function.update q.1 r q.2) ⁻¹' (Set.pi s t) = (Set.pi (s.erase r) t) ×ˢ t r := by
      ext q
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro H
        exact ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using H i hi.2, by simpa using H r hr⟩
      · intro H i hi
        by_cases c : i = r
        · subst c; simpa using H.2
        · simpa [Function.update_of_ne c] using H.1 i ⟨c, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, mul_comm]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) hr
  · have e : (fun q : (ℕ → T) × T => Function.update q.1 r q.2) ⁻¹' (Set.pi s t) = (Set.pi s t) ×ˢ univ := by
      ext q
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne fun c : i = r => hr (c ▸ hi)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ, mul_one]
end Full
