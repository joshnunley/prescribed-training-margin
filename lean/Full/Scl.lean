import Full.Cmp7
/-! Law of a Gaussian matrix after one of its rows, in a direction chosen in advance, is made shorter. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Law of a Gaussian vector after scaling the image of an orthogonal projection.** -/
theorem proj_law (P : V →L[ℝ] V) (hs : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫) (hi : ∀ v, P (P v) = P v) {σ : ℝ} (h0 : 0 < σ) :
    (stdGaussian V).map (fun x => x - (1 - σ) • P x) = (stdGaussian V).withDensity fun x =>
      ENNReal.ofReal (Real.exp (-((∫ x, ‖P x‖ ^ 2 ∂(stdGaussian V)) * Real.log σ) - ((σ ^ 2)⁻¹ - 1) / 2 * ‖P x‖ ^ 2)) := by
  obtain ⟨e, a, h⟩ := spec P hs
  have ha (k) : a k = 0 ∨ a k = 1 := by
    have h1 := congrArg (fun v => ⟪e k, v⟫) (hi (e k))
    simp only [h, dg_coord, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow, mul_one] at h1
    have : a k * (a k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (by linarith)
  set β : Fin (Module.finrank ℝ V) → ℝ := fun k => 1 - (1 - σ) * a k with hβ
  have hb (k) : 0 < β k := by
    rcases ha k with h1 | h1 <;> simp only [hβ, h1]
    · norm_num
    · linarith
  have e1 : (fun x => x - (1 - σ) • P x) = dg e β := by
    funext x
    have h1 : x = ∑ k, ⟪e k, x⟫ • e k := by
      have := (e.sum_repr x).symm
      simpa only [OrthonormalBasis.repr_apply_apply] using this
    rw [h, dg, dg, Finset.smul_sum]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← sub_smul]
    have h2 : ⟪e k, ∑ k, ⟪e k, x⟫ • e k⟫ = ⟪e k, x⟫ := by rw [← h1]
    rw [h2]; congr 1; simp only [hβ]; ring
  have e2 (x : V) : ‖P x‖ ^ 2 = ∑ k, a k * ⟪e k, x⟫ ^ 2 := by
    rw [h, dg_sq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases ha k with h1 | h1 <;> simp [h1]
  have e3 : ∫ x, ‖P x‖ ^ 2 ∂(stdGaussian V) = ∑ k, a k := by
    have i1 (k) : Integrable (fun x : V => a k * ⟪e k, x⟫ ^ 2) (stdGaussian V) := by
      have := (inner_sq_int (E := V) (e k) (e k)).const_mul (a k)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [real_inner_comm (e k) x, sq]
    simp_rw [e2]
    rw [integral_finsetSum _ fun k _ => i1 k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have : ∫ x : V, ⟪e k, x⟫ ^ 2 ∂(stdGaussian V) = 1 := by
      have := inner_sq (E := V) (e k)
      rw [e.norm_eq_one, one_pow] at this
      rw [← this]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [real_inner_comm])
    rw [this, mul_one]
  rw [e1, dg_law e hb]
  congr 1
  funext x
  congr 2
  rw [e3, e2, ld, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases ha k with h1 | h1 <;> simp only [hβ, h1]
  · simp
  · have : 1 - (1 - σ) * 1 = σ := by ring
    rw [this]; field_simp; ring
end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- A Gaussian matrix as a Gaussian vector. -/
theorem mat_std : (be E n).map (WithLp.toLp 2) = stdGaussian (PiLp 2 fun _ : Fin n => E) := by
  have m : Measurable (WithLp.toLp 2 : (Fin n → E) → PiLp 2 fun _ : Fin n => E) := (MeasurableEquiv.toLp 2 (Fin n → E)).measurable
  have := Measure.isProbabilityMeasure_map (μ := be E n) m.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [be, charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  push_cast; rfl

/-- Combination of the rows with weights `f`, without the part along `u`. -/
def gv (u : E) (f : Fin n → ℝ) (w : Fin n → E) : E := (∑ i, f i • w i) - ⟪∑ i, f i • w i, u⟫ • u

/-- The matrix with that combination of rows scaled by `σ`. -/
def Th (σ : ℝ) (u : E) (f : Fin n → ℝ) (w : Fin n → E) (i : Fin n) : E := w i - ((1 - σ) * f i) • gv u f w

/-- Logarithm of its density. -/
def lt (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (σ : ℝ) (g : E) : ℝ := -(((Module.finrank ℝ E : ℕ) - 1) * Real.log σ) - ((σ ^ 2)⁻¹ - 1) / 2 * ‖g‖ ^ 2

theorem gv_eq (u : E) (f : Fin n → ℝ) (w : Fin n → E) : gv u f w = ∑ i, f i • (w i - ⟪w i, u⟫ • u) := by
  rw [gv, sum_inner, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, smul_sub, smul_smul]

/-- The projection as an operator. -/
def Pg (u : E) (f : Fin n → ℝ) : (PiLp 2 fun _ : Fin n => E) →L[ℝ] (PiLp 2 fun _ : Fin n => E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun i => f i • gv u f w
      map_add' := fun v w => by
        ext i
        simp only [gv_eq, PiLp.add_apply, ← smul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_add_left]; congr 1; module
      map_smul' := fun a w => by
        ext i
        simp only [gv_eq, PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left]; module }

theorem Pg_apply (u : E) (f : Fin n → ℝ) (w : PiLp 2 fun _ : Fin n => E) (i : Fin n) : Pg u f w i = f i • gv u f w := rfl

theorem gv_inner (u : E) (f : Fin n → ℝ) (v w : Fin n → E) (hu : ‖u‖ = 1) : ∑ i, ⟪f i • gv u f v, w i⟫ = ⟪gv u f v, gv u f w⟫ := by
  have h1 : ∑ i, ⟪f i • gv u f v, w i⟫ = ⟪gv u f v, ∑ i, f i • w i⟫ := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right]
  have h2 : ⟪gv u f v, u⟫ = 0 := by
    rw [gv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  rw [h1]
  conv_rhs => rw [show gv u f w = (∑ i, f i • w i) - ⟪∑ i, f i • w i, u⟫ • u from rfl, inner_sub_right, real_inner_smul_right, h2]
  ring

variable {u : E} (hu : ‖u‖ = 1) {f : Fin n → ℝ} (hf : ∑ i, f i ^ 2 = 1)
include hu

theorem Pg_symm (v w : PiLp 2 fun _ : Fin n => E) : ⟪Pg u f v, w⟫ = ⟪v, Pg u f w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h1 := gv_inner u f v w hu
  have h2 := gv_inner u f w v hu
  simp only [Pg_apply]
  rw [h1, real_inner_comm, ← h2]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

include hf
theorem gv_gv (w : Fin n → E) : gv u f (fun i => f i • gv u f w) = gv u f w := by
  have h2 : ⟪gv u f w, u⟫ = 0 := by
    rw [gv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  have h3 : ∑ i, f i • f i • gv u f w = gv u f w := by
    simp_rw [smul_smul, ← sq]; rw [← Finset.sum_smul, hf, one_smul]
  conv_lhs => rw [gv]
  rw [h3, h2, zero_smul, sub_zero]

theorem Pg_idem (w : PiLp 2 fun _ : Fin n => E) : Pg u f (Pg u f w) = Pg u f w := by
  ext i
  rw [Pg_apply, Pg_apply]
  congr 1
  exact gv_gv hu hf w

theorem Pg_norm (w : PiLp 2 fun _ : Fin n => E) : ‖Pg u f w‖ ^ 2 = ‖gv u f w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [Pg_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, hf, one_mul]

/-- Mean square length of the combination. -/
theorem gv_mean : ∫ x, ‖Pg u f x‖ ^ 2 ∂(stdGaussian (PiLp 2 fun _ : Fin n => E)) = (Module.finrank ℝ E : ℕ) - 1 := by
  set b := stdOrthonormalBasis ℝ E with hb
  let q (k) : PiLp 2 fun _ : Fin n => E := WithLp.toLp 2 fun i => f i • (b k - ⟪b k, u⟫ • u)
  have e1 (x : PiLp 2 fun _ : Fin n => E) : ‖Pg u f x‖ ^ 2 = ∑ k, ⟪x, q k⟫ ^ 2 := by
    rw [Pg_norm hu hf, ← b.sum_sq_inner_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [PiLp.inner_apply, gv_eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [q, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    rw [real_inner_comm u (b k)]; ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun k _ => by
    have := inner_sq_int (E := PiLp 2 fun _ : Fin n => E) (q k) (q k)
    simpa only [← sq] using this]
  simp_rw [inner_sq]
  have e2 (k) : ‖q k‖ ^ 2 = 1 - ⟪b k, u⟫ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [q, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, hf, one_mul, @norm_sub_sq_real, norm_smul, hu, b.norm_eq_one, real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]; ring
  simp_rw [e2]
  rw [Finset.sum_sub_distrib, b.sum_sq_inner_right u, hu]; simp

/-- **Density of the matrix with one combination of rows scaled.** -/
theorem Th_law {σ : ℝ} (h0 : 0 < σ) : (be E n).map (Th σ u f) = (be E n).withDensity fun w => ENNReal.ofReal (Real.exp (lt E σ (gv u f w))) := by
  have h1 := proj_law (Pg u f) (Pg_symm hu) (Pg_idem hu hf) h0
  rw [gv_mean hu hf, ← mat_std] at h1
  set T := MeasurableEquiv.toLp 2 (Fin n → E) with hT
  have mT : Measurable (WithLp.toLp 2 : (Fin n → E) → PiLp 2 fun _ : Fin n => E) := T.measurable
  have mth : Measurable (Th σ u f : (Fin n → E) → Fin n → E) := by
    refine measurable_pi_lambda _ fun i => ?_
    unfold Th gv; fun_prop
  have mP : Measurable fun x : PiLp 2 fun _ : Fin n => E => x - (1 - σ) • Pg u f x := by fun_prop
  have e1 : (fun x : PiLp 2 fun _ : Fin n => E => x - (1 - σ) • Pg u f x) ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ Th σ u f := by
    funext w
    ext i
    simp only [Function.comp, PiLp.sub_apply, PiLp.smul_apply, Pg_apply, Th, smul_smul]
  rw [Measure.map_map mP mT, e1, ← Measure.map_map mT mth] at h1
  have ml : Measurable fun w : Fin n → E => ENNReal.ofReal (Real.exp (lt E σ (gv u f w))) := by unfold lt gv; fun_prop
  refine T.map_measurableEquiv_injective ?_
  refine Eq.trans h1 ?_
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have mG : Measurable fun x : PiLp 2 fun _ : Fin n => E => ENNReal.ofReal (Real.exp (-(((Module.finrank ℝ E : ℕ) - 1) * Real.log σ) - ((σ ^ 2)⁻¹ - 1) / 2 * ‖Pg u f x‖ ^ 2)) := by fun_prop
  have mF' : Measurable fun w => F (T w) := mF.comp mT
  rw [lintegral_withDensity_eq_lintegral_mul _ mG mF, lintegral_map (mG.mul mF) mT, lintegral_map mF T.measurable, lintegral_withDensity_eq_lintegral_mul _ ml mF']
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply]
  rw [Pg_norm hu hf]; rfl
end Full
