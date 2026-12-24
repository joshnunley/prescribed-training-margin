import Full.Jl
/-! **Posterior means of coarser data.** If the rows of one sample are functions of the rows of another sample and of independent noise, then the mean
squared distance of the two posterior means is the difference of their mean squared lengths. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {S' : Type} [MeasurableSpace S'] {π' : Measure S'} {h' : S' → ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E}

/-- Mean squared length of the posterior mean. -/
theorem dm_sq (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : ∫ ω, ‖dm ch ρ n t ω‖ ^ 2 ∂(dl ch ρ n t) = qt ch ρ n t := by
  refine ((dat ch E n t).law_int hρ (fun ω => ‖dm ch ρ n t ω‖ ^ 2)).trans ?_
  exact (Ex.fam_iso _ _ n).av hρ obs_g0

/-- Law of a row given the direction. -/
def rt (ch : Chan π h) (v : E) : Measure (S × E) := (rw1 E ch).tr v
/-- Law of the side observation given the direction. -/
def st (t : ℝ≥0) (v : E) : Measure E := (sd E t).tr v
/-- Joint law of the direction and the data. -/
def jd (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) : Measure (E × Dt S E n) := (dat ch E n t).jl ρ

theorem rt_prob (ch : Chan π h) {v : E} (hv : ‖v‖ = 1) : IsProbabilityMeasure (rt ch v) := (rw1 E ch).tr_prob hv
theorem st_prob (t : ℝ≥0) {v : E} (hv : ‖v‖ = 1) : IsProbabilityMeasure (st t v) := (sd E t).tr_prob hv
theorem jd_prob (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : IsProbabilityMeasure (jd ch ρ n t) := (dat ch E n t).jl_prob hρ
theorem jd_nm (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : ∀ᵐ q ∂(jd ch ρ n t), ‖q.1‖ = 1 := (dat ch E n t).jl_nm hρ
theorem jd_snd (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : (jd ch ρ n t).map Prod.snd = dl ch ρ n t := (dat ch E n t).jl_map_snd hρ
theorem jd_fst (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : (jd ch ρ n t).map Prod.fst = ρ := (dat ch E n t).jl_map_fst hρ
theorem jd_lint (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {F : E × Dt S E n → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ q, F q ∂(jd ch ρ n t) = ∫⁻ v, ∫⁻ ω, F (v, ω) ∂((Measure.pi fun _ : Fin n => rt ch v).prod (st t v)) ∂ρ := by
  refine ((dat ch E n t).jl_lint hρ mF).trans (lintegral_congr_ae (hρ.nm.mono fun v hv => ?_))
  have h1 : (dat ch E n t).tr v = (Measure.pi fun _ : Fin n => rt ch v).prod (st t v) := Ex.fam_tr _ _ n hv
  simp only
  rw [h1]; rfl
theorem jd_po (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {F : E × Dt S E n → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ q, F q ∂(jd ch ρ n t) = ∫⁻ ω, ∫⁻ v, F (v, ω) ∂(dp ch ρ n t ω) ∂(dl ch ρ n t) := (dat ch E n t).jl_po hρ mF
theorem jd_inner (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {f : Dt S E n → E} (mf : Measurable f) {B : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ B) :
    ∫ q, ⟪q.1, f q.2⟫ ∂(jd ch ρ n t) = ∫ ω, ⟪dm ch ρ n t ω, f ω⟫ ∂(dl ch ρ n t) := (dat ch E n t).jl_inner hρ mf hf

section
variable {X : Type} [MeasurableSpace X] {κ : Measure X} [IsProbabilityMeasure κ]
/-- Coarser rows. -/
def cf' (φ : (S × E) × X → S' × E) (q : Dt S E n × (Fin n → X)) : Dt S' E n := (fun i => φ (q.1.1 i, q.2 i), q.1.2)

theorem cf'_meas {φ : (S × E) × X → S' × E} (mφ : Measurable φ) : Measurable (cf' φ : Dt S E n × (Fin n → X) → Dt S' E n) := by
  refine Measurable.prodMk (measurable_pi_lambda _ fun i => mφ.comp ?_) (by fun_prop)
  exact (by fun_prop : Measurable fun q : Dt S E n × (Fin n → X) => (q.1.1 i, q.2 i))

theorem cf'_tr {φ : (S × E) × X → S' × E} (mφ : Measurable φ) {μ : Measure (S × E)} {μ' : Measure (S' × E)} {σ : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] (hφ : (μ.prod κ).map φ = μ') :
    (((Measure.pi fun _ : Fin n => μ).prod σ).prod (Measure.pi fun _ : Fin n => κ)).map (cf' φ) = (Measure.pi fun _ : Fin n => μ').prod σ := by
  subst hφ
  have : IsProbabilityMeasure ((μ.prod κ).map φ) := Measure.isProbabilityMeasure_map mφ.aemeasurable
  have e1 : (Measure.pi fun _ : Fin n => (μ.prod κ).map φ) = ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => κ)).map fun q i => φ (q.1 i, q.2 i) := by
    have b1 := Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod κ) (f := fun _ => φ) fun _ => mφ.aemeasurable
    have b2 := (measurePreserving_arrowProdEquivProdArrow (S × E) X (Fin n) (fun _ => μ) (fun _ => κ)).symm
    have m1 : Measurable fun (x : Fin n → (S × E) × X) i => φ (x i) := measurable_pi_lambda _ fun i => mφ.comp (measurable_pi_apply i)
    rw [← b1, ← b2.map_eq, Measure.map_map m1 b2.measurable]
    rfl
  have m2 : Measurable fun (q : (Fin n → S × E) × (Fin n → X)) i => φ (q.1 i, q.2 i) := measurable_pi_lambda _ fun i => mφ.comp (by fun_prop)
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m3 : Measurable fun q : Dt S E n × (Fin n → X) => F (cf' φ q) := mF.comp (cf'_meas mφ)
  have m4 : Measurable fun x : Dt S E n => ∫⁻ y, F (cf' φ (x, y)) ∂(Measure.pi fun _ : Fin n => κ) := m3.lintegral_prod_right'
  have m5 : Measurable fun x : Fin n → S' × E => ∫⁻ y, F (x, y) ∂σ := mF.lintegral_prod_right'
  have m6 : Measurable fun q : (Fin n → S × E) × (Fin n → X) => ∫⁻ y, F (fun i => φ (q.1 i, q.2 i), y) ∂σ := m5.comp m2
  rw [lintegral_map mF (cf'_meas mφ), lintegral_prod _ m3.aemeasurable, lintegral_prod _ mF.aemeasurable, e1, lintegral_map m5 m2,
    lintegral_prod _ m4.aemeasurable, lintegral_prod _ m6.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_lintegral_swap (f := fun y ξ => F (cf' φ ((x, y), ξ))) (m3.comp (by fun_prop : Measurable fun q : E × (Fin n → X) => ((x, q.1), q.2))).aemeasurable

/-- Joint law of the direction and the coarser data. -/
theorem cf'_jl (ch : Chan π h) (ch' : Chan π' h') (hρ : Sph ρ) {φ : (S × E) × X → S' × E} (mφ : Measurable φ) (t : ℝ≥0)
    (hφ : ∀ v : E, ‖v‖ = 1 → ((rt ch v).prod κ).map φ = rt ch' v) :
    ((jd ch ρ n t).prod (Measure.pi fun _ : Fin n => κ)).map (fun q => (q.1.1, cf' φ (q.1.2, q.2))) = jd ch' ρ n t := by
  have := hρ.prob
  have := jd_prob ch hρ n t
  have m1 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.1, cf' φ (q.1.2, q.2)) :=
    Measurable.prodMk (by fun_prop) ((cf'_meas mφ).comp (by fun_prop : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.2, q.2)))
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m2 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => F (q.1.1, cf' φ (q.1.2, q.2)) := mF.comp m1
  have m3 : Measurable fun q : E × Dt S E n => ∫⁻ ξ, F (q.1, cf' φ (q.2, ξ)) ∂(Measure.pi fun _ : Fin n => κ) := m2.lintegral_prod_right'
  rw [lintegral_map mF m1, lintegral_prod _ m2.aemeasurable, jd_lint ch hρ n t m3, jd_lint ch' hρ n t mF]
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have := rt_prob ch hv
  have := st_prob (E := E) t hv
  have m4 : Measurable fun ω : Dt S' E n => F (v, ω) := mF.comp measurable_prodMk_left
  have m5 : Measurable fun q : Dt S E n × (Fin n → X) => F (v, cf' φ q) := m4.comp (cf'_meas mφ)
  simp only
  rw [← cf'_tr mφ (hφ v hv), lintegral_map m4 (cf'_meas mφ), lintegral_prod _ m5.aemeasurable]

/-- **Distance of the posterior means.** -/
theorem coarse (ch : Chan π h) (ch' : Chan π' h') (hρ : Sph ρ) {φ : (S × E) × X → S' × E} (mφ : Measurable φ) (t : ℝ≥0)
    (hφ : ∀ v : E, ‖v‖ = 1 → ((rt ch v).prod κ).map φ = rt ch' v) :
    Mb ((dl ch ρ n t).prod (Measure.pi fun _ : Fin n => κ)) (fun q => ‖dm ch ρ n t q.1 - dm ch' ρ n t (cf' φ q)‖ ^ 2) (qt ch ρ n t - qt ch' ρ n t) := by
  have := hρ.prob
  have p1 := jd_prob ch hρ n t
  have p2 := jd_prob ch' hρ n t
  have p3 := dl_prob ch n t hρ
  have p4 := dl_prob ch' n t hρ
  set K := Measure.pi fun _ : Fin n => κ with hK
  have j := cf'_jl (n := n) ch ch' hρ mφ t hφ
  have mm := dm_meas ch n t hρ
  have mm' := dm_meas ch' n t hρ
  have m1 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.1, cf' φ (q.1.2, q.2)) :=
    Measurable.prodMk (by fun_prop) ((cf'_meas mφ).comp (by fun_prop : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.2, q.2)))
  have mc : Measurable fun q : Dt S E n × (Fin n → X) => dm ch' ρ n t (cf' φ q) := mm'.comp (cf'_meas mφ)
  -- the law of the coarser data
  have s1 : (jd ch ρ n t).map Prod.snd = dl ch ρ n t := jd_snd ch hρ n t
  have s2 : (jd ch' ρ n t).map Prod.snd = dl ch' ρ n t := jd_snd ch' hρ n t
  have l1 : ((jd ch ρ n t).prod K).map (fun q => (q.1.2, q.2)) = (dl ch ρ n t).prod K := by
    have := Measure.map_prod_map (jd ch ρ n t) K (f := Prod.snd) (g := id) measurable_snd measurable_id
    rw [Measure.map_id, s1] at this
    exact this.symm
  have m2 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.2, q.2) := by fun_prop
  have l2 : ((dl ch ρ n t).prod K).map (cf' φ) = dl ch' ρ n t := by
    rw [← l1, Measure.map_map (cf'_meas mφ) m2, ← s2, ← j]
    exact (Measure.map_map measurable_snd m1).symm
  -- cross term
  have c1 : ∫ q, ⟪dm ch ρ n t q.1, dm ch' ρ n t (cf' φ q)⟫ ∂((dl ch ρ n t).prod K) = qt ch' ρ n t := by
    have mi : Measurable fun q : Dt S E n × (Fin n → X) => ⟪dm ch ρ n t q.1, dm ch' ρ n t (cf' φ q)⟫ := (mm.comp measurable_fst).inner mc
    have ii : Integrable (fun q : Dt S E n × (Fin n → X) => ⟪dm ch ρ n t q.1, dm ch' ρ n t (cf' φ q)⟫) ((dl ch ρ n t).prod K) :=
      Integrable.of_bound mi.aestronglyMeasurable (1 * 1) (Eventually.of_forall fun q => (norm_inner_le_norm _ _).trans (mul_le_mul (dm_norm ch n t hρ _) (dm_norm ch' n t hρ _) (norm_nonneg _) zero_le_one))
    have mj : Measurable fun q : (E × Dt S E n) × (Fin n → X) => ⟪q.1.1, dm ch' ρ n t (cf' φ (q.1.2, q.2))⟫ := (by fun_prop : Measurable fun q : (E × Dt S E n) × (Fin n → X) => q.1.1).inner (mc.comp m2)
    have ij : Integrable (fun q : (E × Dt S E n) × (Fin n → X) => ⟪q.1.1, dm ch' ρ n t (cf' φ (q.1.2, q.2))⟫) ((jd ch ρ n t).prod K) := by
      have h1 : ∀ᵐ q ∂((jd ch ρ n t).prod K), ‖q.1.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae (jd_nm ch hρ n t)
      refine Integrable.of_bound mj.aestronglyMeasurable (1 * 1) (h1.mono fun q hq => (norm_inner_le_norm _ _).trans ?_)
      rw [hq]; exact mul_le_mul_of_nonneg_left (dm_norm ch' n t hρ _) zero_le_one
    rw [integral_prod_symm _ ii]
    have h2 (ξ : Fin n → X) : ∫ ω, ⟪dm ch ρ n t ω, dm ch' ρ n t (cf' φ (ω, ξ))⟫ ∂(dl ch ρ n t) = ∫ q, ⟪q.1, dm ch' ρ n t (cf' φ (q.2, ξ))⟫ ∂(jd ch ρ n t) :=
      (jd_inner ch hρ n t (f := fun ω => dm ch' ρ n t (cf' φ (ω, ξ))) (mc.comp (by fun_prop : Measurable fun ω : Dt S E n => (ω, ξ))) (B := 1) fun ω => dm_norm ch' n t hρ _).symm
    simp_rw [h2]
    rw [← integral_prod_symm _ ij]
    have mk : Measurable fun q : E × Dt S' E n => ⟪q.1, dm ch' ρ n t q.2⟫ := measurable_fst.inner (mm'.comp measurable_snd)
    have h3 : ∫ q, ⟪q.1, dm ch' ρ n t q.2⟫ ∂(jd ch' ρ n t) = ∫ q, ⟪q.1.1, dm ch' ρ n t (cf' φ (q.1.2, q.2))⟫ ∂((jd ch ρ n t).prod K) := by
      rw [← j]; exact integral_map m1.aemeasurable mk.aestronglyMeasurable
    have h4 : ∫ q, ⟪q.1, dm ch' ρ n t q.2⟫ ∂(jd ch' ρ n t) = ∫ ω, ⟪dm ch' ρ n t ω, dm ch' ρ n t ω⟫ ∂(dl ch' ρ n t) := jd_inner ch' hρ n t mm' (B := 1) (dm_norm ch' n t hρ)
    rw [← h3, h4, ← dm_sq ch' hρ n t]
    exact integral_congr_ae (Eventually.of_forall fun ω => real_inner_self_eq_norm_sq _)
  have sq (b : E) (hb : ‖b‖ ≤ 1) : ‖‖b‖ ^ 2‖ ≤ 1 := by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) hb
  have i1 : Integrable (fun q : Dt S E n × (Fin n → X) => ‖dm ch ρ n t q.1‖ ^ 2) ((dl ch ρ n t).prod K) :=
    Integrable.of_bound ((mm.comp measurable_fst).norm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun q => sq _ (dm_norm ch n t hρ _))
  have i2 : Integrable (fun q : Dt S E n × (Fin n → X) => ‖dm ch' ρ n t (cf' φ q)‖ ^ 2) ((dl ch ρ n t).prod K) :=
    Integrable.of_bound (mc.norm.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun q => sq _ (dm_norm ch' n t hρ _))
  have i3 : Integrable (fun q : Dt S E n × (Fin n → X) => ⟪dm ch ρ n t q.1, dm ch' ρ n t (cf' φ q)⟫) ((dl ch ρ n t).prod K) :=
    Integrable.of_bound ((mm.comp measurable_fst).inner mc).aestronglyMeasurable (1 * 1) (Eventually.of_forall fun q => (norm_inner_le_norm _ _).trans (mul_le_mul (dm_norm ch n t hρ _) (dm_norm ch' n t hρ _) (norm_nonneg _) zero_le_one))
  have e (q : Dt S E n × (Fin n → X)) : ‖dm ch ρ n t q.1 - dm ch' ρ n t (cf' φ q)‖ ^ 2 = ‖dm ch ρ n t q.1‖ ^ 2 - 2 * ⟪dm ch ρ n t q.1, dm ch' ρ n t (cf' φ q)⟫ + ‖dm ch' ρ n t (cf' φ q)‖ ^ 2 := norm_sub_sq_real _ _
  have v1 : ∫ q, ‖dm ch ρ n t q.1‖ ^ 2 ∂((dl ch ρ n t).prod K) = qt ch ρ n t := by
    rw [← dm_sq ch hρ n t, integral_prod _ i1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have v2 : ∫ q, ‖dm ch' ρ n t (cf' φ q)‖ ^ 2 ∂((dl ch ρ n t).prod K) = qt ch' ρ n t := by
    rw [← dm_sq ch' hρ n t, ← l2]
    exact (integral_map (cf'_meas mφ).aemeasurable (mm'.norm.pow_const 2).aestronglyMeasurable).symm
  simp_rw [e]
  have i4 := (i1.sub (i3.const_mul 2)).add i2
  refine ⟨i4, le_of_eq ?_⟩
  have h5 := integral_add (i1.sub (i3.const_mul 2)) i2
  simp only [Pi.sub_apply] at h5
  rw [h5, integral_sub i1 (i3.const_mul 2), integral_const_mul, v1, v2, c1]; ring
end
end Full
