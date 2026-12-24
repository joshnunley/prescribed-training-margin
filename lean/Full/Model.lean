import Full.Law
/-! The margin model as stated in the paper, and its description by the experiments used in the proofs. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

/-- The margin channel: finitely many marks of positive probability and, for every mark, a density with respect to
the standard normal law whose entropy is finite. -/
structure Margin [Fintype S] [MeasurableSingletonClass S] (π : Measure S) (h : S → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure π
  full : ∀ m, 0 < π {m}
  meas : ∀ m, Measurable (h m)
  nn : ∀ m x, 0 ≤ h m x
  one : ∀ m, ∫ x, h m x ∂g1 = 1
  ent : ∀ m, Integrable (fun x => klFun (h m x)) g1

theorem Margin.chan [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) : Chan π h := by
  have := M.prob
  have hm : Measurable (Function.uncurry h) := measurable_from_prod_countable_right M.meas
  have hi (m : S) : Integrable (h m) g1 := by
    by_contra hc
    have := M.one m
    rw [integral_undef hc] at this
    exact zero_ne_one this
  have i1 : Integrable (fun p : S × ℝ => h p.1 p.2) (π.prod g1) :=
    (integrable_prod_iff (f := fun p : S × ℝ => h p.1 p.2) hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hi, Integrable.of_finite⟩
  have hk : Measurable fun p : S × ℝ => klFun (h p.1 p.2) := measurable_klFun.comp hm
  refine ⟨M.prob, hm, M.nn, ?_, ?_⟩
  · refine (integral_prod _ i1).trans ?_
    simp [M.one]
  · exact (integrable_prod_iff (f := fun p : S × ℝ => klFun (h p.1 p.2)) hk.aestronglyMeasurable).mpr ⟨Eventually.of_forall M.ent, Integrable.of_finite⟩

/-- Law of the mark and the margin: `M ~ π` and `G` has density `h M` given `M`. -/
def markLaw (π : Measure S) (h : S → ℝ → ℝ) : Measure (S × ℝ) := (π.prod g1).withDensity fun p => ENNReal.ofReal (h p.1 p.2)

/-- Law of the row `(M, G v + P_v^⊥ Z)`, where `Z` is an independent standard Gaussian vector. -/
def rowLaw (π : Measure S) (h : S → ℝ → ℝ) (v : E) : Measure (S × E) :=
  ((markLaw π h).prod (stdGaussian E)).map fun p => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v))

/-- Law of `n` rows and the side observation `√s V + g`, where `V = √d v` and the direction `v` has law `ρ`. -/
def obsLaw (π : Measure S) (h : S → ℝ → ℝ) (ρ : Measure E) (n : ℕ) (s : ℝ) : Measure ((Fin n → S × E) × E) :=
  ρ.bind fun v => (Measure.pi fun _ : Fin n => rowLaw π h v).prod
    ((stdGaussian E).map fun g => √s • (√(Module.finrank ℝ E) • v) + g)

/-- Null law: independent marks and Gaussian rows, and pure noise as side observation. -/
def nullLaw (π : Measure S) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) : Measure ((Fin n → S × E) × E) :=
  (Measure.pi fun _ : Fin n => π.prod (stdGaussian E)).prod (stdGaussian E)

/-- The uniform law on the unit sphere. -/
def sphU (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure E := (stdGaussian E).map fun x => ‖x‖⁻¹ • x

theorem sphU_sph [Nontrivial E] : Sph (sphU E) := by
  have m : Measurable fun x : E => ‖x‖⁻¹ • x := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map m.aemeasurable, ?_⟩
  rw [sphU, ae_map_iff m.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have h0 : ∀ᵐ y ∂g1, y ≠ 0 := by
    have : NullSingletonClass g1 := nullSingletonClass_gaussianReal one_ne_zero
    exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0:ℝ))).mono fun y hy => hy
  rw [g1, ← inner_law hv] at h0
  refine (ae_of_ae_map (by fun_prop) h0).mono fun x hx => ?_
  have : x ≠ 0 := fun h => hx (by rw [h, inner_zero_left])
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr this)]

theorem sphU_rot : Ex.Rot (sphU E) := fun R => by
  have m : Measurable fun x : E => ‖x‖⁻¹ • x := by fun_prop
  have mR : Measurable R := R.continuous.measurable
  rw [sphU, Measure.map_map mR m]
  conv_rhs => rw [← stdGaussian_map R, Measure.map_map m mR]
  congr 1
  funext x
  simp only [Function.comp, map_smul, R.norm_map]

theorem dens_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {T : α → β} (hT : Measurable T) {f : β → ℝ≥0∞}
    (hf : Measurable f) : (μ.withDensity fun x => f (T x)).map T = (μ.map T).withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs, setLIntegral_map hs hf hT]

/-- A standard Gaussian vector from its coordinate along `v` and an independent orthogonal part. -/
theorem split_dir {v : E} (hv : ‖v‖ = 1) :
    (g1.prod (stdGaussian E)).map (fun p => p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) = stdGaussian E := by
  have m : Measurable fun p : ℝ × E => p.1 • v + (p.2 - ⟪p.2, v⟫ • v) := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := g1.prod (stdGaussian E)) m.aemeasurable
  apply Measure.ext_of_charFun
  ext s
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop), charFun_stdGaussian]
  set c := ⟪v, s⟫ with hc
  have e (p : ℝ × E) : Complex.exp ((⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), s⟫ : ℝ) * Complex.I) =
      Complex.exp (((c * p.1 : ℝ) : ℂ) * Complex.I) * Complex.exp ((⟪p.2, s - c • v⟫ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    rw [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ← hc]
    ring
  simp_rw [e]
  have h2 := charFun_stdGaussian (E := E) (s - c • v)
  rw [charFun_apply] at h2
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)) (fun z : E => Complex.exp ((⟪z, s - c • v⟫ : ℝ) * Complex.I)),
    cf_g1, h2, ← Complex.exp_add]
  have h3 : ‖s - c • v‖ ^ 2 = ‖s‖ ^ 2 - c ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hc, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]; ring
  congr 1
  have h4 : ((‖s - c • v‖ : ℂ)) ^ 2 = (‖s‖ : ℂ) ^ 2 - (c : ℂ) ^ 2 := by exact_mod_cast h3
  rw [h4]; push_cast; ring

/-- The law of a row in the paper is the law used in the proofs. -/
theorem row_eq (ch : Chan π h) {v : E} (hv : ‖v‖ = 1) : rowLaw π h v = (rw1 E ch).tr v := by
  have := ch.prob
  set T : (S × ℝ) × E → S × E := fun p => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v)) with hT
  have mT : Measurable T := by fun_prop
  have mh : Measurable fun p : S × ℝ => ENNReal.ofReal (h p.1 p.2) := ch.meas.ennreal_ofReal
  have mf : Measurable fun y : S × E => ENNReal.ofReal (h y.1 ⟪y.2, v⟫) := ((rw1 E ch).meas_left v).ennreal_ofReal
  have h1 : ((π.prod g1).prod (stdGaussian E)).map T = π.prod (stdGaussian E) := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hG : Measurable fun p : (S × ℝ) × E => F (T p) := hF.comp mT
    rw [lintegral_map hF mT, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ hF.aemeasurable]
    refine lintegral_congr fun a => ?_
    have m2 : Measurable fun p : ℝ × E => p.1 • v + (p.2 - ⟪p.2, v⟫ • v) := by fun_prop
    have hF2 : Measurable fun x => F (a, x) := hF.comp measurable_prodMk_left
    conv_rhs => rw [← split_dir hv]
    have hG2 : Measurable fun p : ℝ × E => F (a, p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) := hF2.comp m2
    rw [lintegral_map hF2 m2, lintegral_prod _ hG2.aemeasurable]
  have h2 (p : (S × ℝ) × E) : ⟪(T p).2, v⟫ = p.1.2 := by
    simp only [hT, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
  rw [rowLaw, markLaw, prod_withDensity_left mh]
  have h3 := dens_map ((π.prod g1).prod (stdGaussian E)) mT mf
  simp only [h2] at h3
  rw [h1] at h3
  exact h3

/-- Strength of the side observation in the units used in the proofs. -/
def sst (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) : ℝ≥0 := (s * Module.finrank ℝ E).toNNReal

theorem sst_coe {s : ℝ} (hs : 0 ≤ s) : ((sst E s : ℝ≥0) : ℝ) = s * Module.finrank ℝ E := Real.coe_toNNReal _ (by positivity)

theorem side_eq {s : ℝ} (hs : 0 ≤ s) (v : E) :
    ((stdGaussian E).map fun g => √s • (√(Module.finrank ℝ E) • v) + g) = (sd E (sst E s)).tr v := by
  refine Eq.trans ?_ (side_law (sst E s) v).symm
  congr 1
  funext g
  rw [smul_smul, ← Real.sqrt_mul hs, sst_coe hs, add_comm]

/-- The experiment with `n` rows and side observation of strength `s`. -/
def dat (ch : Chan π h) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (t : ℝ≥0) : Ex E := (sd E t).fam (rw1 E ch) n

theorem obs_eq (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : obsLaw π h ρ n s = (dat ch E n (sst E s)).law ρ := by
  rw [Ex.law_bind _ hρ]
  refine Measure.bind_congr_right (hρ.nm.mono fun v hv => ?_)
  have e1 := Ex.fam_tr (sd E (sst E s)) (rw1 E ch) n hv
  rw [← side_eq hs v, ← row_eq ch hv] at e1
  exact e1.symm

theorem null_eq (ch : Chan π h) (n : ℕ) (t : ℝ≥0) : nullLaw π E n = (dat ch E n t).P := rfl

theorem dat_inf (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : (dat ch E n t).inf ρ = At ch ρ n t := (Ex.fam_iso _ _ n).inf hρ

/-- Relative entropy of the observations from the null law. -/
theorem obs_kl (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    klDiv (obsLaw π h ρ n s) (nullLaw π E n) = ENNReal.ofReal (At ch ρ n (sst E s)) := by
  rw [obs_eq ch hρ n hs, ← dat_inf ch hρ]
  exact Ex.law_kl _ hρ

end Full
