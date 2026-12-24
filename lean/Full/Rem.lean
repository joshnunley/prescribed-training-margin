import Full.Ovz
/-! **Removing the side observation.** The data without side observation are the data with side observation whose side coordinate is replaced by independent noise.
The mean squared distance of posterior expectations is the difference of the mean squares. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E} {t : ℝ≥0}

theorem st_zero (v : E) : st (0 : ℝ≥0) v = stdGaussian E := by
  refine Eq.trans ((side_law (0:ℝ≥0) v) : st (0:ℝ≥0) v = _) ?_
  have e : (fun g : E => g + √((0:ℝ≥0):ℝ) • v) = id := by funext g; simp
  rw [e, Measure.map_id]

/-- Replace the side coordinate. -/
def nz (q : Dt S E n × E) : Dt S E n := (q.1.1, q.2)
theorem nz_meas : Measurable (nz : Dt S E n × E → Dt S E n) := by unfold nz; fun_prop

theorem rem_jl (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : ((jd ch ρ n t).prod (stdGaussian E)).map (fun q => (q.1.1, nz (q.1.2, q.2))) = jd ch ρ n 0 := by
  have := hρ.prob
  have := jd_prob ch hρ n t
  have m1 : Measurable fun q : (E × Dt S E n) × E => (q.1.1, nz (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) (nz_meas.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m2 : Measurable fun q : (E × Dt S E n) × E => F (q.1.1, nz (q.1.2, q.2)) := mF.comp m1
  rw [lintegral_map mF m1, lintegral_prod _ m2.aemeasurable, jd_lint ch hρ n t m2.lintegral_prod_right', jd_lint ch hρ n 0 mF]
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have := rt_prob ch hv
  have := st_prob (E := E) t hv
  have m3 : Measurable fun ω : Dt S E n => ∫⁻ g, F (v, nz (ω, g)) ∂(stdGaussian E) :=
    (m2.comp (by fun_prop : Measurable fun q : Dt S E n × E => ((v, q.1), q.2))).lintegral_prod_right'
  have m4 : Measurable fun ω : Dt S E n => F (v, ω) := mF.comp measurable_prodMk_left
  simp only
  rw [st_zero, lintegral_prod _ m3.aemeasurable, lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr fun x => ?_
  simp [nz]

theorem rem_dl (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : ((dl ch ρ n t).prod (stdGaussian E)).map nz = dl ch ρ n 0 := by
  have := hρ.prob
  have := jd_prob ch hρ n t
  have := dl_prob ch n t hρ
  have m1 : Measurable fun q : (E × Dt S E n) × E => (q.1.1, nz (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) (nz_meas.comp (by fun_prop))
  have a := Measure.map_prod_map (jd ch ρ n t) (stdGaussian E) (f := Prod.snd) (g := id) measurable_snd measurable_id
  rw [Measure.map_id, jd_snd ch hρ n t] at a
  rw [← jd_snd ch hρ n 0, ← rem_jl ch hρ n t, a, Measure.map_map nz_meas (by fun_prop), Measure.map_map measurable_snd m1]
  rfl

/-- Posterior kernel. -/
def kp (ch : Chan π h) (ρ : Measure E) [SFinite ρ] (n : ℕ) (t : ℝ≥0) : Kernel (Dt S E n) E := (dat ch E n t).pk ρ
theorem kp_mk (ch : Chan π h) (hρ : Sph ρ) [SFinite ρ] (n : ℕ) (t : ℝ≥0) : IsMarkovKernel (kp ch ρ n t) := (dat ch E n t).pk_markov hρ
theorem kp_jd (ch : Chan π h) (hρ : Sph ρ) [SFinite ρ] (n : ℕ) (t : ℝ≥0) [IsMarkovKernel (kp ch ρ n t)] [IsProbabilityMeasure (dl ch ρ n t)] : jd ch ρ n t = (dl ch ρ n t ⊗ₘ kp ch ρ n t).map Prod.swap := by
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m1 : Measurable fun q : Dt S E n × E => F q.swap := mF.comp measurable_swap
  rw [jd_po ch hρ n t mF, lintegral_map mF measurable_swap, Measure.lintegral_compProd m1]
  rfl

/-- Posterior expectation of a function of the direction. -/
def pe (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (f : E → ℝ) (ω : Dt S E n) : ℝ := ∫ v, f v ∂(dp ch ρ n t ω)

variable {f : E → ℝ}

theorem pe_meas (ch : Chan π h) (hρ : Sph ρ) (mf : Measurable f) : Measurable (pe ch ρ n t f) := by
  have := hρ.prob
  have := kp_mk ch hρ n t
  have h : StronglyMeasurable fun q : Dt S E n × E => f q.2 := (mf.comp measurable_snd).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := kp ch ρ n t)).measurable

theorem pe_le (ch : Chan π h) (hρ : Sph ρ) (hf : ∀ v, ‖v‖ = 1 → |f v| ≤ 1) (ω : Dt S E n) : |pe ch ρ n t f ω| ≤ 1 := by
  have hs := dp_sph ch n t hρ ω
  have := hs.prob
  have := norm_integral_le_of_norm_le (μ := dp ch ρ n t ω) (f := f) (integrable_const 1) (hs.nm.mono fun v hv => hf v hv)
  simpa [pe] using this

theorem jd_pe (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (mf : Measurable f) (hf : ∀ v, ‖v‖ = 1 → |f v| ≤ 1) {G : Dt S E n → ℝ} (mG : Measurable G) (hG : ∀ ω, |G ω| ≤ 1) :
    ∫ q, f q.1 * G q.2 ∂(jd ch ρ n t) = ∫ ω, pe ch ρ n t f ω * G ω ∂(dl ch ρ n t) := by
  have := hρ.prob
  have := kp_mk ch hρ n t
  have := dl_prob ch n t hρ
  have pj := jd_prob ch hρ n t
  have e := kp_jd ch hρ n t
  have mH : Measurable fun q : E × Dt S E n => f q.1 * G q.2 := (mf.comp measurable_fst).mul (mG.comp measurable_snd)
  have iH : Integrable (fun q : E × Dt S E n => f q.1 * G q.2) (jd ch ρ n t) := Integrable.of_bound mH.aestronglyMeasurable (1 * 1) ((jd_nm ch hρ n t).mono fun q hq => by
    rw [norm_mul]; exact mul_le_mul (hf _ hq) (hG _) (norm_nonneg _) zero_le_one)
  rw [e] at iH ⊢
  have i2 : Integrable (fun q : Dt S E n × E => f q.swap.1 * G q.swap.2) (dl ch ρ n t ⊗ₘ kp ch ρ n t) := (integrable_map_measure mH.aestronglyMeasurable measurable_swap.aemeasurable).mp iH
  rw [integral_map measurable_swap.aemeasurable mH.aestronglyMeasurable, Measure.integral_compProd i2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  exact integral_mul_const _ _

/-- **Orthogonality of the two conditional expectations.** -/
theorem pe_diff (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (mf : Measurable f) (hf : ∀ v, ‖v‖ = 1 → |f v| ≤ 1) :
    Integrable (fun q => (pe ch ρ n t f q.1 - pe ch ρ n 0 f (nz q)) ^ 2) ((dl ch ρ n t).prod (stdGaussian E)) ∧
    ∫ q, (pe ch ρ n t f q.1 - pe ch ρ n 0 f (nz q)) ^ 2 ∂((dl ch ρ n t).prod (stdGaussian E)) = ∫ ω, pe ch ρ n t f ω ^ 2 ∂(dl ch ρ n t) - ∫ ω, pe ch ρ n 0 f ω ^ 2 ∂(dl ch ρ n 0) := by
  have := hρ.prob
  have := jd_prob ch hρ n t
  have := dl_prob ch n t hρ
  have m1 := pe_meas (n := n) (t := t) ch hρ mf
  have m0 := pe_meas (n := n) (t := 0) ch hρ mf
  have mn' : Measurable fun q : Dt S E n × E => pe ch ρ n 0 f (nz q) := m0.comp nz_meas
  have mt' : Measurable fun q : Dt S E n × E => pe ch ρ n t f q.1 := m1.comp measurable_fst
  have b1 := pe_le (n := n) (t := t) ch hρ hf
  have b0 := pe_le (n := n) (t := 0) ch hρ hf
  have bd {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ‖a * b‖ ≤ 1 * 1 := by rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) zero_le_one
  have iA : Integrable (fun q : Dt S E n × E => pe ch ρ n t f q.1 ^ 2) ((dl ch ρ n t).prod (stdGaussian E)) :=
    Integrable.of_bound (mt'.pow_const 2).aestronglyMeasurable (1 * 1) (Eventually.of_forall fun q => by rw [sq]; exact bd (b1 _) (b1 _))
  have iB : Integrable (fun q : Dt S E n × E => pe ch ρ n 0 f (nz q) ^ 2) ((dl ch ρ n t).prod (stdGaussian E)) :=
    Integrable.of_bound (mn'.pow_const 2).aestronglyMeasurable (1 * 1) (Eventually.of_forall fun q => by rw [sq]; exact bd (b0 _) (b0 _))
  have iC : Integrable (fun q : Dt S E n × E => pe ch ρ n t f q.1 * pe ch ρ n 0 f (nz q)) ((dl ch ρ n t).prod (stdGaussian E)) :=
    Integrable.of_bound (mt'.mul mn').aestronglyMeasurable (1 * 1) (Eventually.of_forall fun q => bd (b1 _) (b0 _))
  have vA : ∫ q, pe ch ρ n t f q.1 ^ 2 ∂((dl ch ρ n t).prod (stdGaussian E)) = ∫ ω, pe ch ρ n t f ω ^ 2 ∂(dl ch ρ n t) := by
    rw [integral_fun_fst (f := fun ω => pe ch ρ n t f ω ^ 2)]; simp
  have vB : ∫ q, pe ch ρ n 0 f (nz q) ^ 2 ∂((dl ch ρ n t).prod (stdGaussian E)) = ∫ ω, pe ch ρ n 0 f ω ^ 2 ∂(dl ch ρ n 0) := by
    rw [← rem_dl ch hρ n t]; exact (integral_map nz_meas.aemeasurable (m0.pow_const 2).aestronglyMeasurable).symm
  have vC : ∫ q, pe ch ρ n t f q.1 * pe ch ρ n 0 f (nz q) ∂((dl ch ρ n t).prod (stdGaussian E)) = ∫ ω, pe ch ρ n 0 f ω ^ 2 ∂(dl ch ρ n 0) := by
    rw [integral_prod_symm _ iC]
    have c1 (g : E) : ∫ ω, pe ch ρ n t f ω * pe ch ρ n 0 f (nz (ω, g)) ∂(dl ch ρ n t) = ∫ q, f q.1 * pe ch ρ n 0 f (nz (q.2, g)) ∂(jd ch ρ n t) :=
      (jd_pe ch hρ n t mf hf (G := fun ω => pe ch ρ n 0 f (nz (ω, g))) (mn'.comp (by fun_prop : Measurable fun ω : Dt S E n => (ω, g))) fun ω => b0 _).symm
    simp_rw [c1]
    have mj : Measurable fun q : (E × Dt S E n) × E => f q.1.1 * pe ch ρ n 0 f (nz (q.1.2, q.2)) := (mf.comp (by fun_prop)).mul (mn'.comp (by fun_prop : Measurable fun q : (E × Dt S E n) × E => (q.1.2, q.2)))
    have ij : Integrable (fun q : (E × Dt S E n) × E => f q.1.1 * pe ch ρ n 0 f (nz (q.1.2, q.2))) ((jd ch ρ n t).prod (stdGaussian E)) := by
      have h1 : ∀ᵐ q ∂((jd ch ρ n t).prod (stdGaussian E)), ‖q.1.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae (jd_nm ch hρ n t)
      exact Integrable.of_bound mj.aestronglyMeasurable (1 * 1) (h1.mono fun q hq => bd (hf _ hq) (b0 _))
    rw [← integral_prod_symm _ ij]
    have m5 : Measurable fun q : (E × Dt S E n) × E => (q.1.1, nz (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) (nz_meas.comp (by fun_prop))
    have m6 : Measurable fun q : E × Dt S E n => f q.1 * pe ch ρ n 0 f q.2 := (mf.comp measurable_fst).mul (m0.comp measurable_snd)
    have c2 := integral_map (μ := (jd ch ρ n t).prod (stdGaussian E)) m5.aemeasurable m6.aestronglyMeasurable
    rw [rem_jl ch hρ n t] at c2
    rw [← c2, jd_pe ch hρ n 0 mf hf m0 b0]
    exact integral_congr_ae (Eventually.of_forall fun ω => (sq _).symm)
  have ex (q : Dt S E n × E) : (pe ch ρ n t f q.1 - pe ch ρ n 0 f (nz q)) ^ 2 = pe ch ρ n t f q.1 ^ 2 - 2 * (pe ch ρ n t f q.1 * pe ch ρ n 0 f (nz q)) + pe ch ρ n 0 f (nz q) ^ 2 := by ring
  simp_rw [ex]
  have iD : Integrable (fun q : Dt S E n × E => pe ch ρ n t f q.1 ^ 2 - 2 * (pe ch ρ n t f q.1 * pe ch ρ n 0 f (nz q))) ((dl ch ρ n t).prod (stdGaussian E)) := iA.sub (iC.const_mul 2)
  refine ⟨iD.add iB, ?_⟩
  rw [integral_add iD iB, integral_sub iA (iC.const_mul 2), integral_const_mul, vA, vB, vC]; ring

section
variable {d : ℕ}
/-- Entries of the second moment matrix. -/
def mo (σ : Measure (Ed d)) (i j : Fin d) : ℝ := ∫ v, v i * v j ∂σ

theorem ed_inner (v w : Ed d) : ⟪v, w⟫ = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem ed_abs (v : Ed d) (i : Fin d) : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i

theorem mo_int {σ : Measure (Ed d)} (hσ : Sph σ) (i j : Fin d) : Integrable (fun v : Ed d => v i * v j) σ := by
  have := hσ.prob
  exact Integrable.of_bound (by fun_prop) (1 * 1) (hσ.nm.mono fun v hv => by
    rw [norm_mul]; exact mul_le_mul ((ed_abs v i).trans hv.le) ((ed_abs v j).trans hv.le) (norm_nonneg _) zero_le_one)

/-- Inner product of two second moment matrices. -/
theorem mo_two {σ τ : Measure (Ed d)} (hσ : Sph σ) (hτ : Sph τ) : ∑ i, ∑ j, mo σ i j * mo τ i j = ∫ q, ⟪q.1, q.2⟫ ^ 2 ∂(σ.prod τ) := by
  have := hσ.prob
  have := hτ.prob
  have e (q : Ed d × Ed d) : ⟪q.1, q.2⟫ ^ 2 = ∑ i, ∑ j, (q.1 i * q.1 j) * (q.2 i * q.2 j) := by
    rw [ed_inner, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have i1 (i j : Fin d) : Integrable (fun q : Ed d × Ed d => (q.1 i * q.1 j) * (q.2 i * q.2 j)) (σ.prod τ) := (mo_int hσ i j).mul_prod (mo_int hτ i j)
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j]
  exact Finset.sum_congr rfl fun j _ => (integral_prod_mul (fun v : Ed d => v i * v j) fun v : Ed d => v i * v j).symm

/-- Squared Frobenius distance of the second moment from `p e eᵀ`. -/
def fr (p : ℝ) (σ : Measure (Ed d)) (e : Ed d) : ℝ := ∑ i, ∑ j, (mo σ i j - p * (e i * e j)) ^ 2
/-- Squared Frobenius distance of two second moments. -/
def fd (σ τ : Measure (Ed d)) : ℝ := ∑ i, ∑ j, (mo σ i j - mo τ i j) ^ 2

theorem mo_vec {σ : Measure (Ed d)} (hσ : Sph σ) (e : Ed d) : ∑ i, ∑ j, mo σ i j * (e i * e j) = ∫ v, ⟪v, e⟫ ^ 2 ∂σ := by
  have e1 (v : Ed d) : ⟪v, e⟫ ^ 2 = ∑ i, ∑ j, (v i * v j) * (e i * e j) := by
    rw [ed_inner, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (mo_int hσ i j).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (mo_int hσ i j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

theorem vec_sq (e : Ed d) : ∑ i, ∑ j, (e i * e j) ^ 2 = (‖e‖ ^ 2) ^ 2 := by
  have : ‖e‖ ^ 2 = ∑ i, e i * e i := by rw [← real_inner_self_eq_norm_sq, ed_inner]
  rw [this, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem fr_eq {σ : Measure (Ed d)} (hσ : Sph σ) (p : ℝ) (e : Ed d) : fr p σ e = oG (fun r => r ^ 2) σ - 2 * p * ∫ v, ⟪v, e⟫ ^ 2 ∂σ + p ^ 2 * (‖e‖ ^ 2) ^ 2 := by
  have a : fr p σ e = ∑ i, ∑ j, mo σ i j * mo σ i j - 2 * p * ∑ i, ∑ j, mo σ i j * (e i * e j) + p ^ 2 * ∑ i, ∑ j, (e i * e j) ^ 2 := by
    simp only [fr, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [a, mo_two hσ hσ, mo_vec hσ, vec_sq]; rfl

/-- **Change of the second moment when the side observation is removed.** -/
theorem fd_eq (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    Mb ((dl ch ρ n t).prod (stdGaussian (Ed d))) (fun q => fd (dp ch ρ n t q.1) (dp ch ρ n 0 (nz q))) ((ex ch (Ed d) n t).av (oG fun r => r ^ 2) ρ - (ex ch (Ed d) n 0).av (oG fun r => r ^ 2) ρ) := by
  have hf (i j : Fin d) (v : Ed d) (hv : ‖v‖ = 1) : |v i * v j| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul ((ed_abs v i).trans hv.le) ((ed_abs v j).trans hv.le) (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have mf (i j : Fin d) : Measurable fun v : Ed d => v i * v j := by fun_prop
  have H (i j : Fin d) := pe_diff ch hρ n t (mf i j) (hf i j)
  have ob : Obs (E := Ed d) (oG fun r => r ^ 2) := oG_obs (by fun_prop) (B := 1) fun r hr => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr)
  have T (s : ℝ≥0) : ∑ i, ∑ j, ∫ ω, pe ch ρ n s (fun v => v i * v j) ω ^ 2 ∂(dl ch ρ n s) = (ex ch (Ed d) n s).av (oG fun r => r ^ 2) ρ := by
    have := dl_prob ch n s hρ
    have iq (i j : Fin d) : Integrable (fun ω => pe ch ρ n s (fun v => v i * v j) ω ^ 2) (dl ch ρ n s) :=
      Integrable.of_bound ((pe_meas ch hρ (mf i j)).pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (pe_le ch hρ (hf i j) ω))
    rw [ex_dat ch hρ n s ob]
    simp_rw [← integral_finsetSum _ fun j _ => iq _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iq i j]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    refine Eq.trans ?_ (mo_two (dp_sph ch n s hρ ω) (dp_sph ch n s hρ ω))
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (H i j).1, le_of_eq ?_⟩
  rw [← T t, ← T 0]
  have e : ∫ q, fd (dp ch ρ n t q.1) (dp ch ρ n 0 (nz q)) ∂((dl ch ρ n t).prod (stdGaussian (Ed d))) =
      ∫ q, ∑ i, ∑ j, (pe ch ρ n t (fun v => v i * v j) q.1 - pe ch ρ n 0 (fun v => v i * v j) (nz q)) ^ 2 ∂((dl ch ρ n t).prod (stdGaussian (Ed d))) := rfl
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (H i j).1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (H i j).1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (H i j).2

/-- **Change of the posterior mean when the side observation is removed.** -/
theorem md_eq (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    Mb ((dl ch ρ n t).prod (stdGaussian (Ed d))) (fun q => ‖dm ch ρ n t q.1 - dm ch ρ n 0 (nz q)‖ ^ 2) (qt ch ρ n t - qt ch ρ n 0) := by
  have hf (i : Fin d) (v : Ed d) (hv : ‖v‖ = 1) : |v i| ≤ 1 := (ed_abs v i).trans hv.le
  have mf (i : Fin d) : Measurable fun v : Ed d => v i := by fun_prop
  have H (i : Fin d) := pe_diff ch hρ n t (mf i) (hf i)
  have pm (s : ℝ≥0) (ω : Dt S (Ed d) n) (i : Fin d) : dm ch ρ n s ω i = pe ch ρ n s (fun v => v i) ω := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (dp_sph ch n s hρ ω).ball.id_int
    exact this.symm
  have ns (x : Ed d) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have T (s : ℝ≥0) : ∑ i, ∫ ω, pe ch ρ n s (fun v => v i) ω ^ 2 ∂(dl ch ρ n s) = qt ch ρ n s := by
    have := dl_prob ch n s hρ
    have iq (i : Fin d) : Integrable (fun ω => pe ch ρ n s (fun v => v i) ω ^ 2) (dl ch ρ n s) :=
      Integrable.of_bound ((pe_meas ch hρ (mf i)).pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (pe_le ch hρ (hf i) ω))
    rw [← integral_finsetSum _ fun i _ => iq i, ← dm_sq ch hρ n s]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp_rw [ns, pm]
  have e (q : Dt S (Ed d) n × Ed d) : ‖dm ch ρ n t q.1 - dm ch ρ n 0 (nz q)‖ ^ 2 = ∑ i, (pe ch ρ n t (fun v => v i) q.1 - pe ch ρ n 0 (fun v => v i) (nz q)) ^ 2 := by
    rw [ns]; exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply, pm, pm]
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => (H i).1, le_of_eq ?_⟩
  rw [← T t, ← T 0, integral_finsetSum _ fun i _ => (H i).1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (H i).2
end
end Full
