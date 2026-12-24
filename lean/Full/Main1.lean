import Full.Rep0
/-! **Gaussian replacement and prediction** (Theorem 1), stated for the sample itself.

`v` is uniform on the unit sphere of `ℝ^d`, the pairs `(M_i, G_i)` are independent with the law `markLaw π h`, the `Z_i` are independent standard Gaussian vectors, and the data are the
marks `M_i` and the rows `X_i = G_i v + (Z_i - ⟪Z_i, v⟫ v)`. The number of rows `n` tends to infinity and `d / n` tends to `l = u² > 0`. The number `p` is the unique maximizer of
`Ψ(q) + (l / 2) (q + log (1 - q))` on `[0, 1)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ}

theorem pi_two {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} {κ : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {φ : X × Y → Z} (mφ : Measurable φ) :
    ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => κ)).map (fun q i => φ (q.1 i, q.2 i)) = Measure.pi fun _ : Fin n => (μ.prod κ).map φ := by
  have : IsProbabilityMeasure ((μ.prod κ).map φ) := Measure.isProbabilityMeasure_map mφ.aemeasurable
  have b1 := Measure.pi_map_pi (μ := fun _ : Fin n => μ.prod κ) (f := fun _ => φ) fun _ => mφ.aemeasurable
  have b2 := (measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => μ) (fun _ => κ)).symm
  have m1 : Measurable fun (x : Fin n → X × Y) i => φ (x i) := measurable_pi_lambda _ fun i => mφ.comp (measurable_pi_apply i)
  rw [← b1, ← b2.map_eq, Measure.map_map m1 b2.measurable]
  rfl

/-- The sample as a function of the direction, the pairs `(M_i, G_i)` and the Gaussian vectors. -/
def smf (q : Ed d × ((Fin n → S × ℝ) × (Fin n → Ed d))) : Ed d × (Fin n → S × Ed d) :=
  (q.1, fun i => ((q.2.1 i).1, (q.2.1 i).2 • q.1 + (q.2.2 i - ⟪q.2.2 i, q.1⟫ • q.1)))

/-- **Joint law of the direction and the sample.** -/
def smp (π : Measure S) (h : S → ℝ → ℝ) (d n : ℕ) : Measure (Ed d × (Fin n → S × Ed d)) :=
  ((sphU (Ed d)).prod ((Measure.pi fun _ : Fin n => markLaw π h).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d)))).map smf

/-- **The posterior law of the direction**: the uniform law reweighted by the likelihood `∏ h_{M_i}(⟪X_i, v⟫)`. -/
def pst (ch : Chan π h) (d n : ℕ) (x : Fin n → S × Ed d) : Measure (Ed d) := dp ch (sphU (Ed d)) n 0 (x, 0)

theorem smf_meas : Measurable (smf : Ed d × ((Fin n → S × ℝ) × (Fin n → Ed d)) → _) := by unfold smf; fun_prop

theorem rt_pi (ch : Chan π h) {v : Ed d} (hv : ‖v‖ = 1) : ((Measure.pi fun _ : Fin n => markLaw π h).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d))).map (fun q => (smf (v, q)).2) = Measure.pi fun _ : Fin n => rt ch v := by
  have := mark_prob ch
  have m : Measurable fun p : (S × ℝ) × Ed d => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v)) := by fun_prop
  have a := pi_two (n := n) (μ := markLaw π h) (κ := stdGaussian (Ed d)) m
  have b : ((markLaw π h).prod (stdGaussian (Ed d))).map (fun p => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v))) = rt ch v := row_eq ch hv
  rw [b] at a
  exact a

theorem smp_lint [Nontrivial (Ed d)] (ch : Chan π h) {F : Ed d × (Fin n → S × Ed d) → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(smp π h d n) = ∫⁻ v, ∫⁻ x, F (v, x) ∂(Measure.pi fun _ : Fin n => rt ch v) ∂(sphU (Ed d)) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := mark_prob ch
  have m1 : Measurable fun q : Ed d × ((Fin n → S × ℝ) × (Fin n → Ed d)) => F (smf q) := mF.comp smf_meas
  rw [smp, lintegral_map mF smf_meas, lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have m2 : Measurable fun x : Fin n → S × Ed d => F (v, x) := mF.comp measurable_prodMk_left
  have m3 : Measurable fun q : (Fin n → S × ℝ) × (Fin n → Ed d) => (smf (v, q)).2 := measurable_snd.comp (smf_meas.comp measurable_prodMk_left)
  simp only
  rw [← rt_pi ch hv, lintegral_map m2 m3]; rfl

/-- The sample with an independent Gaussian vector. -/
theorem smp_jd [Nontrivial (Ed d)] (ch : Chan π h) : IsProbabilityMeasure (smp π h d n) ∧ ((smp π h d n).prod (stdGaussian (Ed d))).map (fun q => (q.1.1, (q.1.2, q.2))) = jd ch (sphU (Ed d)) n 0 := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := mark_prob ch
  have ps : IsProbabilityMeasure (smp π h d n) := Measure.isProbabilityMeasure_map smf_meas.aemeasurable
  refine ⟨ps, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have m1 : Measurable fun q : (Ed d × (Fin n → S × Ed d)) × Ed d => (q.1.1, (q.1.2, q.2)) := by fun_prop
  have m2 : Measurable fun q : (Ed d × (Fin n → S × Ed d)) × Ed d => F (q.1.1, (q.1.2, q.2)) := mF.comp m1
  rw [lintegral_map mF m1, lintegral_prod _ m2.aemeasurable, smp_lint ch m2.lintegral_prod_right', jd_lint ch hρ n 0 mF]
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have := rt_prob ch hv
  have m3 : Measurable fun q : (Fin n → S × Ed d) × Ed d => F (v, q) := mF.comp measurable_prodMk_left
  simp only
  rw [st_zero, lintegral_prod _ m3.aemeasurable]

/-- The data with an independent Gaussian vector. -/
theorem smp_dl [Nontrivial (Ed d)] (ch : Chan π h) : ((smp π h d n).map Prod.snd).prod (stdGaussian (Ed d)) = dl ch (sphU (Ed d)) n 0 := by
  have hρ := sphU_sph (E := Ed d)
  obtain ⟨ps, e⟩ := smp_jd (d := d) (n := n) ch
  have a := Measure.map_prod_map (smp π h d n) (stdGaussian (Ed d)) (f := Prod.snd) (g := id) measurable_snd measurable_id
  rw [Measure.map_id] at a
  rw [a, ← jd_snd ch hρ n 0, ← e, Measure.map_map measurable_snd (by fun_prop)]; rfl

/-- **`pst` is the conditional law of the direction given the sample.** -/
theorem pst_cond [Nontrivial (Ed d)] (ch : Chan π h) : (∀ x, Sph (pst ch d n x)) ∧ ∀ F : Ed d × (Fin n → S × Ed d) → ℝ≥0∞, Measurable F →
    ∫⁻ q, F q ∂(smp π h d n) = ∫⁻ q, ∫⁻ v, F (v, q.2) ∂(pst ch d n q.2) ∂(smp π h d n) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  refine ⟨fun x => dp_sph ch n 0 hρ _, fun F mF => ?_⟩
  obtain ⟨ps, e⟩ := smp_jd (d := d) (n := n) ch
  have := kp_mk ch hρ n 0
  have m1 : Measurable fun q : (Ed d × (Fin n → S × Ed d)) × Ed d => (q.1.1, (q.1.2, q.2)) := by fun_prop
  have pr (G : Ed d × (Fin n → S × Ed d) → ℝ≥0∞) (mG : Measurable G) : ∫⁻ q, G q ∂(smp π h d n) = ∫⁻ q, G (q.1, q.2.1) ∂(jd ch (sphU (Ed d)) n 0) := by
    have m2 : Measurable fun q : Ed d × Dt S (Ed d) n => G (q.1, q.2.1) := mG.comp (by fun_prop)
    have m3 : Measurable fun q : (Ed d × (Fin n → S × Ed d)) × Ed d => G q.1 := mG.comp measurable_fst
    rw [← e, lintegral_map m2 m1]
    change _ = ∫⁻ q : (Ed d × (Fin n → S × Ed d)) × Ed d, G q.1 ∂((smp π h d n).prod (stdGaussian (Ed d)))
    rw [lintegral_prod _ m3.aemeasurable]; simp
  let κ : Kernel (Fin n → S × Ed d) (Ed d) := (kp ch (sphU (Ed d)) n 0).comap (fun x => (x, 0)) (by fun_prop)
  have mI : Measurable fun q : Ed d × (Fin n → S × Ed d) => ∫⁻ v, F (v, q.2) ∂(pst ch d n q.2) := by
    have : Measurable fun x => ∫⁻ v, F (v, x) ∂(κ x) := (mF.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ)
    exact this.comp measurable_snd
  have m2 : Measurable fun q : Ed d × Dt S (Ed d) n => F (q.1, q.2.1) := mF.comp (by fun_prop)
  rw [pr F mF, pr _ mI, jd_po ch hρ n 0 m2]
  have m4 : Measurable fun ω : Dt S (Ed d) n => ∫⁻ v, F (v, ω.1) ∂(pst ch d n ω.1) := mI.comp (by fun_prop : Measurable fun ω : Dt S (Ed d) n => ((0 : Ed d), ω.1))
  have k : ∫⁻ q, ∫⁻ v, F (v, q.2.1) ∂(pst ch d n q.2.1) ∂(jd ch (sphU (Ed d)) n 0) = ∫⁻ ω, ∫⁻ v, F (v, ω.1) ∂(pst ch d n ω.1) ∂(dl ch (sphU (Ed d)) n 0) := by
    rw [← jd_snd ch hρ n 0]; exact (lintegral_map m4 measurable_snd).symm
  rw [k]
  exact lintegral_congr fun ω => by rw [pst, dp_nz ch _ ω.1 0 ω.2]

open Classical in
/-- **The fitted axis**: the normalized posterior mean if some conditional law of the scalar is not symmetric. If all are symmetric it is uniform on the unit sphere of the top
eigenspace of the posterior second moment, drawn as the normalized projection of the independent standard Gaussian vector `g`. -/
def axis (ch : Chan π h) (d n : ℕ) (x : Fin n → S × Ed d) (g : Ed d) : Ed d :=
  if Sy π h then dr (Pt (Am (pst ch d n x)) g) else dr (∫ v, v ∂(pst ch d n x))

theorem axis_eq (ch : Chan π h) (x : Fin n → S × Ed d) (g : Ed d) : axis ch d n x g = ax ch d n (x, g) := by
  unfold axis ax pst dm mn
  rw [dp_nz ch _ x 0 g]

/-- **Theorem 1 for `p > 0`.** With probability tending to one: the sample, in Frobenius norm divided by `√n`, the axis and the marks agree up to `ε` with the Gaussian reference
`z e₀ᵀ + P_f^⊥ W P_{e₀}^⊥` in a coupling, the posterior second moment is `p e eᵀ` up to `ε` in squared Frobenius norm, and every unit vector `w` computed from the data and independent
randomness has product `√p ⟪w, e⟫` with the direction, oriented towards `e` for a symmetric channel. -/
theorem theorem1_pos [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (∃ Γ : Measure (((Fin k.2 → S × Ed k.1) × Ed k.1) × Rf S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧
      Γ.map Prod.fst = ((smp π h k.1 k.2).map Prod.snd).prod (stdGaussian (Ed k.1)) ∧
      Γ.map Prod.snd = (sphU (Ed k.1)).prod ((Measure.pi fun _ : Fin k.2 => nv π h p).prod (Measure.pi fun _ : Fin k.2 => stdGaussian (Ed k.1))) ∧
      Γ {q | ¬ Ng ε q.1.1 (axis ch k.1 k.2 q.1.1 q.1.2) q.2} ≤ ENNReal.ofReal ε) ∧
    ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))) {q | ¬ (‖axis ch k.1 k.2 q.1.2 q.2‖ = 1 ∧
      ∑ i, ∑ j, ((∫ v, v i * v j ∂(pst ch k.1 k.2 q.1.2)) - p * (axis ch k.1 k.2 q.1.2 q.2 i * axis ch k.1 k.2 q.1.2 q.2 j)) ^ 2 ≤ ε)} ≤ ENNReal.ofReal ε ∧
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (w : ((Fin k.2 → S × Ed k.1) × Ed k.1) × Ξ → Ed k.1), Measurable w → (∀ x, ‖w x‖ = 1) →
      (((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))).prod κ) {q | ε < |⟪w ((q.1.1.2, q.1.2), q.2), og π h (axis ch k.1 k.2 q.1.1.2 q.1.2) q.1.1.1⟫ -
        √p * ⟪w ((q.1.1.2, q.1.2), q.2), axis ch k.1 k.2 q.1.1.2 q.1.2⟫|} ≤ ENNReal.ofReal ε := by
  filter_upwards [rep_pos ch hl hu hp hε, (Rg.dim hl).eventually_ge_atTop 1] with k hk d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  obtain ⟨⟨Γ, a1, a2, a3, a4⟩, ⟨G, mG, hG, gG⟩, H⟩ := hk
  obtain ⟨ps, e⟩ := smp_jd (d := k.1) (n := k.2) ch
  have m1 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ed k.1 => (q.1.1, (q.1.2, q.2)) := by fun_prop
  refine ⟨⟨Γ, a1, a2.trans (smp_dl ch).symm, a3, ?_⟩, ?_, fun Ξ _ κ _ w mw hw => ?_⟩
  · simp only [axis_eq]; exact a4
  · refine (measure_mono (t := (fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ed k.1 => (q.1.1, (q.1.2, q.2))) ⁻¹' G) fun q hq => ?_).trans ?_
    · by_contra hc
      have b := hG _ hc
      refine hq ⟨by rw [axis_eq]; exact b.one, ?_⟩
      have := b.mom
      rw [dp_nz ch _ q.1.2 q.2 0] at this
      simp only [axis_eq]; exact this
    · rw [← Measure.map_apply m1 mG, e]; exact gG
  · have c := Measure.map_prod_map ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))) κ (g := id) m1 measurable_id
    rw [e, Measure.map_id] at c
    have b := H Ξ κ w mw hw
    rw [c] at b
    refine le_trans ?_ ((Measure.le_map_apply (m1.prodMap measurable_id).aemeasurable _).trans b)
    simp only [axis_eq]; exact le_rfl

/-- **Theorem 1 for `p = 0`.** The sample agrees in a coupling with independent marks and a Gaussian matrix, the posterior second moment vanishes in Frobenius norm and so does the product
of the direction with every unit vector computed from the data and independent randomness. -/
theorem theorem1_zero [MeasurableEq S] (ch : Chan π h) (hm : ∀ m, ∫ x, h m x ∂g1 = 1) (hl : 0 < l) (hu : Uni (Psi π h) l 0) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (∃ Γ : Measure ((Fin k.2 → S × Ed k.1) × (Fin k.2 → S × Ed k.1)), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = (smp π h k.1 k.2).map Prod.snd ∧
      Γ.map Prod.snd = (Measure.pi fun _ : Fin k.2 => π.prod (stdGaussian (Ed k.1))) ∧
      Γ {q | ¬ (∑ i, ‖(q.1 i).2 - (q.2 i).2‖ ^ 2 ≤ ε * k.2 ∧ ∃ N : Finset (Fin k.2), (∀ i, i ∉ N → (q.1 i).1 = (q.2 i).1) ∧ (N.card : ℝ) ≤ ε * k.2)} ≤ ENNReal.ofReal ε) ∧
    (smp π h k.1 k.2) {q | ε < ∑ i, ∑ j, (∫ v, v i * v j ∂(pst ch k.1 k.2 q.2)) ^ 2} ≤ ENNReal.ofReal ε ∧
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (w : (Fin k.2 → S × Ed k.1) × Ξ → Ed k.1), Measurable w → (∀ x, ‖w x‖ = 1) →
      ((smp π h k.1 k.2).prod κ) {q | ε < |⟪w (q.1.2, q.2), q.1.1⟫|} ≤ ENNReal.ofReal ε := by
  have := ch.prob
  have hz : Psi π h 0 = 0 := by
    have e (m : S) : gm (h m) 0 0 = 1 := by
      rw [← hm m]; unfold gm; simp
    simp [Psi, e, klFun_one]
  filter_upwards [rep_zero ch hl hu hz hε, (Rg.dim hl).eventually_ge_atTop 1] with k hk d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  obtain ⟨⟨Γ, a1, a2, a3, a4⟩, a5, H⟩ := hk
  obtain ⟨ps, e⟩ := smp_jd (d := k.1) (n := k.2) ch
  have m1 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ed k.1 => (q.1.1, (q.1.2, q.2)) := by fun_prop
  have pX : IsProbabilityMeasure ((smp π h k.1 k.2).map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have e1 : (dl ch (sphU (Ed k.1)) k.2 0).map Prod.fst = (smp π h k.1 k.2).map Prod.snd := by rw [← smp_dl ch, Measure.map_fst_prod]; simp
  have e2 : (nullLaw π (Ed k.1) k.2).map Prod.fst = Measure.pi fun _ : Fin k.2 => π.prod (stdGaussian (Ed k.1)) := by rw [nullLaw, Measure.map_fst_prod]; simp
  have mP : Measurable (Prod.map Prod.fst Prod.fst : Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2 → (Fin k.2 → S × Ed k.1) × (Fin k.2 → S × Ed k.1)) := measurable_fst.prodMap measurable_fst
  refine ⟨⟨Γ.map (Prod.map Prod.fst Prod.fst), Measure.isProbabilityMeasure_map mP.aemeasurable, ?_, ?_, ?_⟩, ?_, fun Ξ _ κ _ w mw hw => ?_⟩
  · rw [Measure.map_map measurable_fst mP, ← e1, ← a2, Measure.map_map measurable_fst measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd mP, ← e2, ← a3, Measure.map_map measurable_fst measurable_snd]; rfl
  · have mE : MeasurableSet {q : (Fin k.2 → S × Ed k.1) × (Fin k.2 → S × Ed k.1) | ¬ (∑ i, ‖(q.1 i).2 - (q.2 i).2‖ ^ 2 ≤ ε * k.2 ∧ ∃ N : Finset (Fin k.2), (∀ i, i ∉ N → (q.1 i).1 = (q.2 i).1) ∧ (N.card : ℝ) ≤ ε * k.2)} := by
      have mr : Measurable fun q : (Fin k.2 → S × Ed k.1) × (Fin k.2 → S × Ed k.1) => ∑ i, ‖(q.1 i).2 - (q.2 i).2‖ ^ 2 := by fun_prop
      refine MeasurableSet.compl (MeasurableSet.inter (measurableSet_le mr measurable_const) ?_)
      exact marks_meas (f := fun q : (Fin k.2 → S × Ed k.1) × (Fin k.2 → S × Ed k.1) => fun i => (q.1 i).1) (g := fun q i => (q.2 i).1) (by fun_prop) (by fun_prop) (ε * k.2)
    rw [Measure.map_apply mP mE]
    refine (measure_mono (t := {q | ¬ Nc ε q.1 q.2}) fun q hq hN => ?_).trans a4
    exact hq ⟨hN.rows, hN.marks⟩
  · have m2 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ed k.1 => (q.1.2, q.2) := by fun_prop
    have f1 : ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))).map (fun q => (q.1.2, q.2)) = dl ch (sphU (Ed k.1)) k.2 0 := by
      rw [← jd_snd ch hρ k.2 0, ← e, Measure.map_map measurable_snd m1]; rfl
    have f2 : ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))).map Prod.fst = smp π h k.1 k.2 := by rw [Measure.map_fst_prod]; simp
    have b := (Measure.le_map_apply m2.aemeasurable _).trans (f1.le _ |>.trans a5)
    refine le_trans (le_of_eq ?_) b
    have mS : MeasurableSet {q : Ed k.1 × (Fin k.2 → S × Ed k.1) | ε < ∑ i, ∑ j, (∫ v, v i * v j ∂(pst ch k.1 k.2 q.2)) ^ 2} := by
      have a : Measurable fun q : Ed k.1 × (Fin k.2 → S × Ed k.1) => fr 0 (dp ch (sphU (Ed k.1)) k.2 0 (q.2, 0)) 0 := (fr0_meas ch hρ).comp (by fun_prop)
      have a' : Measurable fun q : Ed k.1 × (Fin k.2 → S × Ed k.1) => ∑ i, ∑ j, (∫ v, v i * v j ∂(pst ch k.1 k.2 q.2)) ^ 2 := by simpa [fr, mo, pst] using a
      exact measurableSet_lt measurable_const a'
    conv_lhs => rw [← f2]
    rw [Measure.map_apply measurable_fst mS]
    congr 1; ext q
    have c : fr 0 (dp ch (sphU (Ed k.1)) k.2 0 (q.1.2, q.2)) 0 = ∑ i, ∑ j, (∫ v, v i * v j ∂(pst ch k.1 k.2 q.1.2)) ^ 2 := by
      rw [dp_nz ch _ q.1.2 q.2 0]; simp [fr, mo, pst]
    simp only [mem_preimage, mem_ofPred_eq, c]
  · -- the rule ignores the Gaussian vector
    have mw' : Measurable fun x : Dt S (Ed k.1) k.2 × Ξ => w (x.1.1, x.2) := mw.comp (by fun_prop)
    have b := H Ξ κ (fun x => w (x.1.1, x.2)) mw' fun x => hw _
    have c := Measure.map_prod_map ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))) κ (g := id) m1 measurable_id
    rw [e, Measure.map_id] at c
    rw [c] at b
    have b' := (Measure.le_map_apply (m1.prodMap measurable_id).aemeasurable _).trans b
    have f2 : ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))).map Prod.fst = smp π h k.1 k.2 := by rw [Measure.map_fst_prod]; simp
    have c2 := Measure.map_prod_map ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))) κ (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [f2, Measure.map_id] at c2
    have mS : MeasurableSet {q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ξ | ε < |⟪w (q.1.2, q.2), q.1.1⟫|} := by
      have m3 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ξ => w (q.1.2, q.2) := mw.comp (by fun_prop)
      have m4 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ξ => q.1.1 := by fun_prop
      have m5 : Measurable fun q : (Ed k.1 × (Fin k.2 → S × Ed k.1)) × Ξ => |⟪w (q.1.2, q.2), q.1.1⟫| := (m3.inner m4).abs
      exact measurableSet_lt measurable_const m5
    rw [c2, Measure.map_apply (measurable_fst.prodMap measurable_id) mS]
    exact b'
end Full
