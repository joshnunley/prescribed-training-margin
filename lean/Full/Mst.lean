import Full.Flag
/-! Data built from independent rows of a common space, and the comparison of two channels with a common part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {S' : Type} [MeasurableSpace S'] {π' : Measure S'} {h' : S' → ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E}
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Common space of a direction, independent rows and Gaussian noise. -/
def Ms (ρ : Measure E) (B : Measure Y) (n : ℕ) : Measure (E × ((Fin n → Y) × E)) := ρ.prod ((Measure.pi fun _ : Fin n => B).prod (stdGaussian E))

instance [IsProbabilityMeasure ρ] {B : Measure Y} [IsProbabilityMeasure B] : IsProbabilityMeasure (Ms ρ B n) := by unfold Ms; infer_instance

/-- Data and extra noise read off from the common space. -/
def rd (T : E → Y → (S × E) × X) (t : ℝ≥0) (q : E × ((Fin n → Y) × E)) : Dt S E n × (Fin n → X) :=
  ((fun i => (T q.1 (q.2.1 i)).1, q.2.2 + √t • q.1), fun i => (T q.1 (q.2.1 i)).2)

theorem rd_meas {T : E → Y → (S × E) × X} (mT : Measurable (Function.uncurry T)) (t : ℝ≥0) : Measurable (rd T t : E × ((Fin n → Y) × E) → _) := by
  have m1 (i : Fin n) : Measurable fun q : E × ((Fin n → Y) × E) => T q.1 (q.2.1 i) := mT.comp (by fun_prop : Measurable fun q : E × ((Fin n → Y) × E) => (q.1, q.2.1 i))
  exact ((measurable_pi_lambda _ fun i => (m1 i).fst).prodMk (by fun_prop)).prodMk (measurable_pi_lambda _ fun i => (m1 i).snd)

theorem rt_eq (ch : Chan π h) {v : E} (hv : ‖v‖ = 1) : rowLaw π h v = rt ch v := row_eq ch hv
theorem st_eq (t : ℝ≥0) (v : E) : (stdGaussian E).map (fun g => g + √t • v) = st t v := (side_law t v).symm

/-- **Law of the data read off from the common space.** -/
theorem rd_law (ch : Chan π h) (hρ : Sph ρ) {B : Measure Y} [IsProbabilityMeasure B] {κ : Measure X} [IsProbabilityMeasure κ] {T : E → Y → (S × E) × X} (mT : Measurable (Function.uncurry T))
    (hT : ∀ v : E, ‖v‖ = 1 → B.map (T v) = (rt ch v).prod κ) (t : ℝ≥0) :
    (Ms ρ B n).map (rd T t) = (dl ch ρ n t).prod (Measure.pi fun _ : Fin n => κ) := by
  have := hρ.prob
  have := dl_prob ch n t hρ
  set K := Measure.pi fun _ : Fin n => κ with hK
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have mr := rd_meas (n := n) mT t
  have m1 : Measurable fun q : E × ((Fin n → Y) × E) => F (rd T t q) := mF.comp mr
  have m2 : Measurable fun ω : Dt S E n => ∫⁻ ξ, F (ω, ξ) ∂K := mF.lintegral_prod_right'
  have m2' : Measurable fun q : E × Dt S E n => ∫⁻ ξ, F (q.2, ξ) ∂K := m2.comp measurable_snd
  have e1 : ∫⁻ ω, (∫⁻ ξ, F (ω, ξ) ∂K) ∂(dl ch ρ n t) = ∫⁻ q, (∫⁻ ξ, F (q.2, ξ) ∂K) ∂(jd ch ρ n t) := by
    rw [← jd_snd ch hρ n t]; exact lintegral_map m2 measurable_snd
  rw [lintegral_map mF mr, Ms, lintegral_prod _ m1.aemeasurable, lintegral_prod _ mF.aemeasurable, e1, jd_lint ch hρ n t m2']
  refine lintegral_congr_ae (hρ.nm.mono fun v hv => ?_)
  have p1 := rt_prob ch hv
  have p2 := st_prob (E := E) t hv
  have mTv : Measurable (T v) := mT.comp measurable_prodMk_left
  -- rows
  have e2 : ((Measure.pi fun _ : Fin n => rt ch v).prod K) = (Measure.pi fun _ : Fin n => B).map fun y => (fun i => (T v (y i)).1, fun i => (T v (y i)).2) := by
    have := Measure.isProbabilityMeasure_map (μ := B) mTv.aemeasurable
    have b1 := Measure.pi_map_pi (μ := fun _ : Fin n => B) (f := fun _ => T v) fun _ => mTv.aemeasurable
    have b2 := measurePreserving_arrowProdEquivProdArrow (S × E) X (Fin n) (fun _ => rt ch v) (fun _ => κ)
    have m3 : Measurable fun (y : Fin n → Y) i => T v (y i) := measurable_pi_lambda _ fun i => mTv.comp (measurable_pi_apply i)
    rw [hK, ← b2.map_eq]
    have b3 : (Measure.pi fun _ : Fin n => (rt ch v).prod κ) = (Measure.pi fun _ : Fin n => B).map fun y i => T v (y i) := by rw [b1, hT v hv]
    rw [b3, Measure.map_map b2.measurable m3]
    rfl
  have m4 : Measurable fun y : Fin n → Y => ((fun i => (T v (y i)).1 : Fin n → S × E), (fun i => (T v (y i)).2 : Fin n → X)) :=
    (measurable_pi_lambda _ fun i => (mTv.comp (measurable_pi_apply i)).fst).prodMk (measurable_pi_lambda _ fun i => (mTv.comp (measurable_pi_apply i)).snd)
  have m5 : Measurable fun q : (Fin n → S × E) × (Fin n → X) => ∫⁻ g, F ((q.1, g), q.2) ∂(st t v) :=
    (mF.comp (by fun_prop : Measurable fun q : ((Fin n → S × E) × (Fin n → X)) × E => ((q.1.1, q.2), q.1.2))).lintegral_prod_right'
  have m6 : Measurable fun q : (Fin n → Y) × E => F (rd T t (v, q)) := m1.comp measurable_prodMk_left
  have m7 : Measurable fun q : Dt S E n => ∫⁻ ξ, F (q, ξ) ∂K := m2
  simp only
  rw [lintegral_prod _ m6.aemeasurable, lintegral_prod _ m7.aemeasurable]
  have e3 (x : Fin n → S × E) : ∫⁻ g, ∫⁻ ξ, F ((x, g), ξ) ∂K ∂(st t v) = ∫⁻ ξ, ∫⁻ g, F ((x, g), ξ) ∂(st t v) ∂K :=
    lintegral_lintegral_swap (f := fun g ξ => F ((x, g), ξ)) (mF.comp (by fun_prop : Measurable fun q : E × (Fin n → X) => ((x, q.1), q.2))).aemeasurable
  simp_rw [e3]
  have e4 := (lintegral_prod _ m5.aemeasurable (μ := Measure.pi fun _ : Fin n => rt ch v) (ν := K)).symm
  refine Eq.trans ?_ e4.symm
  rw [e2, lintegral_map m5 m4]
  refine lintegral_congr fun y => ?_
  have m8 : Measurable fun g : E => F ((fun i => (T v (y i)).1, g), fun i => (T v (y i)).2) := mF.comp (by fun_prop : Measurable fun g : E => (((fun i => (T v (y i)).1 : Fin n → S × E), g), (fun i => (T v (y i)).2 : Fin n → X)))
  rw [← st_eq, lintegral_map m8 (by fun_prop)]
  rfl

theorem mark_prob (ch : Chan π h) : IsProbabilityMeasure (markLaw π h) := by
  have := ch.prob
  refine ⟨?_⟩
  rw [markLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ch.int (Eventually.of_forall fun _ => ch.nn _ _)]
  rw [show ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 from ch.one, ENNReal.ofReal_one]

/-- Joint measurability of a row. -/
theorem rwz_meas {A : Type*} [MeasurableSpace A] {u : A → E} {z : A → ℝ} {w : A → E} (hu : Measurable u) (hz : Measurable z) (hw : Measurable w) : Measurable fun a => rwz (u a) (z a) (w a) :=
  (hz.smul hu).add (hw.sub ((hw.inner hu).smul hu))

/-- Law of a row built from mark and margin and independent noise, together with further noise. -/
theorem row_noise (ch : Chan π h) {κ : Measure X} [IsProbabilityMeasure κ] {v : E} (hv : ‖v‖ = 1) :
    ((markLaw π h).prod (κ.prod (stdGaussian E))).map (fun q => ((q.1.1, rwz v q.1.2 q.2.2), q.2.1)) = (rt ch v).prod κ := by
  have := ch.prob
  have p0 : IsProbabilityMeasure (markLaw π h) := mark_prob ch
  have m1 : Measurable fun q : (S × ℝ) × E => (q.1.1, rwz v q.1.2 q.2) := measurable_fst.fst.prodMk (rwz_meas measurable_const measurable_fst.snd measurable_snd)
  have m2 : Measurable fun q : (S × ℝ) × (X × E) => ((q.1.1, rwz v q.1.2 q.2.2), q.2.1) := (measurable_fst.fst.prodMk (rwz_meas measurable_const measurable_fst.snd measurable_snd.snd)).prodMk measurable_snd.fst
  rw [← rt_eq ch hv, rowLaw]
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have : IsProbabilityMeasure (((markLaw π h).prod (stdGaussian E)).map fun p => (p.1.1, p.1.2 • v + (p.2 - ⟪p.2, v⟫ • v))) := Measure.isProbabilityMeasure_map m1.aemeasurable
  have m3 : Measurable fun q : (S × ℝ) × (X × E) => F ((q.1.1, rwz v q.1.2 q.2.2), q.2.1) := mF.comp m2
  have m4 : Measurable fun q : S × E => ∫⁻ ξ, F (q, ξ) ∂κ := mF.lintegral_prod_right'
  have m5 : Measurable fun q : (S × ℝ) × E => ∫⁻ ξ, F ((q.1.1, rwz v q.1.2 q.2), ξ) ∂κ := m4.comp m1
  rw [lintegral_map mF m2, lintegral_prod _ m3.aemeasurable, lintegral_prod _ mF.aemeasurable]
  refine Eq.trans ?_ (lintegral_map m4 m1).symm
  rw [lintegral_prod _ m5.aemeasurable]
  refine lintegral_congr fun p => ?_
  exact lintegral_prod_symm' (fun q : X × E => F ((p.1, rwz v p.2 q.2), q.1)) (m3.comp measurable_prodMk_left)
end Full
