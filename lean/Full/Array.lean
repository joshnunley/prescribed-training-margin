import Full.Data
/-! The array of all rows: inserting one row at any position. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem Ex.ev_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : Ex E) {σ : Measure E}
    [IsProbabilityMeasure σ] {ω : e.Ω} {C : ℝ} (hC : ∀ v, e.L ω v ≤ C) (C0 : 0 ≤ C) : e.ev σ ω ≤ C := by
  by_cases hi : Integrable (e.L ω) σ
  · refine (integral_mono hi (integrable_const C) hC).trans (le_of_eq ?_)
    simp
  · rw [Ex.ev, integral_undef hi]; exact C0

/-- Rows and side observation. -/
abbrev Dt (S E : Type) (n : ℕ) := (Fin n → S × E) × E

section
variable {S : Type} [MeasurableSpace S] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {π : Measure S} {h : S → ℝ → ℝ} {c C Λ : ℝ} {ρ : Measure E}

/-- Law of the data. -/
def dl (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) : Measure (Dt S E n) := (dat ch E n t).law ρ
/-- Posterior law. -/
def dp (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : Measure E := (dat ch E n t).po ρ ω
/-- Posterior mean. -/
def dm (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (ω : Dt S E n) : E := mn (dp ch ρ n t ω)
/-- Law of a further row given the data. -/
def rk (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : Kernel (Dt S E n) (S × E) := (dat ch E n t).nx (rw1 E ch) hρ

/-- Insertion of a row at position `i`. -/
def ins {n : ℕ} (i : Fin (n + 1)) (p : Dt S E n × (S × E)) : Dt S E (n + 1) := (i.insertNth p.2 p.1.1, p.1.2)

theorem ins_same {n : ℕ} (i : Fin (n + 1)) (p : Dt S E n × (S × E)) : (ins i p).1 i = p.2 := Fin.insertNth_apply_same (α := fun _ => S × E) i p.2 p.1.1
theorem ins_other {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (p : Dt S E n × (S × E)) : (ins i p).1 (i.succAbove j) = p.1.1 j := Fin.insertNth_apply_succAbove (α := fun _ => S × E) i p.2 p.1.1 j

variable (ch : Chan π h) (n : ℕ) (t : ℝ≥0)

theorem dl_prob (hρ : Sph ρ) : IsProbabilityMeasure (dl ch ρ n t) := Ex.law_prob _ hρ
theorem rk_prob (hρ : Sph ρ) : IsMarkovKernel (rk ch hρ n t) := Ex.nx_prob _ _ hρ
theorem dp_sph (hρ : Sph ρ) (ω : Dt S E n) : Sph (dp ch ρ n t ω) := Ex.po_sph (dat ch E n t) hρ ω
theorem dm_norm (hρ : Sph ρ) (ω : Dt S E n) : ‖dm ch ρ n t ω‖ ≤ 1 := mn_norm (dp_sph ch n t hρ ω).ball
theorem dm_meas (hρ : Sph ρ) : Measurable (dm ch ρ n t) := by
  have := hρ.prob; exact Ex.po_mn_meas (dat ch E n t) ρ
theorem rk_apply (hρ : Sph ρ) (ω : Dt S E n) : rk ch hρ n t ω = (rw1 E ch).law (dp ch ρ n t ω) := rfl

theorem ins_null [IsProbabilityMeasure π] (i : Fin (n + 1)) :
    MeasurePreserving (ins (S := S) (E := E) i) ((nullLaw π E n).prod (π.prod (stdGaussian E))) (nullLaw π E (n + 1)) := by
  have : IsProbabilityMeasure (nullLaw π E n) := by unfold nullLaw; infer_instance
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => π.prod (stdGaussian E)) i).symm
  have h2 : MeasurePreserving (fun p : Dt S E n × (S × E) => ((p.2, p.1.1), p.1.2)) ((nullLaw π E n).prod (π.prod (stdGaussian E)))
      (((π.prod (stdGaussian E)).prod (Measure.pi fun _ : Fin n => π.prod (stdGaussian E))).prod (stdGaussian E)) := by
    have a := Measure.measurePreserving_swap (μ := nullLaw π E n) (ν := π.prod (stdGaussian E))
    have b := (measurePreserving_prodAssoc (π.prod (stdGaussian E)) (Measure.pi fun _ : Fin n => π.prod (stdGaussian E)) (stdGaussian E)).symm
    exact b.comp a
  exact (h1.prod (MeasurePreserving.id (stdGaussian E))).comp h2

theorem ins_L (i : Fin (n + 1)) (p : Dt S E n × (S × E)) (v : E) :
    (dat ch E (n + 1) t).L (ins i p) v = ((dat ch E n t).mul (rw1 E ch)).L p v := by
  change (∏ j, h ((ins i p).1 j).1 ⟪((ins i p).1 j).2, v⟫) * Real.exp (en t (√t • p.1.2) v) =
    ((∏ j, h (p.1.1 j).1 ⟪(p.1.1 j).2, v⟫) * Real.exp (en t (√t • p.1.2) v)) * h p.2.1 ⟪p.2.2, v⟫
  rw [Fin.prod_univ_succAbove _ i, ins_same]
  simp_rw [ins_other]
  ring

/-- **The data with one more row.** -/
theorem ins_law (hρ : Sph ρ) (i : Fin (n + 1)) : MeasurePreserving (ins i) (dl ch ρ n t ⊗ₘ rk ch hρ n t) (dl ch ρ (n + 1) t) := by
  have := ch.prob
  have := hρ.prob
  have h0 : MeasurePreserving (ins (S := S) (E := E) i) ((dat ch E n t).mul (rw1 E ch)).P (dat ch E (n + 1) t).P := ins_null (π := π) (E := E) n i
  have h1 := Ex.law_of (e := (dat ch E n t).mul (rw1 E ch)) (e' := dat ch E (n + 1) t) (T := ins i) h0 (ins_L ch n t i) ρ
  rw [Ex.law_comp _ _ hρ] at h1
  exact h1

theorem ins_po (hρ : Sph ρ) (i : Fin (n + 1)) : ∀ᵐ p ∂(dl ch ρ n t ⊗ₘ rk ch hρ n t), dp ch ρ (n + 1) t (ins i p) = (rw1 E ch).po (dp ch ρ n t p.1) p.2 := by
  have h1 := Ex.po_mul_ae (dat ch E n t) (rw1 E ch) hρ
  rw [Ex.law_comp _ _ hρ] at h1
  refine h1.mono fun p hp => ?_
  exact (Ex.po_of (e := (dat ch E n t).mul (rw1 E ch)) (e' := dat ch E (n + 1) t) (T := ins i) (ins_L ch n t i) ρ p).trans hp

/-- Law of one row of a bounded channel. -/
theorem row_le (hρ : Sph ρ) (hC : ∀ m x, h m x ≤ C) (i : Fin (n + 1)) {F : S × E → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ω, F (ω.1 i) ∂(dl ch ρ (n + 1) t) ≤ ENNReal.ofReal C * ∫⁻ y, F y ∂(π.prod (stdGaussian E)) := by
  have := hρ.prob
  have := rk_prob ch n t hρ
  have := dl_prob ch n t hρ
  have m1 : Measurable fun ω : Dt S E (n + 1) => F (ω.1 i) := mF.comp (by fun_prop)
  rw [← (ins_law ch n t hρ i).map_eq, lintegral_map m1 (ins_law ch n t hρ i).measurable]
  have m2 : Measurable fun p : Dt S E n × (S × E) => F ((ins i p).1 i) := m1.comp (ins_law ch n t hρ i).measurable
  rw [Measure.lintegral_compProd m2]
  simp_rw [ins_same]
  have b (ω : Dt S E n) : ∫⁻ y, F y ∂(rk ch hρ n t ω) ≤ ENNReal.ofReal C * ∫⁻ y, F y ∂(π.prod (stdGaussian E)) := by
    have hσ := dp_sph ch n t hρ ω
    have := hσ.prob
    have e1 : ∫⁻ y, F y ∂(rk ch hρ n t ω) = ∫⁻ y : S × E, ENNReal.ofReal ((rw1 E ch).ev (dp ch ρ n t ω) y) * F y ∂(π.prod (stdGaussian E)) := (rw1 E ch).law_lint (ρ := dp ch ρ n t ω) mF
    rw [e1, ← lintegral_const_mul _ mF]
    refine lintegral_mono fun y => mul_le_mul_left ?_ _
    exact ENNReal.ofReal_le_ofReal ((rw1 E ch).ev_le (fun v => hC y.1 ⟪y.2, v⟫) ((ch.nn y.1 0).trans (hC y.1 0)))
  refine (lintegral_mono b).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- Moments of the norm of a row. -/
theorem row_norm_int (hρ : Sph ρ) (hC : ∀ m x, h m x ≤ C) (i : Fin (n + 1)) (k : ℕ) :
    Integrable (fun ω : Dt S E (n + 1) => ‖(ω.1 i).2‖ ^ k) (dl ch ρ (n + 1) t) := by
  have := ch.prob
  have m1 : Measurable fun ω : Dt S E (n + 1) => ‖(ω.1 i).2‖ ^ k := by fun_prop
  refine ⟨m1.aestronglyMeasurable, ?_⟩
  have h1 := row_le ch n t hρ hC i (F := fun y => ENNReal.ofReal (‖y.2‖ ^ k)) (by fun_prop)
  have h2 : Integrable (fun x : E => ‖x‖ ^ k) (stdGaussian E) := (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow'
  have h3 : ∫⁻ y : S × E, ENNReal.ofReal (‖y.2‖ ^ k) ∂(π.prod (stdGaussian E)) < ∞ := by
    have := (h2.comp_snd π).2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity)] at this; exact this
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)]
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)

/-- Fitted value of a row. -/
def fw (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (i : Fin n) (ω : Dt S E n) : ℝ := ⟪(ω.1 i).2, dm ch ρ n t ω⟫

theorem fw_meas (hρ : Sph ρ) (i : Fin n) : Measurable (fw ch ρ n t i) := by
  have : Measurable fun ω : Dt S E n => (ω.1 i).2 := by fun_prop
  exact this.inner (dm_meas ch n t hρ)

theorem fw_abs (hρ : Sph ρ) (i : Fin n) (ω : Dt S E n) : |fw ch ρ n t i ω| ≤ ‖(ω.1 i).2‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (dm_norm ch n t hρ ω))

end
end Full
