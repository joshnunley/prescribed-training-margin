import Full.Th2a
/-! **Invariance under rotations**, and fixed directions. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

/-- Rotation of the sample. -/
def rts (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) : Fin n → S × Ed d := fun i => ((x i).1, O (x i).2)

theorem rts_meas (O : Ed d ≃ₗᵢ[ℝ] Ed d) : Measurable (rts O : (Fin n → S × Ed d) → _) := by
  have := O.continuous.measurable
  unfold rts; fun_prop

theorem dr_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Ed d) : dr (O x) = O (dr x) := by unfold dr; rw [O.norm_map, map_smul]

theorem lik_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) (v : Ed d) : lik h (rts O x) (O v) = lik h x v := by
  unfold lik rts; simp only [O.inner_map_map]

theorem sph_int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Ed d ≃ₗᵢ[ℝ] Ed d) (g : Ed d → F) : ∫ v, g (O v) ∂(sphU (Ed d)) = ∫ v, g v ∂(sphU (Ed d)) := by
  have e := sphU_rot (E := Ed d) O
  have m : MeasurableEmbedding O := O.toHomeomorph.measurableEmbedding
  conv_rhs => rw [← e]
  exact (m.integral_map g).symm

theorem int_rot {X : Type} [MeasurableSpace X] (μ : Measure X) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (φ : X → Ed d) : ∫ x, O (φ x) ∂μ = O (∫ x, φ x ∂μ) := O.toContinuousLinearEquiv.integral_comp_comm φ

theorem mean_rot (mh : Measurable (Function.uncurry h)) (nn : ∀ m x, 0 ≤ h m x) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) : ∫ v, v ∂(post h d n (rts O x)) = O (∫ v, v ∂(post h d n x)) := by
  have Z : ∫ v, lik h (rts O x) v ∂(sphU (Ed d)) = ∫ v, lik h x v ∂(sphU (Ed d)) := by
    rw [← sph_int O]; simp only [lik_rot]
  unfold post
  rw [Z]
  split_ifs with hZ
  · set z := (∫ v, lik h x v ∂(sphU (Ed d)))⁻¹
    have z0 : 0 ≤ z := (inv_pos.mpr hZ).le
    have ln (x : Fin n → S × Ed d) (v : Ed d) : 0 ≤ z * lik h x v := mul_nonneg z0 (Finset.prod_nonneg fun i _ => nn _ _)
    have ml (x : Fin n → S × Ed d) : Measurable fun v => ENNReal.ofReal (z * lik h x v) := by
      refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)
      unfold lik
      exact Finset.measurable_prod _ fun i _ => mh.comp (measurable_const.prodMk (by fun_prop))
    have e (x : Fin n → S × Ed d) : ∫ v, v ∂((sphU (Ed d)).withDensity fun v => ENNReal.ofReal (z * lik h x v)) = ∫ v, (z * lik h x v) • v ∂(sphU (Ed d)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (ml x) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (ln x _)]
    rw [e, e, ← sph_int O, ← int_rot]
    simp only [lik_rot]
    exact integral_congr_ae (Eventually.of_forall fun v => (map_smul O _ _).symm)
  · exact (sph_int O fun v => v).symm.trans (int_rot _ O fun v => v)

theorem fit_rot (mh : Measurable (Function.uncurry h)) (nn : ∀ m x, 0 ≤ h m x) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) : fitDir h d n (rts O x) = O (fitDir h d n x) := by
  unfold fitDir; rw [mean_rot mh nn, dr_rot]

theorem kbar_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (e : Ed d) : kbar κ c (fun i => O (X i)) (O e) = O (kbar κ c X e) := by
  unfold kbar
  rw [← integral_indicator (kv_open κ c _ _).measurableSet, ← integral_indicator (kv_open κ c _ _).measurableSet]
  have m := O.measurePreserving
  rw [← m.integral_comp O.toHomeomorph.measurableEmbedding, ← int_rot]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have iff : O w ∈ Kv κ c (fun i => O (X i)) (O e) ↔ w ∈ Kv κ c X e := by
    unfold Kv; simp only [Set.mem_ofPred_eq, O.norm_map, O.inner_map_map]
  change (Kv κ c (fun i => O (X i)) (O e)).indicator (fun w => w) (O w) = O ((Kv κ c X e).indicator (fun w => w) w)
  by_cases hw : w ∈ Kv κ c X e
  · rw [indicator_of_mem hw, indicator_of_mem (iff.mpr hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem (fun hh => hw (iff.mp hh)), map_zero]

/-- **The rule is equivariant.** -/
theorem rul_rot (mh : Measurable (Function.uncurry h)) (nn : ∀ m x, 0 ≤ h m x) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → S × Ed d) : rul h κ c d n (rts O x) = O (rul h κ c d n x) := by
  unfold rul
  rw [fit_rot mh nn, ← dr_rot, ← kbar_rot]; rfl

/-- Rotation of the law of a row. -/
theorem row_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (ch : Chan π h) (v : Ed d) : (rowLaw π h v).map (fun q => (q.1, O q.2)) = rowLaw π h (O v) := by
  have := mark_prob ch
  have mO := O.continuous.measurable
  have g : MeasurePreserving O (stdGaussian (Ed d)) (stdGaussian (Ed d)) := ⟨mO, stdGaussian_map O⟩
  have a := ((MeasurePreserving.id (markLaw π h)).prod g).map_eq
  unfold rowLaw
  conv_rhs => rw [← a]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q
  simp only [Function.comp, Prod.map, id, map_add, map_sub, map_smul, O.inner_map_map]

/-- Law of the sample for a fixed direction. -/
def smv (π : Measure S) (h : S → ℝ → ℝ) (n : ℕ) (v : Ed d) : Measure (Fin n → S × Ed d) := Measure.pi fun _ => rowLaw π h v

theorem row_prob (ch : Chan π h) (v : Ed d) : IsProbabilityMeasure (rowLaw π h v) := by
  have := mark_prob ch
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem smv_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (ch : Chan π h) (v : Ed d) : MeasurePreserving (rts O) (smv π h n v) (smv π h n (O v)) := by
  have := row_prob ch v
  have := row_prob ch (O v)
  have mO := O.continuous.measurable
  exact measurePreserving_pi _ _ fun _ => ⟨by fun_prop, row_rot O ch v⟩

/-- **Fixed directions**: for an invariant function the mean given a fixed direction is the mean for a uniform direction. -/
theorem fix_dir [Nontrivial (Ed d)] (ch : Chan π h) {F : Ed d × (Fin n → S × Ed d) → ℝ≥0∞} (mF : Measurable F) (hF : ∀ O v x, F (O v, rts O x) = F (v, x)) {v : Ed d} (hv : ‖v‖ = 1) :
    ∫⁻ x, F (v, x) ∂(smv π h n v) = ∫⁻ q, F q ∂(smp π h d n) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  rw [smp_lint ch mF]
  have e : ∀ᵐ w ∂(sphU (Ed d)), ∫⁻ x, F (w, x) ∂(Measure.pi fun _ : Fin n => rt ch w) = ∫⁻ x, F (v, x) ∂(smv π h n v) := by
    filter_upwards [hρ.nm] with w hw
    obtain ⟨O, hO⟩ := Ex.rot_to (v := v) (w := w) (by rw [hv, hw])
    have : (Measure.pi fun _ : Fin n => rt ch w) = smv π h n w := by unfold smv; rw [rt_eq ch hw]
    rw [this, ← hO]
    have a := (smv_rot (n := n) O ch v).lintegral_comp (f := fun x => F (O v, x)) (mF.comp measurable_prodMk_left)
    rw [← a]
    exact lintegral_congr fun x => hF O v x
  rw [lintegral_congr_ae e, lintegral_const, measure_univ, mul_one]

theorem fix_set [Nontrivial (Ed d)] (ch : Chan π h) {A : Set (Ed d × (Fin n → S × Ed d))} (mA : MeasurableSet A) (hA : ∀ O v x, (O v, rts O x) ∈ A ↔ (v, x) ∈ A) {v : Ed d} (hv : ‖v‖ = 1) :
    smv π h n v {x | (v, x) ∈ A} = smp π h d n A := by
  have a := fix_dir (n := n) ch (F := A.indicator 1) (measurable_one.indicator mA) (fun O v x => ?_) hv
  · rw [lintegral_indicator_one mA] at a
    rw [← a]
    exact (lintegral_indicator_one (measurable_prodMk_left mA)).symm
  · by_cases hh : (v, x) ∈ A
    · rw [indicator_of_mem hh, indicator_of_mem ((hA O v x).mpr hh)]; rfl
    · rw [indicator_of_notMem hh, indicator_of_notMem (fun h' => hh ((hA O v x).mp h'))]
end Full
