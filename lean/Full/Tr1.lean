import Full.Fs1
import Full.Theorem1
/-! **Transfer from the reference matrix to the sample.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p r ε : ℝ} {d n : ℕ}

/-- **The fitted direction**: the normalized posterior mean, zero if the posterior mean is zero. It is a function of the sample. -/
def fitDir (h : S → ℝ → ℝ) (d n : ℕ) (x : Fin n → S × Ed d) : Ed d := dr (∫ v, v ∂(post h d n x))

/-- Law of the sample. -/
def dta (π : Measure S) (h : S → ℝ → ℝ) (d n : ℕ) : Measure (Fin n → S × Ed d) := (smp π h d n).map Prod.snd

/-- Law of `(ζ, F)`. -/
def zfl (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measure (ℝ × ℝ) := (trip π h p).map Prod.snd

/-- Reference variables without the marks. -/
def drp (q : Ed d × (Fin n → S × ℝ × ℝ) × (Fin n → Ed d)) : Rv d n := (q.1, (fun i => (q.2.1 i).2, q.2.2))

theorem drp_meas : Measurable (drp : Ed d × (Fin n → S × ℝ × ℝ) × (Fin n → Ed d) → Rv d n) := by unfold drp; fun_prop

theorem drp_map (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) (d n : ℕ) : (refLaw π h p d n).map drp = rvl (zfl π h p) d n := by
  have : IsProbabilityMeasure (trip π h p) := by rw [trip_eq ch h0 h1]; exact nv_prob ch h0 h1
  have : IsProbabilityMeasure (zfl π h p) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have a : MeasurePreserving (fun (a : Fin n → S × ℝ × ℝ) i => (a i).2) (Measure.pi fun _ : Fin n => trip π h p) (Measure.pi fun _ : Fin n => zfl π h p) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_snd, rfl⟩
  exact ((MeasurePreserving.id (sphU (Ed d))).prod (a.prod (MeasurePreserving.id (be (Ed d) n)))).map_eq

section
variable [Fintype S] [MeasurableSingletonClass S]

/-- Assumptions of Theorem 1 with `p > 0` and a scalar that is not symmetric. -/
structure Mx (π : Measure S) (h : S → ℝ → ℝ) (r p : ℝ) : Prop where
  m : Margin π h
  r0 : 0 < r
  uni : Uni (Psi π h) r p
  p0 : 0 < p
  ns : ¬ Symm h

namespace Mx
variable (H : Mx π h r p)
include H

theorem ax_eq (x : Fin n → S × Ed d) (g : Ed d) : axis H.m.chan d n x g = fitDir h d n x := by
  have : ¬ Sy π h := fun hh => H.ns ((Symm.iff H.m).mp hh)
  rw [axis, if_neg this, post_eq]; rfl

theorem fd_meas [Nontrivial (Ed d)] : Measurable (fitDir h d n) := by
  have := (axis_meas (d := d) (n := n) H.m.chan).comp (measurable_id.prodMk measurable_const : Measurable fun x : Fin n → S × Ed d => (x, (0 : Ed d)))
  simpa only [Function.comp_def, H.ax_eq, id] using this

theorem dta_prob : IsProbabilityMeasure (dta π h d n) := by
  have := smp_prob H.m.chan d n
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

/-- The fitted direction is a unit vector with high probability. -/
theorem fd_one : Sm (Rg r) (fun k : ℕ × ℕ => dta π h k.1 k.2) fun k => {x | ¬ ‖fitDir h k.1 k.2 x‖ = 1} := by
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have t : min δ 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have t0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' t
  filter_upwards [theorem1_pos H.m.chan H.r0 H.uni H.p0 t0, (Rg.dim H.r0).eventually_ge_atTop 1] with k hk d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have := smp_prob H.m.chan k.1 k.2
  have b := hk.2.1
  have mS : MeasurableSet {x : Fin k.2 → S × Ed k.1 | ¬ ‖fitDir h k.1 k.2 x‖ = 1} := (measurableSet_eq_fun H.fd_meas.norm measurable_const).compl
  rw [dta, Measure.map_apply measurable_snd mS]
  have e : (smp π h k.1 k.2) (Prod.snd ⁻¹' {x | ¬ ‖fitDir h k.1 k.2 x‖ = 1}) = ((smp π h k.1 k.2).prod (stdGaussian (Ed k.1))) (Prod.fst ⁻¹' (Prod.snd ⁻¹' {x | ¬ ‖fitDir h k.1 k.2 x‖ = 1})) := by
    rw [← Measure.map_apply measurable_fst (measurable_snd mS), Measure.map_fst_prod, measure_univ, one_smul]
  rw [e]
  refine (le_trans (measure_mono ?_) b).trans ?_
  · intro q hq hh
    rw [H.ax_eq] at hh; exact hq hh.1
  · rw [ENNReal.ofReal_toReal t]; exact min_le_left _ _

/-- **Transfer**: an event for the sample that forces an event for close reference variables. -/
theorem tr (hε : 0 < ε) : ∀ᶠ k in Rg r, ∀ (A : Set (Fin k.2 → S × Ed k.1)) (B : Set (Rv k.1 k.2)), MeasurableSet A →
    (∀ x (q : Rv k.1 k.2), ‖q.1‖ = 1 → ∑ i, ‖(x i).2 - rfm q i‖ ^ 2 ≤ ε * k.2 → ‖fitDir h k.1 k.2 x - q.1‖ ^ 2 ≤ ε → x ∈ A → q ∈ B) →
    dta π h k.1 k.2 A ≤ ENNReal.ofReal ε + rvl (zfl π h p) k.1 k.2 B := by
  have ch := H.m.chan
  have hp := H.uni.mem
  filter_upwards [theorem1_pos ch H.r0 H.uni H.p0 hε, (Rg.dim H.r0).eventually_ge_atTop 1] with k hk d1 A B mA hAB
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  obtain ⟨⟨Γ, a1, a2, a3, a4⟩, -, -⟩ := hk
  have a3 := a3.trans (ref_eq ch hp.1 hp.2.le).symm
  have c2 : Γ {q | ¬ ‖q.2.1‖ = 1} = 0 := by
    have mS : MeasurableSet {x : Ed k.1 | ¬ ‖x‖ = 1} := (measurableSet_eq_fun measurable_norm measurable_const).compl
    have e : Γ.map (fun q => q.2.1) = sphU (Ed k.1) := by
      have := nv_prob ch hp.1 hp.2.le
      have t := congrArg (Measure.map Prod.fst) (a3.trans (ref_eq ch hp.1 hp.2.le))
      rw [Measure.map_map measurable_fst measurable_snd, Measure.map_fst_prod, measure_univ, one_smul] at t
      exact t
    have := Measure.map_apply (μ := Γ) (by fun_prop : Measurable fun q : ((Fin k.2 → S × Ed k.1) × Ed k.1) × (Ed k.1 × (Fin k.2 → S × ℝ × ℝ) × (Fin k.2 → Ed k.1)) => q.2.1) mS
    rw [e] at this
    exact this.symm.trans (ae_iff.mp sphU_sph.nm)
  have e1 : dta π h k.1 k.2 A = Γ (Prod.fst ⁻¹' (Prod.fst ⁻¹' A)) := by
    have := H.dta_prob (d := k.1) (n := k.2)
    rw [← Measure.map_apply measurable_fst (measurable_fst mA), a2, ← Measure.map_apply measurable_fst mA, Measure.map_fst_prod, measure_univ, one_smul]; rfl
  have e2 : Γ (Prod.snd ⁻¹' (drp ⁻¹' B)) ≤ rvl (zfl π h p) k.1 k.2 B := by
    refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
    rw [a3, ← drp_map ch hp.1 hp.2.le]
    exact Measure.le_map_apply drp_meas.aemeasurable _
  rw [e1]
  have sub : (Prod.fst ⁻¹' (Prod.fst ⁻¹' A) : Set (((Fin k.2 → S × Ed k.1) × Ed k.1) × (Ed k.1 × (Fin k.2 → S × ℝ × ℝ) × (Fin k.2 → Ed k.1)))) ⊆
      ({q | ¬ Ng ε q.1.1 (axis ch k.1 k.2 q.1.1 q.1.2) q.2} ∪ Prod.snd ⁻¹' (drp ⁻¹' B)) ∪ {q | ¬ ‖q.2.1‖ = 1} := by
    intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨⟨x1, x2⟩, x3⟩ := hc
    refine x2 (hAB q.1.1 (drp q.2) x3 ?_ ?_ hq)
    · have := x1.rows
      simp only [ref_row q.2 x3] at this
      exact this
    · have := x1.axis
      rwa [H.ax_eq] at this
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [c2, add_zero]
  exact (measure_union_le _ _).trans (add_le_add a4 e2)
end Mx
end
end Full
