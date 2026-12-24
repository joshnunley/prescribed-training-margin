import Full.Gor4
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
/-! **Law of large numbers** for independent lists, and the length of a Gaussian vector. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Probabilities that tend to zero. -/
def Sm {ι : Type} (F : Filter ι) {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) (A : ∀ k, Set (Ω k)) : Prop := Tendsto (fun k => μ k (A k)) F (𝓝 0)

namespace Sm
variable {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A B : ∀ k, Set (Ω k)}

theorem mono (h : Sm F μ B) (s : ∀ᶠ k in F, A k ⊆ B k) : Sm F μ A :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ => zero_le) (s.mono fun _ hk => measure_mono hk)
theorem union (h : Sm F μ A) (h' : Sm F μ B) : Sm F μ fun k => A k ∪ B k := by
  have := Tendsto.add h h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) fun _ => measure_union_le _ _
theorem comp {ι' : Type} {F' : Filter ι'} {f : ι' → ι} (h : Sm F μ A) (hf : Tendsto f F' F) : Sm F' (fun k => μ (f k)) fun k => A (f k) := Tendsto.comp h hf
theorem map {Ω' : ι → Type} [∀ k, MeasurableSpace (Ω' k)] {ν : ∀ k, Measure (Ω' k)} {f : ∀ k, Ω' k → Ω k} (mf : ∀ k, Measurable (f k)) (hf : ∀ k, (ν k).map (f k) = μ k) (h : Sm F μ A) : Sm F ν fun k => f k ⁻¹' A k :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => by
    change ν k (f k ⁻¹' A k) ≤ μ k (A k)
    rw [← hf k]; exact Measure.le_map_apply (mf k).aemeasurable _
theorem mul_two (h : Sm F μ A) : Tendsto (fun k => 2 * μ k (A k)) F (𝓝 0) := by
  have := ENNReal.Tendsto.const_mul (a := 2) h (Or.inr (by norm_num))
  rwa [mul_zero] at this
theorem le_two {Ω' : ι → Type} [∀ k, MeasurableSpace (Ω' k)] {ν : ∀ k, Measure (Ω' k)} {C : ∀ k, Set (Ω' k)} (h : Sm F μ A) (s : ∀ᶠ k in F, ν k (C k) ≤ 2 * μ k (A k)) : Sm F ν C :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.mul_two (Eventually.of_forall fun _ => zero_le) s
end Sm

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]

theorem inf_mp (n : ℕ) : MeasurePreserving (fun (ω : ℕ → T) (i : Fin n) => ω i) (Measure.infinitePi fun _ : ℕ => μ) (Measure.pi fun _ : Fin n => μ) := by
  have m : Measurable fun (ω : ℕ → T) (i : Fin n) => ω i := measurable_pi_lambda _ fun i => measurable_pi_apply _
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set T := fun i => if h : i < n then s ⟨i, h⟩ else univ
  have e : (fun (ω : ℕ → T) (i : Fin n) => ω i) ⁻¹' (univ.pi s) = Set.pi (Finset.range n) t := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio, t]
    exact ⟨fun H i hi => by rw [dif_pos hi]; exact H ⟨i, hi⟩ (mem_univ _), fun H i _ => by have := H i i.2; rwa [dif_pos i.2] at this⟩
  rw [e, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [t]
  · intro i hi
    simp only [t, dif_pos (Finset.mem_range.mp hi)]
    exact hs _

/-- Average over a list. -/
def avr {n : ℕ} (φ : T → ℝ) (x : Fin n → T) : ℝ := (∑ i, φ (x i)) / n

/-- **Weak law of large numbers.** -/
theorem lln {φ : T → ℝ} (mφ : Measurable φ) (hφ : Integrable φ μ) {ε : ℝ} (hε : 0 < ε) :
    Sm atTop (fun n => Measure.pi fun _ : Fin n => μ) fun _ => {x | ε < |avr φ x - ∫ y, φ y ∂μ|} := by
  have ev (i : ℕ) : MeasurePreserving (fun ω : ℕ → T => ω i) (Measure.infinitePi fun _ : ℕ => μ) μ := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have id (i : ℕ) : IdentDistrib (fun ω : ℕ → T => φ (ω i)) (fun ω => φ (ω 0)) (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) := by
    have : IdentDistrib (fun ω : ℕ → T => ω i) (fun ω => ω 0) (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) :=
      ⟨(ev i).measurable.aemeasurable, (ev 0).measurable.aemeasurable, by rw [(ev i).map_eq, (ev 0).map_eq]⟩
    exact this.comp mφ
  have ind : iIndepFun (fun i (ω : ℕ → T) => φ (ω i)) (Measure.infinitePi fun _ : ℕ => μ) := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ : ℕ => φ) fun _ => mφ
  have sl := strong_law_ae_real (fun i (ω : ℕ → T) => φ (ω i)) ((ev 0).integrable_comp_of_integrable hφ) (fun i j hij => ind.indepFun hij) id
  have im := tendstoInMeasure_of_tendsto_ae (fun n => ((Finset.measurable_fun_sum (Finset.range n) fun i _ => mφ.comp (measurable_pi_apply i)).div_const (n:ℝ)).aestronglyMeasurable) sl
  have e0 : ∫ ω : ℕ → T, φ (ω 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ y, φ y ∂μ := by
    have := integral_map (μ := Measure.infinitePi fun _ : ℕ => μ) (ev 0).measurable.aemeasurable (f := φ) mφ.aestronglyMeasurable
    rw [(ev 0).map_eq] at this
    exact this.symm
  have h := tendstoInMeasure_iff_dist.mp im ε hε
  rw [Sm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  have mS : MeasurableSet {x : Fin n → T | ε < |avr φ x - ∫ y, φ y ∂μ|} := by
    refine measurableSet_lt measurable_const ?_
    unfold avr
    exact (((Finset.measurable_fun_sum _ fun i _ => mφ.comp (measurable_pi_apply i)).div_const _).sub_const _).abs
  have e1 := (inf_mp (μ := μ) n).measure_preimage mS.nullMeasurableSet
  refine e1.symm.le.trans (measure_mono fun ω hω => ?_)
  have hω : ε < |avr φ (fun i : Fin n => ω i) - ∫ y, φ y ∂μ| := hω
  change ε ≤ dist _ _
  rw [Real.dist_eq, e0, Finset.sum_range]
  exact hω.le
end Full
