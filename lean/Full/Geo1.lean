import Full.Cst
/-! **The cost function `D_κ(t)`** of the scalar experiment. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Cost
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Properties of the law of `(ζ, F)` used for the margin problem. -/
structure Sc (ν : Measure (ℝ × ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  z2 : MemLp (fun q : ℝ × ℝ => q.1) 2 ν
  f2 : MemLp (fun q : ℝ × ℝ => q.2) 2 ν
  pos : ∀ᵐ q ∂ν, 0 < q.2
  zf : 0 < ∫ q, q.2 * q.1 ∂ν
  low : ∀ κ > 0, ¬ ∀ᵐ q ∂ν, κ ≤ q.1
  zz : (∀ᵐ q ∂ν, 0 ≤ q.1) → ∀ᵐ q ∂ν, 0 < q.1

/-- The random hurdle `κ √(1 + t²) - t ζ - N'`. -/
def hur (κ t : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ := κ * √(1 + t ^ 2) - t * ω.1.1 - ω.2
def Fo (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.1.2
/-- **The scalar cost `D_κ(t)`.** The law `ν` is that of `(ζ, F)` and `N'` is an independent standard Gaussian variable. -/
def Dk (ν : Measure (ℝ × ℝ)) (κ t : ℝ) : ℝ≥0∞ := cost (ν.prod g1) (hur κ t) Fo

variable {ν : Measure (ℝ × ℝ)} {κ κ' t t' v : ℝ}

theorem g1_ml2 : MemLp (fun x : ℝ => x) 2 g1 := by
  have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact_mod_cast this

theorem int_lt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g) (hlt : μ {x | f x < g x} ≠ 0) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he => hlt ?_
  have z : ∫ x, (g x - f x) ∂μ = 0 := by rw [integral_sub hg hf, he, sub_self]
  have := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun x hx => sub_nonneg.mpr hx) (hg.sub hf)).mp z
  have a : ∀ᵐ x ∂μ, ¬ f x < g x := this.mono fun x hx => by
    have : g x - f x = 0 := hx
    linarith
  simpa [ae_iff] using a

theorem g1_Iio (a : ℝ) : 0 < g1 (Iio a) := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  simp at this

namespace Sc
variable (h : Sc ν)
include h

theorem p2 : IsProbabilityMeasure (ν.prod g1) := by have := h.prob; infer_instance
theorem fst_mp : MeasurePreserving (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) (ν.prod g1) ν := by have := h.prob; exact measurePreserving_fst
theorem snd_mp : MeasurePreserving (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) (ν.prod g1) g1 := by have := h.prob; exact measurePreserving_snd
theorem zml : MemLp (fun ω : (ℝ × ℝ) × ℝ => ω.1.1) 2 (ν.prod g1) := h.z2.comp_measurePreserving h.fst_mp
theorem fml : MemLp Fo 2 (ν.prod g1) := h.f2.comp_measurePreserving h.fst_mp
theorem nml : MemLp (fun ω : (ℝ × ℝ) × ℝ => ω.2) 2 (ν.prod g1) := g1_ml2.comp_measurePreserving h.snd_mp
theorem hml (κ t : ℝ) : MemLp (hur κ t) 2 (ν.prod g1) := by
  have := h.p2
  exact ((memLp_const _).sub (h.zml.const_mul t)).sub h.nml
theorem fpos : ∀ᵐ ω ∂(ν.prod g1), 0 < Fo ω := h.fst_mp.quasiMeasurePreserving.ae h.pos

/-- `E F`. -/
theorem fm : 0 < ∫ q, q.2 ∂ν := by
  have := h.prob
  have i := h.f2.integrable (by norm_num)
  refine (integral_pos_iff_support_of_nonneg_ae (h.pos.mono fun _ hx => hx.le) i).mpr ?_
  have : (Function.support fun q : ℝ × ℝ => q.2) =ᵐ[ν] univ := by
    filter_upwards [h.pos] with q hq
    exact propext ⟨fun _ => trivial, fun _ => hq.ne'⟩
  rw [measure_congr this, measure_univ]; exact one_pos

theorem f_n : ∫ ω, Fo ω * ω.2 ∂(ν.prod g1) = 0 := by
  have := h.prob
  have := integral_prod_mul (μ := ν) (ν := g1) (fun q : ℝ × ℝ => q.2) (fun x : ℝ => x)
  rw [show ∫ x, x ∂g1 = 0 from integral_id_gaussianReal, mul_zero] at this
  exact this

/-- Weighted mean of the hurdle. -/
theorem fh (κ t : ℝ) : ∫ ω, Fo ω * hur κ t ω ∂(ν.prod g1) = κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) - t * ∫ q, q.2 * q.1 ∂ν := by
  have := h.p2
  have e (ω : (ℝ × ℝ) × ℝ) : Fo ω * hur κ t ω = κ * √(1 + t ^ 2) * Fo ω - t * (Fo ω * ω.1.1) - Fo ω * ω.2 := by unfold hur; ring
  have i1 : Integrable (fun ω => κ * √(1 + t ^ 2) * Fo ω) (ν.prod g1) := (h.fml.integrable (by norm_num)).const_mul _
  have i2 : Integrable (fun ω => t * (Fo ω * ω.1.1)) (ν.prod g1) := (ml_mul h.fml h.zml).const_mul _
  have i3 : Integrable (fun ω => κ * √(1 + t ^ 2) * Fo ω - t * (Fo ω * ω.1.1)) (ν.prod g1) := i1.sub i2
  simp only [e]
  rw [integral_sub i3 (ml_mul h.fml h.nml), integral_sub i1 i2, integral_const_mul, integral_const_mul, h.f_n, sub_zero]
  have e1 : ∫ ω, Fo ω ∂(ν.prod g1) = ∫ q, q.2 ∂ν := by
    conv_rhs => rw [← h.fst_mp.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
    rfl
  have e2 : ∫ ω, Fo ω * ω.1.1 ∂(ν.prod g1) = ∫ q, q.2 * q.1 ∂ν := by
    conv_rhs => rw [← h.fst_mp.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
    rfl
  rw [e1, e2]

theorem Dk_le (hv : 0 ≤ v) : Dk ν κ t ≤ ENNReal.ofReal v ↔ ∀ l, dualValue (ν.prod g1) (hur κ t) Fo l ≤ v := cost_le h.fml (h.hml _ _) h.fpos hv

/-- Points of finite cost. -/
theorem need (hD : Dk ν κ t < ⊤) : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) ≤ t * ∫ q, q.2 * q.1 ∂ν := by
  have := cost_need h.fml (h.hml _ _) h.fpos hD
  rw [h.fh] at this; linarith

theorem t_nn (hκ : 0 ≤ κ) (hD : Dk ν κ t < ⊤) : 0 ≤ t := by
  have a := h.need hD
  have b := h.fm
  have c := h.zf
  by_contra hc
  have : 0 ≤ κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) := by positivity
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp hc) c]

/-- Lowering the margin makes the cost strictly smaller. -/
theorem strict (hv : 0 < v) (hκ : κ' < κ) (hD : Dk ν κ t ≤ ENNReal.ofReal v) : Dk ν κ' t < ENNReal.ofReal v ∧ κ' * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν := by
  have := h.prob
  have sp : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have n1 : κ' * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hκ sp) h.fm).trans_le (h.need (hD.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨?_, n1⟩
  obtain ⟨l, hl⟩ := cost_eq h.fml (h.hml κ' t) h.fpos (by rw [h.fh]; linarith)
  have dl := (h.Dk_le hv.le).mp hD l
  have key : dualValue (ν.prod g1) (hur κ' t) Fo l < dualValue (ν.prod g1) (hur κ t) Fo l := by
    unfold dualValue
    have ml (κ : ℝ) : MemLp (fun x => max 0 (hur κ t x - l * Fo x)) 2 (ν.prod g1) := (MemLp.zero (ε := ℝ)).sup ((h.hml κ t).sub (h.fml.const_mul l))
    have hh (ω : (ℝ × ℝ) × ℝ) : hur κ' t ω < hur κ t ω := by
      unfold hur; linarith [mul_lt_mul_of_pos_right hκ sp]
    refine sub_lt_sub_right ?_ _
    refine int_lt (ml_sq (ml κ')) (ml_sq (ml κ)) (Eventually.of_forall fun ω => ?_) ?_
    · exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right (hh ω).le _)) 2
    · let A : ℝ × ℝ → ℝ := fun q => κ * √(1 + t ^ 2) - t * q.1 - l * q.2
      have mA : MeasurableSet {ω : (ℝ × ℝ) × ℝ | ω.2 < A ω.1} := measurableSet_lt measurable_snd (by fun_prop)
      have sub : {ω : (ℝ × ℝ) × ℝ | ω.2 < A ω.1} ⊆ {ω | max 0 (hur κ' t ω - l * Fo ω) ^ 2 < max 0 (hur κ t ω - l * Fo ω) ^ 2} := by
        intro ω hω
        have hω : ω.2 < κ * √(1 + t ^ 2) - t * ω.1.1 - l * ω.1.2 := hω
        have p0 : 0 < hur κ t ω - l * Fo ω := by unfold hur Fo; linarith
        change max 0 (hur κ' t ω - l * Fo ω) ^ 2 < max 0 (hur κ t ω - l * Fo ω) ^ 2
        rw [max_eq_right p0.le]
        exact pow_lt_pow_left₀ (max_lt p0 (sub_lt_sub_right (hh ω) _)) (le_max_left _ _) two_ne_zero
      refine fun h0 => ?_
      have z := measure_mono_null sub h0
      rw [Measure.prod_apply mA, lintegral_eq_zero_iff (measurable_measure_prodMk_left mA)] at z
      obtain ⟨q, hq⟩ := z.exists
      have : g1 (Iio (A q)) = 0 := hq
      exact (g1_Iio (A q)).ne' this
  exact hl.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hv).mpr (key.trans_le dl))
end Sc
end Full
