import Full.Geo4
/-! **The scalar problem at the largest margin**: there is exactly one point of cost at most `u²`, and it satisfies the mean condition strictly. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin.Cost
variable {ν : Measure (ℝ × ℝ)} {r v κ κ' c t t' : ℝ}

theorem s_mid {t t' : ℝ} (h : t ≠ t') : √(1 + ((t + t') / 2) ^ 2) < (√(1 + t ^ 2) + √(1 + t' ^ 2)) / 2 := by
  have p1 := s_pos t; have p2 := s_pos t'
  have a1 := s_sq t; have a2 := s_sq t'
  have p : 0 < (t - t') ^ 2 := by have := sub_ne_zero.mpr h; positivity
  have cs : 1 + t * t' < √(1 + t ^ 2) * √(1 + t' ^ 2) := by
    refine (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq ?_ (by positivity)); rw [mul_pow, a1, a2]; nlinarith
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith

namespace Sc
variable (h : Sc ν)
include h

/-- Excluded inner products at one margin are excluded at all nearby margins, uniformly on compact sets. -/
theorem forb_unif {K : Set ℝ} (hK : IsCompact K) (hi : K ⊆ Icc (-1) 1) (hf : ∀ c ∈ K, forb ν r κ c) : ∀ᶠ κ' in 𝓝 κ, ∀ c ∈ K, forb ν r κ' c := by
  have := hK.eventually_forall_of_forall_eventually (x₀ := κ) (P := fun κ' c => c ∈ Icc (-1:ℝ) 1 → forb ν r κ' c) fun c hc => by
    have := h.forb_open (hi hc) (hf c hc)
    rw [eventually_nhdsWithin_iff] at this
    exact this.mono fun q hq hm => hq ⟨mem_univ _, hm⟩
  exact this.mono fun κ' hh c hc => hh c hc (hi hc)

/-- A point of cost below the level persists at a larger margin. -/
theorem up_level (hκ : 0 ≤ κ) (hD : Dk ν κ t < ENNReal.ofReal r) : ∃ κ' > κ, ∃ t', Dk ν κ' t' < ENNReal.ofReal r := by
  have := h.p2
  have zf := h.zf
  have fm := h.fm
  have nd := h.need (hD.trans_le le_top)
  have key {t : ℝ} : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) = √(1 + t ^ 2) * (κ * ∫ q, q.2 ∂ν) := by ring
  have el (t : ℝ) : t = √(1 + t ^ 2) * ell t := by unfold ell; field_simp [(s_pos t).ne']
  have nd1 : κ * (∫ q, q.2 ∂ν) ≤ ell t * ∫ q, q.2 * q.1 ∂ν := by
    rw [key] at nd
    have : √(1 + t ^ 2) * (κ * ∫ q, q.2 ∂ν) ≤ √(1 + t ^ 2) * (ell t * ∫ q, q.2 * q.1 ∂ν) := by rw [← mul_assoc _ (ell t), ← el]; exact nd
    exact le_of_mul_le_mul_left this (s_pos t)
  have nd2 : κ * √(1 + (t + 1) ^ 2) * (∫ q, q.2 ∂ν) < (t + 1) * ∫ q, q.2 * q.1 ∂ν := by
    have a := mul_lt_mul_of_pos_right (ell_mono (show t < t + 1 by linarith)) zf
    have b := mul_lt_mul_of_pos_left (nd1.trans_lt a) (s_pos (t + 1))
    rw [key]
    calc _ < √(1 + (t + 1) ^ 2) * (ell (t + 1) * ∫ q, q.2 * q.1 ∂ν) := b
      _ = _ := by rw [← mul_assoc, ← el]
  obtain ⟨t1, _, b, c⟩ := h.right hκ hD nd ⟨t + 1, by linarith, nd2⟩
  have cc : ContinuousAt (fun κ : ℝ => t1 * (∫ q, q.2 * q.1 ∂ν) - κ * √(1 + t1 ^ 2) * ∫ q, q.2 ∂ν) κ := by fun_prop
  have := (cc.eventually (lt_mem_nhds (sub_pos.mpr c))).filter_mono (nhdsWithin_le_nhds (s := Ioi κ))
  obtain ⟨κ1, d, e⟩ := (this.and self_mem_nhdsWithin).exists
  have e : κ < κ1 := e
  obtain ⟨α, α0, α1, H⟩ := mix_ex h.fml b (h.fin_of (sub_pos.mp d))
  exact ⟨(1 - α) * κ + α * κ1, by nlinarith, t1, H _ (Eventually.of_forall fun ω => by unfold hur; linarith)⟩

/-- Two different points give a point at a larger margin. -/
theorem mid (hκ : 0 < κ) (hv : 0 ≤ v) (h1 : Dk ν κ t ≤ ENNReal.ofReal v) (h2 : Dk ν κ t' ≤ ENNReal.ofReal v) (hne : t ≠ t') : ∃ κ' > κ, Dk ν κ' ((t + t') / 2) ≤ ENNReal.ofReal v := by
  have := h.p2
  have sp := s_pos ((t + t') / 2)
  set κ' := κ * ((√(1 + t ^ 2) + √(1 + t' ^ 2)) / 2) / √(1 + ((t + t') / 2) ^ 2)
  have e : κ' * √(1 + ((t + t') / 2) ^ 2) = κ * ((√(1 + t ^ 2) + √(1 + t' ^ 2)) / 2) := div_mul_cancel₀ _ sp.ne'
  refine ⟨κ', (lt_div_iff₀ sp).mpr (mul_lt_mul_of_pos_left (s_mid hne) hκ), ?_⟩
  have step (δ : ℝ) (hδ : 0 < δ) : Dk ν κ' ((t + t') / 2) ≤ ENNReal.ofReal (v + δ) := by
    have up : ENNReal.ofReal v < ENNReal.ofReal (v + δ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨D, d, hd⟩ := cost_lt.mp (h1.trans_lt up)
    obtain ⟨D', d', hd'⟩ := cost_lt.mp (h2.trans_lt up)
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hd hd'
    obtain ⟨m, e2⟩ := allowed_mix (H'' := hur κ' ((t + t') / 2)) h.fml d d' (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num) (Eventually.of_forall fun ω => by unfold hur; rw [e]; linarith)
    exact (cost_le_of m).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have T : Tendsto (fun δ : ℝ => ENNReal.ofReal (v + δ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal v)) := by
    have : Tendsto (fun δ : ℝ => v + δ) (𝓝[>] 0) (𝓝 (v + 0)) := (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
    rw [add_zero] at this
    exact ENNReal.tendsto_ofReal this
  exact ge_of_tendsto T (eventually_mem_nhdsWithin.mono fun δ hδ => step δ hδ)
end Sc
end Full
