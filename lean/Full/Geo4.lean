import Full.Geo3
/-! **Scalar geometry of the margin test**: the best alignment is finite, attained and strictly decreasing in the margin. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
open TrainingMargin.Cost
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F H H' : Ω → ℝ} {v : ℝ}

theorem s_cvx (t t' : ℝ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : √(1 + ((1 - α) * t + α * t') ^ 2) ≤ (1 - α) * √(1 + t ^ 2) + α * √(1 + t' ^ 2) := by
  have p1 := s_pos t; have p2 := s_pos t'
  have a1 := s_sq t; have a2 := s_sq t'
  have cs : 1 + t * t' ≤ √(1 + t ^ 2) * √(1 + t' ^ 2) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity)); rw [mul_pow, a1, a2]; nlinarith [sq_nonneg (t - t')]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h1) p1.le) (mul_nonneg h0 p2.le), ?_⟩
  have b := mul_le_mul_of_nonneg_left cs (mul_nonneg h0 (sub_nonneg.mpr h1))
  have e : ((1 - α) * √(1 + t ^ 2) + α * √(1 + t' ^ 2)) ^ 2 = (1 - α) ^ 2 * (1 + t ^ 2) + α ^ 2 * (1 + t' ^ 2) + 2 * (α * (1 - α) * (√(1 + t ^ 2) * √(1 + t' ^ 2))) := by
    linear_combination (1 - α) ^ 2 * a1 + α ^ 2 * a2
  rw [e]; linarith

/-- A small move towards a point of finite cost keeps the cost below a level. -/
theorem mix_ex (f : MemLp F 2 μ) (hD : cost μ H F < ENNReal.ofReal v) (hD' : cost μ H' F < ⊤) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ H'' : Ω → ℝ, (∀ᵐ x ∂μ, H'' x ≤ (1 - α) * H x + α * H' x) → cost μ H'' F < ENNReal.ofReal v := by
  obtain ⟨D, d, hd⟩ := cost_lt.mp hD
  obtain ⟨D', d', -⟩ := cost_lt.mp hD'
  set a := ∫ x, D x ^ 2 ∂μ
  set b := ∫ x, D' x ^ 2 ∂μ
  have a0 : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have b0 : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  have av : a < v := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg a0).mp hd
  refine ⟨min 1 ((v - a) / (2 * (b + 1))), lt_min one_pos (div_pos (by linarith) (by positivity)), min_le_left _ _, fun H'' hh => ?_⟩
  set α := min 1 ((v - a) / (2 * (b + 1)))
  have α0 : 0 < α := lt_min one_pos (div_pos (by linarith) (by positivity))
  have α1 : α ≤ 1 := min_le_left _ _
  have α2 : α * (2 * (b + 1)) ≤ v - a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨m, e⟩ := allowed_mix f d d' α0.le α1 hh
  refine (cost_le_of m).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).mpr (e.trans_lt ?_))
  have := mul_nonneg α0.le a0
  have := mul_nonneg α0.le b0
  change (1 - α) * a + α * b < v
  nlinarith

namespace Sc
variable {ν : Measure (ℝ × ℝ)} (h : Sc ν) {r κ κ' t t' : ℝ}
include h

/-- The strict mean condition gives finite cost. -/
theorem fin_of (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) : Dk ν κ t < ⊤ := by
  have := h.p2
  obtain ⟨l, hl⟩ := cost_eq h.fml (h.hml κ t) h.fpos (by rw [h.fh]; linarith)
  exact hl.trans_lt ENNReal.ofReal_lt_top

/-- A strict point can be moved to the right. -/
theorem right (hκ : 0 ≤ κ) (hD : Dk ν κ t < ENNReal.ofReal r) (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) ≤ t * ∫ q, q.2 * q.1 ∂ν)
    (hs' : ∃ t' > t, κ * √(1 + t' ^ 2) * (∫ q, q.2 ∂ν) < t' * ∫ q, q.2 * q.1 ∂ν) : ∃ t' > t, Dk ν κ t' < ENNReal.ofReal r ∧ κ * √(1 + t' ^ 2) * (∫ q, q.2 ∂ν) < t' * ∫ q, q.2 * q.1 ∂ν := by
  have := h.p2
  obtain ⟨t', ht, hs'⟩ := hs'
  obtain ⟨α, α0, α1, H⟩ := mix_ex h.fml hD (h.fin_of hs')
  have T : t < (1 - α) * t + α * t' := by nlinarith
  have cv := s_cvx t t' α0.le α1
  refine ⟨_, T, H _ (Eventually.of_forall fun ω => ?_), ?_⟩
  · unfold hur
    have := mul_le_mul_of_nonneg_left cv hκ
    linarith
  · have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cv hκ) h.fm.le
    have b := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr α1)
    have c := mul_lt_mul_of_pos_left hs' α0
    linarith

/-- The mean condition is open in `t`. -/
theorem open_t (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) : ∃ t' > t, κ * √(1 + t' ^ 2) * (∫ q, q.2 ∂ν) < t' * ∫ q, q.2 * q.1 ∂ν := by
  have c : ContinuousAt (fun t : ℝ => t * (∫ q, q.2 * q.1 ∂ν) - κ * √(1 + t ^ 2) * ∫ q, q.2 ∂ν) t := by fun_prop
  have := (c.eventually (lt_mem_nhds (sub_pos.mpr hs))).filter_mono (nhdsWithin_le_nhds (s := Ioi t))
  obtain ⟨t', a, b⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨t', b, sub_pos.mp a⟩

/-- **`κ_*` is positive exactly when `inf_t D_0(t) < u²`.** -/
theorem kst_pos (hr : 0 < r) : 0 < kst ν r ↔ ⨅ t : ℝ, Dk ν 0 t < ENNReal.ofReal r := by
  have := h.p2
  refine ⟨fun hk => ?_, fun hi => ?_⟩
  · obtain ⟨κ', a, t, b⟩ := h.lt_kst le_rfl hk
    exact iInf_lt_iff.mpr ⟨t, (h.strict hr a b.le).1⟩
  · obtain ⟨t, ht⟩ := iInf_lt_iff.mp hi
    have t0 := h.t_nn le_rfl (ht.trans_le le_top)
    have zf := h.zf
    obtain ⟨t1, a, b, c⟩ := h.right le_rfl ht (h.need (ht.trans_le le_top)) ⟨t + 1, by linarith, by rw [zero_mul, zero_mul]; positivity⟩
    have cc : ContinuousAt (fun κ : ℝ => t1 * (∫ q, q.2 * q.1 ∂ν) - κ * √(1 + t1 ^ 2) * ∫ q, q.2 ∂ν) 0 := by fun_prop
    have := (cc.eventually (lt_mem_nhds (sub_pos.mpr c))).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨κ1, d, e⟩ := (this.and self_mem_nhdsWithin).exists
    have e : 0 < κ1 := e
    obtain ⟨α, α0, α1, H⟩ := mix_ex h.fml b (h.fin_of (sub_pos.mp d))
    have : Dk ν (α * κ1) t1 < ENNReal.ofReal r := H _ (Eventually.of_forall fun ω => by unfold hur; linarith)
    exact (mul_pos α0 e).trans_le (le_csSup h.bdd ⟨(mul_pos α0 e).le, iInf_lt_iff.mpr ⟨t1, this⟩⟩)

theorem tst_ex (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) : ∃ t : ℝ, 0 ≤ t ∧ Dk ν κ t ≤ ENNReal.ofReal r ∧ (t : EReal) ≤ tst ν r κ := by
  obtain ⟨κ', a, t0, b⟩ := h.lt_kst hκ hk
  have b0 := (h.strict hr a b.le).1
  exact ⟨t0, h.t_nn hκ (b0.trans_le le_top), b0.le, h.tst_ge b0.le⟩

/-- **The best alignment is finite and attained** when the reference margins can be below `κ`. -/
theorem tst_fin (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) (hz : ¬ ∀ᵐ q ∂ν, κ ≤ q.1) : ∃ T : ℝ, tst ν r κ = T ∧ Dk ν κ T ≤ ENNReal.ofReal r := by
  obtain ⟨t0, _, a, b⟩ := h.tst_ex hr hκ hk
  have key (c : ℝ) (hc : c ∈ Icc (-1:ℝ) 1) (hf : forb ν r κ c) : ∀ᶠ c' in 𝓝[Icc (-1:ℝ) 1] c, forb ν r κ c' := by
    have := h.forb_open hc hf
    have T : Tendsto (fun c' : ℝ => (κ, c')) (𝓝[Icc (-1:ℝ) 1] c) (𝓝[univ ×ˢ Icc (-1:ℝ) 1] (κ, c)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(Continuous.prodMk_right κ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with c' hc' using ⟨mem_univ _, hc'⟩
    exact T.eventually this
  have ic (t : ℝ) : ell t ∈ Icc (-1:ℝ) 1 := ⟨(ell_gt t).le, (ell_lt t).le⟩
  have nt : tst ν r κ ≠ ⊤ := fun ht => by
    have L : Tendsto ell atTop (𝓝[Icc (-1:ℝ) 1] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ic⟩
      have e : ell = fun t => Real.sin (Real.arctan t) := funext fun t => (Real.sin_arctan t).symm
      rw [e, ← Real.sin_pi_div_two]
      exact (Real.continuous_sin.tendsto _).comp (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (L.eventually (key 1 ⟨by norm_num, le_rfl⟩ (h.forb_one hz)))
    have : (T : EReal) < tst ν r κ := by rw [ht]; exact EReal.coe_lt_top T
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp this
    obtain ⟨hd, ht⟩ := lt_iSup_iff.mp ht
    exact (h.forb_iff hr.le).mp (hT t (EReal.coe_lt_coe_iff.mp ht).le) hd
  have nb : tst ν r κ ≠ ⊥ := fun hb => by rw [hb] at b; exact absurd b (by simp)
  refine ⟨(tst ν r κ).toReal, (EReal.coe_toReal nt nb).symm, ?_⟩
  set T := (tst ν r κ).toReal
  have eT : tst ν r κ = T := (EReal.coe_toReal nt nb).symm
  by_contra hh
  have := key _ (ic T) ((h.forb_iff hr.le).mpr hh)
  have L : Tendsto ell (𝓝 T) (𝓝[Icc (-1:ℝ) 1] (ell T)) := tendsto_nhdsWithin_iff.mpr ⟨ell_cont.continuousAt, Eventually.of_forall ic⟩
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp (L.eventually this)
  have : ((T - ε : ℝ) : EReal) < tst ν r κ := by rw [eT]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp this
  obtain ⟨hd, ht⟩ := lt_iSup_iff.mp ht
  have t1 := EReal.coe_lt_coe_iff.mp ht
  have t2 : t ≤ T := EReal.coe_le_coe_iff.mp ((h.tst_ge hd).trans_eq eT)
  exact (h.forb_iff hr.le).mp (hε (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)) hd

/-- **The best alignment decreases strictly in the margin.** -/
theorem tst_anti (hr : 0 < r) (hκ : 0 ≤ κ) (hκ' : κ < κ') (hk : κ' < kst ν r) : tst ν r κ' < tst ν r κ := by
  obtain ⟨T, e, hD⟩ := h.tst_fin hr (hκ.trans hκ'.le) hk (h.low κ' (hκ.trans_lt hκ'))
  obtain ⟨a, b⟩ := h.strict hr hκ' hD
  obtain ⟨t', c, d, -⟩ := h.right hκ a b.le (h.open_t b)
  rw [e]
  exact (EReal.coe_lt_coe_iff.mpr c).trans_le (h.tst_ge d.le)

/-- **No cost at zero margin** when the reference margins are nonnegative. -/
theorem tst_top (hr : 0 < r) (hz : ∀ᵐ q ∂ν, 0 ≤ q.1) : tst ν r 0 = ⊤ ∧ 0 < kst ν r := by
  obtain ⟨t, ht⟩ := h.zero_lim (h.zz hz) hr
  refine ⟨?_, (h.kst_pos hr).mpr (iInf_lt_iff.mpr ⟨t, ht⟩)⟩
  refine EReal.eq_top_iff_forall_lt _ |>.mpr fun y => ?_
  refine (EReal.coe_lt_coe_iff.mpr (show y < max t (y + 1) from (by linarith : y < y + 1).trans_le (le_max_right _ _))).trans_le (h.tst_ge ?_)
  exact (h.anti le_rfl hz (le_max_left _ _)).trans ht.le
end Sc
end Full
