import Full.End2
import Full.Th2a
/-! **The point `t_*` at the largest margin**, and convergence of `t_κ` to it. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {r v κ κ' c t t' : ℝ}

theorem ell_mem (t : ℝ) : ell t ∈ Icc (-1:ℝ) 1 := ⟨(ell_gt t).le, (ell_lt t).le⟩

namespace Sc
variable (h : Sc ν)
include h

theorem ge_kst (hr : 0 < r) (hk : 0 < kst ν r) (t : ℝ) : ENNReal.ofReal r ≤ Dk ν (kst ν r) t := by
  by_contra hc
  obtain ⟨κ', a, t', b⟩ := h.up_level hk.le (not_le.mp hc)
  exact h.gt_kst hr a t' b.le

/-- **There is a unique `t_*` with `D_{κ_*}(t_*) = u²`.** It is positive and satisfies the mean condition strictly. All other `t` have larger cost. -/
theorem at_kst (hr : 0 < r) (hk : 0 < kst ν r) : ∃ T : ℝ, 0 < T ∧ Dk ν (kst ν r) T = ENNReal.ofReal r ∧ kst ν r * √(1 + T ^ 2) * (∫ q, q.2 ∂ν) < T * (∫ q, q.2 * q.1 ∂ν) ∧ ∀ t, Dk ν (kst ν r) t ≤ ENNReal.ofReal r → t = T := by
  set K := kst ν r
  obtain ⟨T0, e0, -⟩ := h.tst_fin hr (show 0 ≤ K / 2 by linarith) (show K / 2 < K by linarith) (h.low _ (by linarith))
  have ex : ∃ T, Dk ν K T ≤ ENNReal.ofReal r := by
    by_contra hc
    push Not at hc
    have f := h.forb_unif (r := r) (κ := K) ((isCompact_Icc (a := (0:ℝ)) (b := T0)).image ell_cont) (by rintro _ ⟨t, _, rfl⟩; exact ell_mem t) (by rintro _ ⟨t, _, rfl⟩; exact (h.forb_iff hr.le).mpr (not_le.mpr (hc t)))
    obtain ⟨κ, a, b⟩ := ((f.filter_mono (nhdsWithin_le_nhds (s := Iio K))).and (Ioo_mem_nhdsLT (show K / 2 < K by linarith))).exists
    have κ0 : 0 ≤ κ := by linarith [b.1]
    obtain ⟨t, t0, d, _⟩ := h.tst_ex hr κ0 b.2
    have : t ≤ T0 := EReal.coe_le_coe_iff.mp ((h.tst_ge ((Sc.dk_mono b.1.le t).trans d)).trans_eq e0)
    exact (h.forb_iff hr.le).mp (a _ ⟨t, ⟨t0, this⟩, rfl⟩) d
  obtain ⟨T, hT⟩ := ex
  have eq : Dk ν K T = ENNReal.ofReal r := le_antisymm hT (h.ge_kst hr hk T)
  have st : K * √(1 + T ^ 2) * (∫ q, q.2 ∂ν) < T * (∫ q, q.2 * q.1 ∂ν) := by
    refine lt_of_le_of_ne (h.need (hT.trans_lt ENNReal.ofReal_lt_top)) fun hb => ?_
    obtain ⟨t', ht'⟩ := h.inward hr hb hT
    exact absurd (h.ge_kst hr hk t') (not_le.mpr ht')
  refine ⟨T, ?_, eq, st, fun t ht => ?_⟩
  · exact (pos_iff_pos_of_mul_pos ((mul_pos (mul_pos hk (s_pos T)) h.fm).trans st)).mpr h.zf
  · by_contra hne
    obtain ⟨κ', a, b⟩ := h.mid hk hr.le ht hT hne
    exact h.gt_kst hr a _ b

/-- `t_κ` lies above `t_*` and tends to it, and has cost exactly `u²`. -/
theorem near_kst (hr : 0 < r) (hk : 0 < kst ν r) {T : ℝ} (hT : Dk ν (kst ν r) T = ENNReal.ofReal r) (hu : ∀ t, Dk ν (kst ν r) t ≤ ENNReal.ofReal r → t = T) :
    (∀ κ, 0 < κ → κ < kst ν r → T < (tst ν r κ).toReal ∧ tst ν r κ = (tst ν r κ).toReal ∧ Dk ν κ (tst ν r κ).toReal = ENNReal.ofReal r) ∧ Tendsto (fun κ => (tst ν r κ).toReal) (𝓝[<] kst ν r) (𝓝 T) := by
  set K := kst ν r
  have P (κ : ℝ) (h0 : 0 < κ) (h1 : κ < K) : T < (tst ν r κ).toReal ∧ tst ν r κ = (tst ν r κ).toReal ∧ Dk ν κ (tst ν r κ).toReal = ENNReal.ofReal r := by
    obtain ⟨T1, e, d⟩ := h.tst_fin hr h0.le h1 (h.low _ h0)
    rw [e, EReal.toReal_coe]
    obtain ⟨a, b⟩ := h.strict hr h1 hT.le
    obtain ⟨t', c1, c2, -⟩ := h.right h0.le a b.le (h.open_t b)
    refine ⟨c1.trans_le (EReal.coe_le_coe_iff.mp ((h.tst_ge c2.le).trans_eq e)), rfl, le_antisymm d (not_lt.mp fun hlt => ?_)⟩
    obtain ⟨κ2, c3, t2, c4⟩ := h.up_level h0.le hlt
    -- a strictly better point to the right of the supremum
    have nd := h.need (hlt.trans_le le_top)
    have zf := h.zf
    have ex : ∃ t'' > T1, κ * √(1 + t'' ^ 2) * (∫ q, q.2 ∂ν) < t'' * ∫ q, q.2 * q.1 ∂ν := by
      rcases nd.lt_or_eq with hh | hh
      · exact h.open_t hh
      · have key {t : ℝ} : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) = √(1 + t ^ 2) * (κ * ∫ q, q.2 ∂ν) := by ring
        have el (t : ℝ) : t = √(1 + t ^ 2) * ell t := by unfold ell; field_simp [(s_pos t).ne']
        have nd1 : κ * (∫ q, q.2 ∂ν) = ell T1 * ∫ q, q.2 * q.1 ∂ν := by
          rw [key] at hh
          have : √(1 + T1 ^ 2) * (κ * ∫ q, q.2 ∂ν) = √(1 + T1 ^ 2) * (ell T1 * ∫ q, q.2 * q.1 ∂ν) := by rw [← mul_assoc _ (ell T1), ← el]; exact hh
          exact mul_left_cancel₀ (s_pos T1).ne' this
        refine ⟨T1 + 1, by linarith, ?_⟩
        have a := mul_lt_mul_of_pos_right (ell_mono (show T1 < T1 + 1 by linarith)) zf
        have b := mul_lt_mul_of_pos_left (nd1.trans_lt a) (s_pos (T1 + 1))
        rw [key]
        calc _ < √(1 + (T1 + 1) ^ 2) * (ell (T1 + 1) * ∫ q, q.2 * q.1 ∂ν) := b
          _ = _ := by rw [← mul_assoc, ← el]
    obtain ⟨t3, c5, c6, -⟩ := h.right h0.le hlt nd ex
    exact absurd (EReal.coe_le_coe_iff.mp ((h.tst_ge c6.le).trans_eq e)) (not_le.mpr c5)
  refine ⟨P, ?_⟩
  obtain ⟨T0, e0, -⟩ := h.tst_fin hr (show 0 ≤ K / 2 by linarith) (show K / 2 < K by linarith) (h.low _ (by linarith))
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hk] with κ hκ using hb.trans (P κ hκ.1 hκ.2).1
  · have f := h.forb_unif (r := r) (κ := K) ((isCompact_Icc (a := b) (b := T0)).image ell_cont) (by rintro _ ⟨t, _, rfl⟩; exact ell_mem t)
      (by rintro _ ⟨t, ht, rfl⟩; exact (h.forb_iff hr.le).mpr fun hh => absurd (hu t hh) (hb.trans_le ht.1).ne')
    filter_upwards [f.filter_mono (nhdsWithin_le_nhds (s := Iio K)), Ioo_mem_nhdsLT (show K / 2 < K by linarith)] with κ a hκ
    obtain ⟨p1, p2, p3⟩ := P κ (by linarith [hκ.1]) hκ.2
    by_contra hc
    have : (tst ν r κ).toReal ≤ T0 := EReal.coe_le_coe_iff.mp ((h.tst_ge ((Sc.dk_mono hκ.1.le _).trans p3.le)).trans_eq e0)
    exact (h.forb_iff hr.le).mp (a _ ⟨_, ⟨not_lt.mp hc, this⟩, rfl⟩) p3.le
end Sc
end Full
