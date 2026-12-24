import Full.Qd3
import Full.End3
/-! **The square-root law for `t_κ`** just below the largest margin. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ t r : ℝ} {y : ℝ × ℝ}

/-- The second-order expansion at a critical point. -/
theorem quot2 {f g : ℝ → ℝ} {T B : ℝ} (h1 : ∀ᶠ t in 𝓝 T, HasDerivAt f (g t) t) (h0 : g T = 0) (h2 : HasDerivAt g B T) :
    Tendsto (fun t => (f t - f T) / (t - T) ^ 2) (𝓝[≠] T) (𝓝 (B / 2)) := by
  have sq (t : ℝ) : HasDerivAt (fun t : ℝ => (t - T) ^ 2) (2 * (t - T)) t := by
    have := ((hasDerivAt_id t).sub_const T).pow 2
    exact this.congr_deriv (by simp)
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun t => 2 * (t - T)) ?_ (Eventually.of_forall sq) ?_ ?_ ?_ ?_
  · exact (h1.mono fun t ht => ht.sub_const (f T)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  · have := (h1.self_of_nhds.continuousAt.tendsto.sub_const (f T)).mono_left (nhdsWithin_le_nhds (s := {T}ᶜ))
    rwa [sub_self] at this
  · have := (sq T).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {T}ᶜ))
    simpa using this
  · have := (hasDerivAt_iff_tendsto_slope.mp h2).div_const 2
    refine this.congr fun t => ?_
    rw [slope_def_field, h0, sub_zero, div_div, mul_comm (t - T)]

namespace Sc
variable (h : Sc ν)
include h

theorem Ml_cont (hy : y ∈ Rgn ν) : ContinuousAt (Ml ν) y := by
  have := h.prob
  obtain ⟨L, a, -⟩ := h.lam_der hy
  exact ContinuousAt.comp (g := Iw ν fun _ => 1) (f := fun y => (y, lam ν y)) (h.Iw_der measurable_const (memLp_const _) (y, lam ν y)).hasFDerivAt.continuousAt (continuousAt_id.prodMk a.hasFDerivAt.continuousAt)

/-- **Expansion of `t_κ`**: `(t_κ - t_*) / √(κ_* - κ)` tends to `√(2 ∂_κ D / ∂_tt D)`, with both derivatives strictly positive. -/
theorem root_law (hr : 0 < r) (hk : 0 < kst ν r) {T : ℝ} (hT : Dk ν (kst ν r) T = ENNReal.ofReal r) (hu : ∀ t, Dk ν (kst ν r) t ≤ ENNReal.ofReal r → t = T)
    (hs : kst ν r * √(1 + T ^ 2) * (∫ q, q.2 ∂ν) < T * (∫ q, q.2 * q.1 ∂ν)) :
    0 < deriv (fun κ => (Dk ν κ T).toReal) (kst ν r) ∧ 0 < deriv (deriv fun t => (Dk ν (kst ν r) t).toReal) T ∧
    Tendsto (fun κ => ((tst ν r κ).toReal - T) / √(kst ν r - κ)) (𝓝[<] kst ν r)
      (𝓝 √(2 * deriv (fun κ => (Dk ν κ T).toReal) (kst ν r) / deriv (deriv fun t => (Dk ν (kst ν r) t).toReal) T)) := by
  set K := kst ν r
  have hy : (K * √(1 + T ^ 2), T) ∈ Rgn ν := hs
  obtain ⟨B, b1, b2⟩ := h.Dk_tt hs
  have near : ∀ᶠ t in 𝓝 T, (K * √(1 + t ^ 2), t) ∈ Rgn ν := (crv K T).continuousAt.eventually ((Rgn_open ν).mem_nhds hy)
  have g1 : ∀ᶠ t in 𝓝 T, HasDerivAt (fun t => (Dk ν K t).toReal) (Dt ν K t) t := near.mono fun t ht => h.Dk_t ht
  have eA := (h.Dk_kap hs).deriv
  have eB : deriv (deriv fun t => (Dk ν K t).toReal) T = B := by
    have : deriv (fun t => (Dk ν K t).toReal) =ᶠ[𝓝 T] Dt ν K := g1.mono fun t ht => ht.deriv
    rw [this.deriv_eq, b1.deriv]
  rw [eA, eB]
  set A := 2 * √(1 + T ^ 2) * Ml ν (K * √(1 + T ^ 2), T)
  have hA : 0 < A := mul_pos (mul_pos two_pos (s_pos T)) (h.Ml_pos _)
  have hB : 0 < B := by
    refine lt_of_lt_of_le ?_ b2
    have p1 : 0 ≤ ∫ q, (K * ell T - q.1) ^ 2 * pP (Lq q ((K * √(1 + T ^ 2), T), lam ν (K * √(1 + T ^ 2), T))) ∂ν := integral_nonneg fun q => mul_nonneg (sq_nonneg _) (pP_nn _)
    have p2 : 0 < 2 * K * (√(1 + T ^ 2))⁻¹ ^ 3 * Ml ν (K * √(1 + T ^ 2), T) := mul_pos (mul_pos (mul_pos two_pos hk) (pow_pos (inv_pos.mpr (s_pos T)) 3)) (h.Ml_pos _)
    linarith
  refine ⟨hA, hB, ?_⟩
  obtain ⟨n1, n2⟩ := h.near_kst hr hk hT hu
  have rT : (Dk ν K T).toReal = r := by rw [hT, ENNReal.toReal_ofReal hr.le]
  -- the critical point
  have crit : Dt ν K T = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun t => (Dk ν K t).toReal) ?_ g1.self_of_nhds
    filter_upwards [near] with t ht
    rw [rT]
    have := h.ge_kst hr hk t
    rw [(h.Dk_ev ht).1] at this ⊢
    exact ((ENNReal.ofReal_le_ofReal_iff (h.Dk_ev ht).2).mp this).trans_eq (ENNReal.toReal_ofReal (h.Dk_ev ht).2).symm
  have Q := quot2 g1 crit b1
  have pos : ∀ᶠ κ in 𝓝[<] K, 0 < κ ∧ κ < K := by filter_upwards [Ioo_mem_nhdsLT hk] with κ a using a
  have n3 : Tendsto (fun κ => (tst ν r κ).toReal) (𝓝[<] K) (𝓝[≠] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨n2, pos.mono fun κ a => (n1 κ a.1 a.2).1.ne'⟩
  have Q := Q.comp n3
  -- the mean value theorem in the margin
  have mv : ∀ᶠ κ in 𝓝[<] K, ∃ x, (κ < x ∧ x < K) ∧ 2 * √(1 + (tst ν r κ).toReal ^ 2) * Ml ν (x * √(1 + (tst ν r κ).toReal ^ 2), (tst ν r κ).toReal) = ((Dk ν K (tst ν r κ).toReal).toReal - r) / (K - κ) := by
    filter_upwards [pos, n2.eventually near] with κ a b
    obtain ⟨c1, c2, c3⟩ := n1 κ a.1 a.2
    set t := (tst ν r κ).toReal
    have reg (x : ℝ) (hx : x ≤ K) : x * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν := by
      refine lt_of_le_of_lt ?_ b
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (s_pos t).le) h.fm.le
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope (fun x => (Dk ν x t).toReal) (fun x => 2 * √(1 + t ^ 2) * Ml ν (x * √(1 + t ^ 2), t)) a.2
      (fun x hx => (h.Dk_kap (reg x hx.2)).continuousAt.continuousWithinAt) (fun x hx => h.Dk_kap (reg x hx.2.le))
    have rk : (Dk ν κ t).toReal = r := by rw [c3, ENNReal.toReal_ofReal hr.le]
    rw [rk] at e
    exact ⟨x, hx, e⟩
  obtain ⟨x, hx⟩ := mv.choice
  have lx : Tendsto x (𝓝[<] K) (𝓝 K) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds (hx.mono fun κ a => a.1.1.le) (hx.mono fun κ a => a.1.2.le)
  have lA : Tendsto (fun κ => 2 * √(1 + (tst ν r κ).toReal ^ 2) * Ml ν (x κ * √(1 + (tst ν r κ).toReal ^ 2), (tst ν r κ).toReal)) (𝓝[<] K) (𝓝 A) := by
    have c1 : Tendsto (fun κ => √(1 + (tst ν r κ).toReal ^ 2)) (𝓝[<] K) (𝓝 √(1 + T ^ 2)) := ((n2.pow 2).const_add 1).sqrt
    exact (c1.const_mul 2).mul ((h.Ml_cont hy).tendsto.comp ((lx.mul c1).prodMk_nhds n2))
  have lim := (lA.div Q (by positivity)).sqrt
  have e : A / (B / 2) = 2 * A / B := by field_simp
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [pos, hx] with κ a b
  obtain ⟨c1, -, -⟩ := n1 κ a.1 a.2
  simp only [Function.comp, Pi.div_apply]
  rw [b.2, rT]
  set t := (tst ν r κ).toReal
  have p1 : 0 < K - κ := sub_pos.mpr a.2
  have p2 : 0 < t - T := sub_pos.mpr c1
  -- the numerator is positive
  have p3 : 0 < (Dk ν K t).toReal - r := by
    have : 0 < ((Dk ν K t).toReal - r) / (K - κ) := by rw [← b.2]; exact mul_pos (mul_pos two_pos (s_pos t)) (h.Ml_pos _)
    exact (div_pos_iff_of_pos_right p1).mp this
  have e : ((Dk ν K t).toReal - r) / (K - κ) / (((Dk ν K t).toReal - r) / (t - T) ^ 2) = (t - T) ^ 2 / (K - κ) := by field_simp
  rw [e, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq p2.le]
end Sc
end Full
