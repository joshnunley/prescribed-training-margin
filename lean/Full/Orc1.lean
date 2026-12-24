import Full.Geo4
import Full.Sft
/-! **The oracle problem**: the scalar function `J_κ(c)` for alignments with the true direction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {γ : Measure ℝ} {κ c c0 r t : ℝ}

/-- Score deficit `κ - c G - √(1 - c²) N'` of a unit vector with inner product `c` with the true direction. -/
def odf (κ c : ℝ) (q : ℝ × ℝ) : ℝ := κ - c * q.1 - √(1 - c ^ 2) * q.2

/-- **The function `J_κ(c) = E (κ - c G - √(1 - c²) N')₊² - u² (1 - c²)`**, with `r = u²` and `γ` the law of `G`. -/
def orj (γ : Measure ℝ) (r κ c : ℝ) : ℝ := (∫ q, max 0 (odf κ c q) ^ 2 ∂(γ.prod g1)) - r * (1 - c ^ 2)

/-- **The oracle alignment** `c_or(κ)`, the largest `c` in `[0, 1]` with `J_κ(c) ≤ 0`. -/
def cor (γ : Measure ℝ) (r κ : ℝ) : ℝ := sSup {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ orj γ r κ c ≤ 0}

/-- Probability measures on the line with a second moment. -/
structure Oml (γ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure γ
  sq : MemLp (fun x : ℝ => x) 2 γ

theorem pos_cvx {a b α x : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hx : x ≤ (1 - α) * a + α * b) : max 0 x ^ 2 ≤ (1 - α) * max 0 a ^ 2 + α * max 0 b ^ 2 := by
  have a1 : max 0 x ≤ (1 - α) * max 0 a + α * max 0 b := by
    have h1' := sub_nonneg.mpr h1
    refine max_le (add_nonneg (mul_nonneg h1' (le_max_left _ _)) (mul_nonneg h0 (le_max_left _ _))) (hx.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1') (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
  refine (pow_le_pow_left₀ (le_max_left _ _) a1 2).trans ?_
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (max 0 a - max 0 b))]

theorem odf_bd {κ c0 c : ℝ} (hc : |c - c0| < 1) (q : ℝ × ℝ) : max 0 (odf κ c q) ≤ |κ| + (|c0| + 1) * |q.1| + |q.2| := by
  refine max_le (by positivity) ?_
  have a1 : |c| ≤ |c0| + 1 := by linarith [abs_sub_abs_le_abs_sub c c0]
  have a2 : √(1 - c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])
  have a3 : -(c * q.1) ≤ (|c0| + 1) * |q.1| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right a1 (abs_nonneg _))
  have a4 : -(√(1 - c ^ 2) * q.2) ≤ |q.2| := (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_of_le_one_left (abs_nonneg _) a2)
  unfold odf
  linarith [le_abs_self κ]

namespace Oml
variable (h : Oml γ)
include h

theorem p2 : IsProbabilityMeasure (γ.prod g1) := by have := h.prob; infer_instance
theorem gml : MemLp (fun q : ℝ × ℝ => q.1) 2 (γ.prod g1) := by have := h.prob; exact h.sq.comp_fst g1
theorem nml : MemLp (fun q : ℝ × ℝ => q.2) 2 (γ.prod g1) := by have := h.prob; exact g1_ml2.comp_snd γ
theorem oml (a b s : ℝ) : MemLp (fun q : ℝ × ℝ => max 0 (a - b * q.1 - s * q.2)) 2 (γ.prod g1) := by
  have := h.p2
  exact (MemLp.zero (ε := ℝ)).sup (((memLp_const _).sub (h.gml.const_mul b)).sub (h.nml.const_mul s))

theorem bd_int (κ c0 : ℝ) : Integrable (fun q : ℝ × ℝ => (|κ| + (|c0| + 1) * |q.1| + |q.2|) ^ 2) (γ.prod g1) := by
  have := h.p2
  have m1 : MemLp (fun q : ℝ × ℝ => |q.1|) 2 (γ.prod g1) := h.gml.norm
  have m2 : MemLp (fun q : ℝ × ℝ => |q.2|) 2 (γ.prod g1) := h.nml.norm
  have m0 : MemLp (fun _ : ℝ × ℝ => |κ|) 2 (γ.prod g1) := memLp_const _
  have m3 : MemLp (fun q : ℝ × ℝ => (|c0| + 1) * |q.1|) 2 (γ.prod g1) := m1.const_mul _
  have m4 : MemLp (fun q : ℝ × ℝ => |κ| + (|c0| + 1) * |q.1| + |q.2|) 2 (γ.prod g1) := (m0.add m3).add m2
  exact ml_sq m4

theorem odf_int_cont (κ : ℝ) : Continuous fun c => ∫ q, max 0 (odf κ c q) ^ 2 ∂(γ.prod g1) := by
  refine continuous_iff_continuousAt.mpr fun c0 => ?_
  have m (c : ℝ) : Measurable fun q : ℝ × ℝ => max 0 (odf κ c q) ^ 2 := by unfold odf; fun_prop
  have b : ∀ᶠ c in 𝓝 c0, ∀ᵐ q ∂(γ.prod g1), ‖max 0 (odf κ c q) ^ 2‖ ≤ (|κ| + (|c0| + 1) * |q.1| + |q.2|) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds c0 one_pos] with c hc
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) (odf_bd hc q) 2
  have k (q : ℝ × ℝ) : Continuous fun c => max 0 (odf κ c q) ^ 2 := by unfold odf; fun_prop
  exact continuousAt_of_dominated (Eventually.of_forall fun c => (m c).aestronglyMeasurable) b (h.bd_int κ c0) (Eventually.of_forall fun q => (k q).continuousAt)

theorem orj_cont (r κ : ℝ) : Continuous (orj γ r κ) := (h.odf_int_cont κ).sub (by fun_prop)

/-- The function in the coordinate `t` with `c = l(t)`. -/
theorem orj_t (r κ t : ℝ) : (1 + t ^ 2) * orj γ r κ (ell t) = (∫ q, max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2 ∂(γ.prod g1)) - r := by
  have sp := s_pos t
  have ss := s_sq t
  have e1 : √(1 - ell t ^ 2) = (√(1 + t ^ 2))⁻¹ := by rw [ell_sq, Real.sqrt_sq (inv_nonneg.mpr sp.le)]
  have e2 (q : ℝ × ℝ) : max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2 = (1 + t ^ 2) * max 0 (odf κ (ell t) q) ^ 2 := by
    have : κ * √(1 + t ^ 2) - t * q.1 - q.2 = √(1 + t ^ 2) * odf κ (ell t) q := by
      unfold odf; rw [e1, ell]; field_simp
    have e3 : max 0 (√(1 + t ^ 2) * odf κ (ell t) q) = √(1 + t ^ 2) * max 0 (odf κ (ell t) q) := by rw [mul_max_of_nonneg _ _ sp.le, mul_zero]
    rw [this, e3, mul_pow, ss]
  simp only [e2]
  have e4 : (1 + t ^ 2) * (r * (√(1 + t ^ 2))⁻¹ ^ 2) = r := by rw [inv_pow, ss]; field_simp
  rw [integral_const_mul, orj, ell_sq, mul_sub, e4]

/-- **Between a strictly feasible point and a feasible one everything is strictly feasible.** -/
theorem mid (hκ : 0 ≤ κ) {a b t : ℝ} (ha : orj γ r κ (ell a) < 0) (hb : orj γ r κ (ell b) ≤ 0) (h1 : a ≤ t) (h2 : t < b) : orj γ r κ (ell t) < 0 := by
  have := h.p2
  have P (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have ha := mul_neg_of_pos_of_neg (P a) ha
  have hb := mul_nonpos_of_nonneg_of_nonpos (P b).le hb
  rw [h.orj_t] at ha hb
  by_contra hc
  have hc := mul_nonneg (P t).le (not_lt.mp hc)
  rw [h.orj_t] at hc
  have ba : 0 < b - a := by linarith
  set α := (b - t) / (b - a) with hα
  have α0 : 0 < α := div_pos (by linarith) ba
  have α1 : α ≤ 1 := (div_le_one ba).mpr (by linarith)
  have et : t = (1 - α) * b + α * a := by rw [hα]; field_simp; ring
  have I (t : ℝ) : Integrable (fun q : ℝ × ℝ => max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2) (γ.prod g1) := by
    have := ml_sq (h.oml (κ * √(1 + t ^ 2)) t 1)
    simpa only [one_mul] using this
  have le : ∫ q, max 0 (κ * √(1 + t ^ 2) - t * q.1 - q.2) ^ 2 ∂(γ.prod g1) ≤ ∫ q, ((1 - α) * max 0 (κ * √(1 + b ^ 2) - b * q.1 - q.2) ^ 2 + α * max 0 (κ * √(1 + a ^ 2) - a * q.1 - q.2) ^ 2) ∂(γ.prod g1) := by
    refine integral_mono (I t) (((I b).const_mul _).add ((I a).const_mul _)) fun q => pos_cvx α0.le α1 ?_
    have := mul_le_mul_of_nonneg_left (s_cvx b a α0.le α1) hκ
    rw [← et] at this
    have e : t * q.1 = ((1 - α) * b + α * a) * q.1 := by rw [← et]
    rw [e]; linarith
  rw [integral_add ((I b).const_mul _) ((I a).const_mul _), integral_const_mul, integral_const_mul] at le
  nlinarith [mul_lt_mul_of_pos_left (sub_neg.mp ha) α0, mul_le_mul_of_nonneg_left (sub_nonpos.mp hb) (sub_nonneg.mpr α1)]

/-- **The oracle alignment.** It is attained, larger than any strictly feasible value, and the limit of strictly feasible values unless it is one. -/
theorem cor_spec (hκ : 0 ≤ κ) (h0 : 0 ≤ c0) (h1 : c0 < 1) (hJ : orj γ r κ c0 < 0) :
    IsGreatest {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ orj γ r κ c ≤ 0} (cor γ r κ) ∧ c0 < cor γ r κ ∧ (cor γ r κ < 1 → ∀ ε > 0, ∃ τ > 0, cor γ r κ - ε < ell τ ∧ orj γ r κ (ell τ) < 0) := by
  have cj := h.orj_cont r κ
  have cS : IsCompact {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ orj γ r κ c ≤ 0} := isCompact_Icc.inter_right (isClosed_le cj continuous_const)
  have G : IsGreatest {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ orj γ r κ c ≤ 0} (cor γ r κ) := cS.isGreatest_sSup ⟨c0, ⟨h0, h1.le⟩, hJ.le⟩
  have lt : c0 < cor γ r κ := by
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp (cj.continuousAt.eventually (gt_mem_nhds hJ))
    set c' := min (c0 + δ / 2) 1
    have a1 : c0 < c' := lt_min (by linarith) h1
    have a2 : c' ≤ c0 + δ / 2 := min_le_left _ _
    exact a1.trans_le (G.2 ⟨⟨h0.trans a1.le, min_le_right _ _⟩, (hδ (y := c') (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)).le⟩)
  refine ⟨G, lt, fun hc ε hε => ?_⟩
  have e0 := ell_inv (c := c0) (by linarith) h1
  have e1 := ell_inv (c := cor γ r κ) (by linarith) hc
  set a := c0 / √(1 - c0 ^ 2)
  set b := cor γ r κ / √(1 - cor γ r κ ^ 2)
  have ab : a < b := ell_mono.lt_iff_lt.mp (by rw [e0, e1]; exact lt)
  have a0 : 0 ≤ a := by have := Real.sqrt_nonneg (1 - c0 ^ 2); positivity
  have ev : ∀ᶠ τ in 𝓝[<] b, cor γ r κ - ε < ell τ := (ell_cont.continuousAt.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by rw [e1]; linarith))
  obtain ⟨τ, h2, h3⟩ := (ev.and (Ioo_mem_nhdsLT ab)).exists
  exact ⟨τ, a0.trans_lt h3.1, h2, h.mid hκ (by rw [e0]; exact hJ) (by rw [e1]; exact G.1.2) h3.1.le h3.2⟩

/-- `J_κ(1) ≤ 0` only if `G ≥ κ` almost surely. -/
theorem orj_one (hJ : orj γ r κ 1 ≤ 0) : ∀ᵐ x ∂γ, κ ≤ x := by
  have := h.prob
  have i := ml_sq (h.oml κ 1 √(1 - 1 ^ 2))
  have e : ∫ q, max 0 (odf κ 1 q) ^ 2 ∂(γ.prod g1) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    unfold orj at hJ; simpa using hJ
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i).mp e
  have z2 : ∀ᵐ q ∂(γ.prod g1), κ ≤ q.1 := by
    filter_upwards [z] with q hq
    have hq : max 0 (odf κ 1 q) ^ 2 = 0 := hq
    have := max_eq_left_iff.mp (pow_eq_zero_iff two_ne_zero |>.mp hq)
    unfold odf at this
    simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, one_mul, sub_zero] at this
    linarith
  rw [← (measurePreserving_fst (μ := γ) (ν := g1)).map_eq]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr z2
end Oml
end Full
