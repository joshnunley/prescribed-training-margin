import Full.Orc8
import Full.Eg1
/-! **The oracle gap**: the largest margin, and the penalty form of the cost. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open TrainingMargin.Cost
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {γ : Measure ℝ} {f : ℝ → ℝ} {p r κ κ' c t T ε : ℝ}

/-- The objective of equation (20) with multiplier `τ`, where `l` is the alignment with the fitted direction. The observation is `B = ζ - ((1 - p)/p) F`. -/
def pen (f : ℝ → ℝ) (p r κ l τ : ℝ) : ℝ :=
  (∫ ω, max 0 (κ - l * (ω.1.1 - (1 - p) / p * ω.1.2) - √(1 - l ^ 2) * ω.2 - τ * ω.1.2) ^ 2 ∂((zfl dU (U1 f) p).prod g1)) - (∫ q, q.2 ^ 2 ∂(zfl dU (U1 f) p)) * (τ - l * ((1 - p) / p)) ^ 2 - r * (1 - l ^ 2)

theorem sr_ell (t : ℝ) : √(1 - ell t ^ 2) = (√(1 + t ^ 2))⁻¹ := by
  rw [ell_sq]; exact Real.sqrt_sq (inv_nonneg.mpr (s_pos t).le)

/-- The substitution `λ = √(1 + t²) (τ - l β)`. -/
theorem pen_sub (f : ℝ → ℝ) (p r κ t τ : ℝ) : (1 + t ^ 2) * pen f p r κ (ell t) τ =
    ((∫ ω, max 0 (hur κ t ω - √(1 + t ^ 2) * (τ - ell t * ((1 - p) / p)) * Fo ω) ^ 2 ∂((zfl dU (U1 f) p).prod g1)) - (√(1 + t ^ 2) * (τ - ell t * ((1 - p) / p))) ^ 2 * ∫ q, q.2 ^ 2 ∂(zfl dU (U1 f) p)) - r := by
  have sp := s_pos t
  have ss := s_sq t
  have e1 : (1 + t ^ 2) * (1 - ell t ^ 2) = 1 := by rw [ell_sq, inv_pow, ss]; exact mul_inv_cancel₀ (by positivity)
  have e2 (ω : (ℝ × ℝ) × ℝ) : (1 + t ^ 2) * max 0 (κ - ell t * (ω.1.1 - (1 - p) / p * ω.1.2) - √(1 - ell t ^ 2) * ω.2 - τ * ω.1.2) ^ 2 = max 0 (hur κ t ω - √(1 + t ^ 2) * (τ - ell t * ((1 - p) / p)) * Fo ω) ^ 2 := by
    have a : hur κ t ω - √(1 + t ^ 2) * (τ - ell t * ((1 - p) / p)) * Fo ω = √(1 + t ^ 2) * (κ - ell t * (ω.1.1 - (1 - p) / p * ω.1.2) - √(1 - ell t ^ 2) * ω.2 - τ * ω.1.2) := by
      have b : √(1 + t ^ 2) * ell t = t := by unfold ell; field_simp
      have c : √(1 + t ^ 2) * √(1 - ell t ^ 2) = 1 := by rw [sr_ell]; exact mul_inv_cancel₀ sp.ne'
      unfold hur Fo; linear_combination ω.1.1 * b + ω.2 * c
    rw [a, ← mul_zero (√(1 + t ^ 2)), ← mul_max_of_nonneg _ _ sp.le, mul_zero, mul_pow, ss]
  unfold pen
  rw [mul_sub, mul_sub, ← integral_const_mul]
  simp only [e2]
  rw [mul_pow, ss]
  linear_combination (-r) * e1

theorem Oml.orj_mono (h : Oml γ) (hκ : κ ≤ κ') (r c : ℝ) : orj γ r κ c ≤ orj γ r κ' c := by
  have := h.p2
  have i (κ : ℝ) : Integrable (fun q => max 0 (odf κ c q) ^ 2) (γ.prod g1) := ml_sq (h.oml κ c (√(1 - c ^ 2)))
  refine sub_le_sub_right (integral_mono (i κ) (i κ') fun q => ?_) _
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by unfold odf; linarith)) 2

/-- A sequence of sizes with ratio tending to `r`. -/
theorem ex_seq (hr : 0 < r) : ∃ n d : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r) ∧ ∀ k, 0 < d k := by
  refine ⟨fun k => k + 1, fun k => ⌊r * (k + 1 : ℕ)⌋₊ + 1, tendsto_add_atTop_nat 1, ?_, fun k => Nat.succ_pos _⟩
  have a := (tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have b := (a.add tendsto_one_div_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
  rw [add_zero] at b
  refine b.congr fun k => ?_
  simp only [Function.comp]
  push_cast; ring

namespace Sc
variable (h : Sc ν)
include h

theorem strict_pt (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) : ∃ t, 0 < t ∧ Dk ν κ t < ENNReal.ofReal r := by
  obtain ⟨κ', a, t0, b⟩ := h.lt_kst hκ hk
  have b0 := (h.strict hr a b.le).1
  refine ⟨t0, lt_of_le_of_ne (h.t_nn hκ (b0.trans_le le_top)) fun e => ?_, b0⟩
  have c := (h.strict hr a b.le).2
  rw [← e, zero_mul] at c
  exact absurd c (not_lt.mpr (mul_nonneg (mul_nonneg hκ (Real.sqrt_nonneg _)) h.fm.le))
end Sc

namespace Cls
variable (C : Cls f)
include C

/-- **Equation (20).** -/
theorem penalty (H : Mx dU (U1 f) r p) (hs : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂(zfl dU (U1 f) p)) < t * ∫ q, q.2 * q.1 ∂(zfl dU (U1 f) p)) :
    IsGreatest (range (pen f p r κ (ell t))) (((Dk (zfl dU (U1 f) p) κ t).toReal - r) / (1 + t ^ 2)) ∧ pen f p r κ (ell t) 0 = orj (mlw f) r κ (√p * ell t) := by
  have hp := H.p0; have h1 := H.uni.mem.2
  have h := C.sc hp h1
  have sp := s_pos t
  have p2 : 0 < 1 + t ^ 2 := by positivity
  constructor
  · obtain ⟨⟨l, hl⟩, ub⟩ := h.lagrange hs
    constructor
    · refine ⟨l / √(1 + t ^ 2) + ell t * ((1 - p) / p), ?_⟩
      rw [eq_div_iff p2.ne', mul_comm, pen_sub, ← hl]
      have : √(1 + t ^ 2) * (l / √(1 + t ^ 2) + ell t * ((1 - p) / p) - ell t * ((1 - p) / p)) = l := by field_simp; ring
      rw [this]
    · rintro _ ⟨τ, rfl⟩
      rw [le_div_iff₀ p2, mul_comm, pen_sub]
      exact sub_le_sub_right (ub ⟨_, rfl⟩) _
  · refine mul_left_cancel₀ p2.ne' ?_
    have q0 : 0 < 1 - p := by linarith
    have e : √(1 + t ^ 2) * (0 - ell t * ((1 - p) / p)) = -(t * ((1 - p) / p)) := by unfold ell; field_simp; ring
    have a := h.dual_eq κ t (-(t * ((1 - p) / p)))
    rw [C.J_B hp h1, dualValue, h.af_eq, af, C.f_two H.r0 H.uni] at a
    rw [pen_sub, e, C.orj_B hp.le h1.le, C.f_two H.r0 H.uni, a]
    field_simp; ring

/-- Near-maximal classifiers have the alignment `√p l(t_*)`. -/
theorem near_ali (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) (hε : 0 < ε) : ∃ δ > 0, ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r) →
    ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn (mrg z - δ) w z ∧ ε ≤ |⟪w, v k⟫ - √p * ell T|}) atTop (𝓝 0) := by
  set c0 := √p * ell T with hc0
  have c0m : c0 ∈ Icc (-1:ℝ) 1 := by
    have a1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
    have a2 := ell_mem T
    have := Real.sqrt_nonneg p
    constructor <;> nlinarith [a2.1, a2.2]
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, ∀ c ∈ Icc (-1:ℝ) 1, ε ≤ |c - c0| → η ≤ |risk f c - risk f c0| := by
    have cK : IsCompact (Icc (-1:ℝ) 1 ∩ {c | ε ≤ |c - c0|}) := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    rcases (Icc (-1:ℝ) 1 ∩ {c | ε ≤ |c - c0|}).eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun c hc h => absurd (show c ∈ Icc (-1:ℝ) 1 ∩ {c | ε ≤ |c - c0|} from ⟨hc, h⟩) (by rw [e]; exact notMem_empty c)⟩
    · obtain ⟨m, ⟨m1, m2⟩, m3⟩ := cK.exists_isMinOn ne (f := fun c => |risk f c - risk f c0|) ((C.risk_cont.sub continuous_const).abs.continuousOn)
      refine ⟨|risk f m - risk f c0|, abs_pos.mpr (sub_ne_zero.mpr ?_), fun c hc h => m3 ⟨hc, h⟩⟩
      have mc : m ≠ c0 := fun e => by
        have : ε ≤ |m - c0| := m2
        rw [e, sub_self, abs_zero] at this; linarith
      rcases lt_or_gt_of_ne mc with g | g
      · exact (C.risk_lt m1.1 g c0m.2).ne'
      · exact (C.risk_lt c0m.1 g m1.2).ne
  obtain ⟨δ, δ0, h⟩ := C.near_max H hT hk η0
  refine ⟨δ, δ0, fun n d hn hd v hv => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h n d hn hd v hv) (fun _ => zero_le) fun k => measure_mono ?_
  rintro z ⟨w, a, b⟩
  exact ⟨w, a, by rw [C.terr_eq (hv k) a.1]; exact hη _ (ip_mem (hv k) a.1) b⟩

theorem ali_mem (H : Mx dU (U1 f) r p) (ht : 0 < t) : 0 < √p * ell t ∧ √p * ell t < 1 := by
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  have ep : 0 < ell t := by have := ell_mono ht; rwa [show ell 0 = 0 by simp [ell]] at this
  exact ⟨mul_pos sp ep, by nlinarith [ell_lt t]⟩

/-- **At the largest margin the oracle and the learned alignments coincide.** -/
theorem cor_max (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) :
    IsGreatest {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ orj (mlw f) r (kst (zfl dU (U1 f) p) r) c ≤ 0} (√p * ell T) := by
  have hp := H.p0; have h1 := H.uni.mem.2; have r0 := H.r0
  have h := C.sc hp h1
  have o := C.oml
  set K := kst (zfl dU (U1 f) p) r with hK
  have sp := Real.sqrt_pos.mpr hp
  have s1 : √p ≤ 1 := Real.sqrt_le_one.mpr h1.le
  have ep {t : ℝ} (ht : 0 < t) : 0 < ell t := by have := ell_mono ht; rwa [show ell 0 = 0 by simp [ell]] at this
  have em {t : ℝ} (ht : 0 < t) : √p * ell t < 1 := by nlinarith [ell_lt t, ep ht]
  refine ⟨⟨⟨(mul_pos sp (ep hT.pos)).le, (em hT.pos).le⟩, C.gap_le H hT.eq.le⟩, fun c hc => ?_⟩
  by_contra hh
  push Not at hh
  set ε := (c - √p * ell T) / 2 with hε
  have ε0 : 0 < ε := by linarith
  obtain ⟨δ, δ0, near⟩ := C.near_ali H hT hk ε0
  set κ := max 0 (K - δ / 2) with hκ
  have k0 : 0 ≤ κ := le_max_left _ _
  have k1 : κ < K := max_lt hk (by linarith)
  have k2 : K - δ / 2 ≤ κ := le_max_right _ _
  obtain ⟨t0, t1, t2⟩ := h.strict_pt r0 k0 k1
  have J := C.gap_lt H k0 t1 t2.le t2
  obtain ⟨G, -, -⟩ := o.cor_spec k0 (mul_pos sp (ep t1)).le (em t1) J
  have g1 : c ≤ cor (mlw f) r κ := G.2 ⟨hc.1, (o.orj_mono k1.le r c).trans hc.2⟩
  obtain ⟨n, d, hn, hd, d0⟩ := ex_seq r0
  let v : ∀ k, Ed (d k) := fun k => EuclideanSpace.single ⟨0, d0 k⟩ 1
  have hv (k) : ‖v k‖ = 1 := by simp [v]
  have A1 := near n d hn hd v hv
  have A2 := C.oracle r0 k0 (mul_pos sp (ep t1)).le (em t1) J hn hd v hv ε0
  have A3 := C.largest H hk (show 0 < δ / 2 by linarith) hn hd v hv
  have A := (A1.add A2).add A3
  rw [add_zero, add_zero] at A
  have B (k) : (1:ℝ≥0∞) ≤ smd f (n k) (v k) {z | ∃ w, Mgn (mrg z - δ) w z ∧ ε ≤ |⟪w, v k⟫ - √p * ell T|} +
      smd f (n k) (v k) {z | ¬ ((∃ w, Mgn κ w z ∧ cor (mlw f) r κ - ε < ⟪w, v k⟫) ∧ ∀ w, Mgn κ w z → ⟪w, v k⟫ < cor (mlw f) r κ + ε)} + smd f (n k) (v k) {z | δ / 2 ≤ |mrg z - K|} := by
    have := C.smd_prob (n := n k) (v k)
    rw [← measure_univ (μ := smd f (n k) (v k))]
    refine (measure_mono fun z _ => ?_).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    by_cases a : δ / 2 ≤ |mrg z - K|
    · exact Or.inr a
    · refine Or.inl ?_
      by_cases b : (∃ w, Mgn κ w z ∧ cor (mlw f) r κ - ε < ⟪w, v k⟫) ∧ ∀ w, Mgn κ w z → ⟪w, v k⟫ < cor (mlw f) r κ + ε
      · obtain ⟨⟨w, b1, b2⟩, -⟩ := b
        refine Or.inl ⟨w, ⟨b1.1, fun i => le_trans ?_ (b1.2 i)⟩, le_trans ?_ (le_abs_self _)⟩
        · linarith [(abs_lt.mp (not_le.mp a)).2]
        · linarith
      · exact Or.inr b
  exact absurd (ge_of_tendsto' A B) (by simp)
end Cls
end Full
