import Full.Qd4
import Full.Rk2
import Full.Lab5
import MarginDiameter
/-! **Classifiers of nearly maximal margin** all have the same test error, and the square-root law for the test error. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r κ η T : ℝ} {d n : ℕ}

/-- The signed rows `Y_i U_i`. -/
def sgr (z : Fin n → Ed d × Bool) (i : Fin n) : Ed d := sgy (z i).2 • (z i).1

theorem mt_feas (m : ℝ) (w : Ed d) (z : Fin n → Ed d × Bool) : Mgn m w z ↔ TrainingMargin.feasible (sgr z) m w := by
  unfold Mgn TrainingMargin.feasible sgr
  simp only [real_inner_smul_left]

/-- `t_*`: the cost at the largest margin equals `r` only there, and the mean condition is strict. -/
structure Tst (ν : Measure (ℝ × ℝ)) (r T : ℝ) : Prop where
  pos : 0 < T
  eq : Dk ν (kst ν r) T = ENNReal.ofReal r
  neg : kst ν r * √(1 + T ^ 2) * (∫ q, q.2 ∂ν) < T * (∫ q, q.2 * q.1 ∂ν)
  uniq : ∀ t, Dk ν (kst ν r) t ≤ ENNReal.ofReal r → t = T

theorem Sc.tst_star {ν : Measure (ℝ × ℝ)} (h : Sc ν) (hr : 0 < r) (hk : 0 < kst ν r) : ∃ T, Tst ν r T := by
  obtain ⟨T, a, b, c, e⟩ := h.at_kst hr hk
  exact ⟨T, a, b, c, e⟩

theorem ellE_real (t : ℝ) : ellE (t : EReal) = ell t := by simp [ellE]

namespace Cls
variable (C : Cls f)
include C

/-- The sharp error near the largest margin, in terms of `t_κ`. -/
theorem bopt_t (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hκ : 0 < κ) (hk : κ < kst (zfl dU (U1 f) p) r) : bopt f p r κ = risk f (√p * ell (tst (zfl dU (U1 f) p) r κ).toReal) := by
  have h := C.sc H.p0 H.uni.mem.2
  obtain ⟨a, -⟩ := h.near_kst H.r0 (hκ.trans hk) hT.eq hT.uniq
  unfold bopt
  rw [(a κ hκ hk).2.1, EReal.toReal_coe, ellE_real]

theorem bopt_lim (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) : Tendsto (bopt f p r) (𝓝[<] kst (zfl dU (U1 f) p) r) (𝓝 (risk f (√p * ell T))) := by
  have h := C.sc H.p0 H.uni.mem.2
  obtain ⟨-, b⟩ := h.near_kst H.r0 hk hT.eq hT.uniq
  have c : Continuous fun t => risk f (√p * ell t) := C.risk_cont.comp (continuous_const.mul ell_cont)
  refine ((c.tendsto T).comp b).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hk] with κ hκ
  exact (C.bopt_t H hT hκ.1 hκ.2).symm

/-- **Nearly maximal margins.** For each `η` there is `δ` such that, with probability tending to one, every unit vector whose margin is within `δ` of the largest one has test error within `η` of `R(t_*)`. The
vector may depend on everything, also on the direction `v`. -/
theorem near_max (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) (hη : 0 < η) : ∃ δ > 0, ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r) →
    ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn (mrg z - δ) w z ∧ η ≤ |terr f (v k) w - risk f (√p * ell T)|}) atTop (𝓝 0) := by
  set K := kst (zfl dU (U1 f) p) r
  obtain ⟨δ1, d1, U⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (C.risk_cont.continuousOn (s := Icc (-1:ℝ) 1))) (η / 2) (half_pos hη)
  obtain ⟨δ, ⟨a1, a2⟩, δ0⟩ : ∃ δ : ℝ, (|bopt f p r (K - 2 * δ) - risk f (√p * ell T)| < η / 4 ∧ (0 < K - 2 * δ ∧ 24 * δ / K < δ1 ^ 2)) ∧ 0 < δ := by
    have t1 : Tendsto (fun δ : ℝ => K - 2 * δ) (𝓝[>] 0) (𝓝[<] K) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun δ : ℝ => K - 2 * δ) (𝓝 0) (𝓝 (K - 2 * 0)) := by apply Continuous.tendsto; fun_prop
        rw [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        change K - 2 * δ < K; linarith
    have e1 := ((C.bopt_lim H hT hk).comp t1).eventually (Metric.ball_mem_nhds _ (show 0 < η / 4 by linarith))
    have e2 := t1.eventually (nhdsWithin_le_nhds (lt_mem_nhds hk))
    have e3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 24 * δ / K < δ1 ^ 2 := by
      have : Tendsto (fun δ : ℝ => 24 * δ / K) (𝓝 0) (𝓝 (24 * 0 / K)) := by apply Continuous.tendsto; fun_prop
      rw [mul_zero, zero_div] at this
      exact (this.eventually (gt_mem_nhds (show 0 < δ1 ^ 2 by positivity))).filter_mono nhdsWithin_le_nhds
    exact ((e1.and (e2.and e3)).and self_mem_nhdsWithin).exists
  refine ⟨δ, δ0, fun n d hn hd v hv => ?_⟩
  obtain ⟨W, -, -, hW⟩ := C.att H a2.1.le (show K - 2 * δ < K by linarith)
  have E1 := C.infeasible H (show K < K + δ by linarith) hn hd v hv
  have E2 := hW n d hn hd v hv (η / 4) (by linarith)
  have E3 := C.largest H hk δ0 hn hd v hv
  have E := (E1.add E2).add E3
  rw [add_zero, add_zero] at E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk0
  have : Nonempty (Fin (n k)) := ⟨⟨0, hk0⟩⟩
  refine (measure_mono fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  obtain ⟨w, w1, w2⟩ := hz
  by_contra hc
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le, not_exists] at hc
  obtain ⟨⟨c1, c2, c3, c4⟩, c5⟩ := hc
  set V := W (d k) (n k) z
  have m1 := (abs_lt.mp c5).1
  have fw : TrainingMargin.feasible (sgr z) (K - 2 * δ) w := (mt_feas _ _ _).mp ⟨w1.1, fun i => le_trans (by linarith) (w1.2 i)⟩
  have fV : TrainingMargin.feasible (sgr z) (K - 2 * δ) V := (mt_feas _ _ _).mp ⟨c2, fun i => (c3 i).le⟩
  have cap : ∀ {b : ℝ} {y : Ed (d k)}, TrainingMargin.feasible (sgr z) b y → b ≤ K + δ := fun {b y} hy => by
    by_contra hb
    have hy := (mt_feas _ _ _).mpr hy
    exact c1 y ⟨hy.1, fun i => (not_le.mp hb).le.trans (hy.2 i)⟩
  have dm := TrainingMargin.maximum_diameter a2.1 cap fw fV
  have near : ‖w - V‖ < δ1 := by
    refine lt_of_pow_lt_pow_left₀ 2 d1.le (lt_of_le_of_lt ?_ a2.2)
    rw [le_div_iff₀ hk]
    have n0 := sq_nonneg ‖w - V‖
    have b1 : K ^ 2 * ‖w - V‖ ^ 2 ≤ (K + δ) ^ 2 * ‖w - V‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) n0
    have b2 : K * (‖w - V‖ ^ 2 * K) ≤ K * (24 * δ) := by nlinarith
    exact le_of_mul_le_mul_left b2 hk
  have ic (y : Ed (d k)) (hy : ‖y‖ = 1) : ⟪y, v k⟫ ∈ Icc (-1:ℝ) 1 := abs_le.mp ((abs_real_inner_le_norm y (v k)).trans_eq (by rw [hy, hv k, one_mul]))
  have u := U _ (ic w w1.1) _ (ic V c2) (by
    rw [Real.dist_eq, ← inner_sub_left]
    exact ((abs_real_inner_le_norm _ _).trans_eq (by rw [hv k, mul_one])).trans_lt near)
  rw [Real.dist_eq, ← C.terr_eq (hv k) w1.1, ← C.terr_eq (hv k) c2] at u
  have := abs_lt.mp u; have := abs_lt.mp c4; have := abs_lt.mp a1
  have : |terr f (v k) w - risk f (√p * ell T)| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- **Every classifier of asymptotically maximum margin has test error tending to `R(t_*)`.** No measurability is needed, and the classifier may use the direction and extra randomness. -/
theorem max_rules (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) {Ξ : ℕ → Type} [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k))
    (hw : ∀ ε > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | ¬ Mgn (mrg q.1 - ε) (w k q) q.1}) atTop (𝓝 0)) (hη : 0 < η) :
    Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | η ≤ |terr f (v k) (w k q) - risk f (√p * ell T)|}) atTop (𝓝 0) := by
  obtain ⟨δ, δ0, a⟩ := C.near_max H hT hk hη
  have E := (hw δ δ0).add (a n d hn hd v hv)
  rw [add_zero] at E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds E (fun _ => bot_le) fun k => ?_
  set A : Set (Fin (n k) → Ed (d k) × Bool) := {z | ∃ w, Mgn (mrg z - δ) w z ∧ η ≤ |terr f (v k) w - risk f (√p * ell T)|}
  have e : ((smd f (n k) (v k)).prod (μ k)) (A ×ˢ univ) = smd f (n k) (v k) A := by rw [Measure.prod_prod, measure_univ, mul_one]
  beta_reduce
  rw [← e]
  refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
  by_cases h : Mgn (mrg q.1 - δ) (w k q) q.1
  · exact Or.inr ⟨⟨_, h, hq⟩, mem_univ _⟩
  · exact Or.inl h

/-- The error as a function of `t` decreases strictly, with a negative derivative. -/
theorem Rt_der (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) : deriv (fun t => risk f (√p * ell t)) t < 0 ∧ HasDerivAt (fun t => risk f (√p * ell t)) (deriv (fun t => risk f (√p * ell t)) t) t := by
  have s0 : 0 < √p := Real.sqrt_pos.mpr hp0
  have s1 : √p < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hp1
  have b1 := ell_lt t; have b2 := ell_gt t
  obtain ⟨D, d0, hD⟩ := C.risk_der (c := √p * ell t) (by nlinarith) (by nlinarith)
  have := hD.comp t ((ell_der t).const_mul √p)
  refine ⟨?_, this.differentiableAt.hasDerivAt⟩
  rw [show (fun t => risk f (√p * ell t)) = risk f ∘ fun t => √p * ell t from rfl, this.deriv]
  exact mul_neg_of_neg_of_pos d0 (mul_pos s0 (pow_pos (inv_pos.mpr (s_pos t)) 3))

/-- **The square-root law (17).** -/
theorem sqrt_law (H : Mx dU (U1 f) r p) (hT : Tst (zfl dU (U1 f) p) r T) (hk : 0 < kst (zfl dU (U1 f) p) r) :
    Tendsto (fun ε => (risk f (√p * ell T) - bopt f p r (kst (zfl dU (U1 f) p) r - ε)) / √ε) (𝓝[>] 0)
      (𝓝 (|deriv (fun t => risk f (√p * ell t)) T| * √(2 * deriv (fun κ => (Dk (zfl dU (U1 f) p) κ T).toReal) (kst (zfl dU (U1 f) p) r) / deriv (deriv fun t => (Dk (zfl dU (U1 f) p) (kst (zfl dU (U1 f) p) r) t).toReal) T))) := by
  have h := C.sc H.p0 H.uni.mem.2
  set ν := zfl dU (U1 f) p
  set K := kst ν r
  obtain ⟨-, -, l⟩ := h.root_law H.r0 hk hT.eq hT.uniq hT.neg
  obtain ⟨a, b⟩ := h.near_kst H.r0 hk hT.eq hT.uniq
  obtain ⟨d0, D⟩ := C.Rt_der H.p0 H.uni.mem.2 T
  have pos : ∀ᶠ κ in 𝓝[<] K, 0 < κ ∧ κ < K := Ioo_mem_nhdsLT hk
  have sl := (hasDerivAt_iff_tendsto_slope.mp D).comp (tendsto_nhdsWithin_iff.mpr ⟨b, pos.mono fun κ c => (a κ c.1 c.2).1.ne'⟩)
  have lim := sl.neg.mul l
  rw [← abs_of_neg d0] at lim
  have sub : Tendsto (fun ε : ℝ => K - ε) (𝓝[>] 0) (𝓝[<] K) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => K - ε) (𝓝 0) (𝓝 (K - 0)) := by apply Continuous.tendsto; fun_prop
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      change K - ε < K; linarith
  refine (lim.comp sub).congr' ?_
  filter_upwards [sub.eventually pos] with ε c
  obtain ⟨c1, -, -⟩ := a _ c.1 c.2
  simp only [Function.comp]
  rw [C.bopt_t H hT c.1 c.2, slope_def_field, sub_sub_cancel]
  change _ = (_ - risk f (√p * ell (tst ν r (K - ε)).toReal)) / √ε
  set t := (tst ν r (K - ε)).toReal
  have : t - T ≠ 0 := (sub_pos.mpr c1).ne'
  field_simp
  ring
end Cls
end Full
