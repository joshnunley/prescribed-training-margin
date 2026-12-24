import Full.Theorem2
import Full.Eg1
import Full.Eg4
/-! **Theorem 3 of the paper**: the largest margin and its neighborhood.

The notation is that of Theorem 2. The law of `(ζ, F)` is `ν = zfl dU (U1 f) p`, the scalar cost `D_κ(t)` is `Dk ν κ t`, `κ_*` is `kmax f p u` and `R(t) = risk f (√p l(t))` with `l(t) = t / √(1 + t²)`.
The largest normalized margin of a sample is `mrg z`. The vector `e` of the paper is `fitDir`, the direction of the posterior mean, and `cwr` is the normalized projection of `e` onto the cone of vectors of
margin at least `κ`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p u : ℝ}

/-- The law of `(ζ, F)` in the scalar problem. -/
abbrev nuf (f : ℝ → ℝ) (p : ℝ) : Measure (ℝ × ℝ) := zfl dU (U1 f) p

/-- `R(t) = R(√p l(t))`. -/
def Rtt (f : ℝ → ℝ) (p t : ℝ) : ℝ := risk f (√p * ell t)

/-- **Theorem 3 (largest margin and its neighborhood).** Let `κ_* > 0` under the assumptions of Theorem 2. There is a number `t_* > 0` with the following properties.

1. It is the unique `t` with `D_{κ_*}(t) ≤ u²`, there `D_{κ_*}(t_*) = u²`, and `E[F b_{κ_*}(t_*)] < 0`.
2. Every classifier whose margin is within `o_p(1)` of the largest one has test error tending to `R(t_*)` in probability. The classifier is an arbitrary function of the sample and of extra randomness, and it
   may depend on the direction `v k`, which is an arbitrary sequence of unit vectors.
3. The derivatives `∂_κ D` and `∂_tt D` at `(κ_*, t_*)` are strictly positive and `R'(t_*) < 0`. The sharp error at margin `κ_* - ε` is
   `R(t_*) - |R'(t_*)| √(2 ∂_κ D / ∂_tt D) √ε + o(√ε)` as `ε ↓ 0`.
4. For `0 ≤ κ < κ_*` the normalized cone projection meets the margin `κ` and attains the sharp error, at every fixed direction. Every rule computed from the sample and independent randomness that meets the
   margin and attains this error up to `o_p(1)` is `o_p(1)` away from it. This holds on average over the uniform direction, and at each fixed direction for equivariant rules. -/
theorem theorem3 (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) (hk : 0 < kmax f p u) : ∃ T : ℝ,
    (0 < T ∧ Dk (nuf f p) (kmax f p u) T = ENNReal.ofReal (u ^ 2) ∧ (∀ t, Dk (nuf f p) (kmax f p u) t ≤ ENNReal.ofReal (u ^ 2) → t = T) ∧
      ∫ q, q.2 * (kmax f p u * √(1 + T ^ 2) - T * q.1) ∂(nuf f p) < 0) ∧
    (∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)),
        (∀ ε > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | ¬ Mgn (mrg q.1 - ε) (w k q) q.1}) atTop (𝓝 0)) →
        ∀ η > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | η ≤ |terr f (v k) (w k q) - Rtt f p T|}) atTop (𝓝 0)) ∧
    (0 < deriv (fun κ => (Dk (nuf f p) κ T).toReal) (kmax f p u) ∧ 0 < deriv (deriv fun t => (Dk (nuf f p) (kmax f p u) t).toReal) T ∧ deriv (Rtt f p) T < 0 ∧
      Tendsto (fun ε => (Rtt f p T - bopt f p (u ^ 2) (kmax f p u - ε)) / √ε) (𝓝[>] 0)
        (𝓝 (|deriv (Rtt f p) T| * √(2 * deriv (fun κ => (Dk (nuf f p) κ T).toReal) (kmax f p u) / deriv (deriv fun t => (Dk (nuf f p) (kmax f p u) t).toReal) T)))) ∧
    ∀ κ, 0 ≤ κ → κ < kmax f p u → ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) →
      (∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0,
        Tendsto (fun k => smd f (n k) (v k) {z | ¬ (Mgn κ (cwr (U1 f) κ (d k) (n k) (uns z)) z ∧ |terr f (v k) (cwr (U1 f) κ (d k) (n k) (uns z)) - bopt f p (u ^ 2) κ| < η)}) atTop (𝓝 0)) ∧
      ∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)), (∀ k, Measurable (w k)) →
        ((∀ η > 0, Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | ¬ (Mgn κ (w k q) q.1 ∧ terr f v (w k q) ≤ bopt f p (u ^ 2) κ + η)} ∂(sphU (Ed (d k)))) atTop (𝓝 0)) →
          ∀ δ > 0, Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | δ ≤ ‖w k q - cwr (U1 f) κ (d k) (n k) (uns q.1)‖} ∂(sphU (Ed (d k)))) atTop (𝓝 0)) ∧
        ((∀ k, Eqr (μ k) (w k)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
          (∀ η > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | ¬ (Mgn κ (w k q) q.1 ∧ terr f (v k) (w k q) ≤ bopt f p (u ^ 2) κ + η)}) atTop (𝓝 0)) →
          ∀ δ > 0, Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | δ ≤ ‖w k q - cwr (U1 f) κ (d k) (n k) (uns q.1)‖}) atTop (𝓝 0)) := by
  have H := C.pmx hu hp
  have h := C.sc H.p0 H.uni.mem.2
  obtain ⟨T, hT⟩ := h.tst_star H.r0 hk
  obtain ⟨a, b, -⟩ := h.root_law H.r0 hk hT.eq hT.uniq hT.neg
  refine ⟨T, ⟨hT.pos, hT.eq, hT.uniq, ?_⟩, fun n d hn hd v hv Ξ _ μ _ w hw η hη => C.max_rules H hT hk hn hd v hv μ w hw hη, ⟨a, b, (C.Rt_der H.p0 H.uni.mem.2 T).1, C.sqrt_law H hT hk⟩,
    fun κ h0 h1 n d hn hd => ⟨fun v hv η hη => C.cone_att H h0 h1 hη hn hd v hv, fun Ξ _ μ _ w mw => ⟨fun hw δ hδ => C.cone_uniq H h0 h1 hδ hn hd μ w mw hw, fun he v hv hw δ hδ => C.cone_uniq_fix H h0 h1 hδ hn hd μ w mw he v hv hw⟩⟩⟩
  have := h.prob
  have i1 : Integrable (fun q : ℝ × ℝ => q.2) (nuf f p) := h.f2.integrable (by norm_num)
  have i2 : Integrable (fun q : ℝ × ℝ => q.2 * q.1) (nuf f p) := h.f2.integrable_mul h.z2
  have e (q : ℝ × ℝ) : q.2 * (kmax f p u * √(1 + T ^ 2) - T * q.1) = kmax f p u * √(1 + T ^ 2) * q.2 - T * (q.2 * q.1) := by ring
  simp_rw [e]
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  exact sub_neg.mpr hT.neg

/-- **Uniform version of the second claim.** For every `η` there is `δ` such that with probability tending to one all unit vectors with margin within `δ` of the largest margin have test error within `η` of
`R(t_*)`. -/
theorem near_maximal (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) (hk : 0 < kmax f p u) {T : ℝ} (hT : ∀ t, Dk (nuf f p) (kmax f p u) t ≤ ENNReal.ofReal (u ^ 2) → t = T) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
      Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn (mrg z - δ) w z ∧ η ≤ |terr f (v k) w - Rtt f p T|}) atTop (𝓝 0) := by
  have H := C.pmx hu hp
  obtain ⟨T', hT'⟩ := (C.sc H.p0 H.uni.mem.2).tst_star H.r0 hk
  obtain rfl := hT T' hT'.eq.le
  exact C.near_max H hT' hk hη

/-- **Equation (18)** and the derivatives of the cost. Where `E[F b_κ(t)] < 0`, the cost `D_κ(t)` is the maximum over `λ` of `E (b - N' - λF)₊² - λ² E F²`. It is differentiable in `κ` with a positive derivative, and
twice differentiable in `t`. If also `κ > 0`, the second derivative is positive. -/
theorem cost_smooth (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) {κ t : ℝ} (hs : ∫ q, q.2 * (κ * √(1 + t ^ 2) - t * q.1) ∂(nuf f p) < 0) :
    IsGreatest (range fun l : ℝ => (∫ ω, max 0 (hur κ t ω - l * Fo ω) ^ 2 ∂((nuf f p).prod g1)) - l ^ 2 * ∫ q, q.2 ^ 2 ∂(nuf f p)) (Dk (nuf f p) κ t).toReal ∧
    (∃ A > 0, HasDerivAt (fun κ => (Dk (nuf f p) κ t).toReal) A κ) ∧
    ∃ D : ℝ → ℝ, (∀ᶠ s in 𝓝 t, HasDerivAt (fun t => (Dk (nuf f p) κ t).toReal) (D s) s) ∧ ∃ B, HasDerivAt D B t ∧ (0 < κ → 0 < B) := by
  have H := C.pmx hu hp
  have h := C.sc H.p0 H.uni.mem.2
  have := h.prob
  have i1 : Integrable (fun q : ℝ × ℝ => q.2) (nuf f p) := h.f2.integrable (by norm_num)
  have i2 : Integrable (fun q : ℝ × ℝ => q.2 * q.1) (nuf f p) := h.f2.integrable_mul h.z2
  have e (q : ℝ × ℝ) : q.2 * (κ * √(1 + t ^ 2) - t * q.1) = κ * √(1 + t ^ 2) * q.2 - t * (q.2 * q.1) := by ring
  simp_rw [e] at hs
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at hs
  have hs := sub_neg.mp hs
  obtain ⟨B, b1, b2⟩ := h.Dk_tt hs
  refine ⟨h.lagrange hs, ⟨_, mul_pos (mul_pos two_pos (s_pos t)) (h.Ml_pos _), h.Dk_kap hs⟩, Sc.Dt (nuf f p) κ, ?_, B, b1, fun hκ => lt_of_lt_of_le ?_ b2⟩
  · filter_upwards [(crv κ t).continuousAt.eventually ((Rgn_open (nuf f p)).mem_nhds hs)] with s hs' using h.Dk_t hs'
  · have p1 : 0 ≤ ∫ q, (κ * ell t - q.1) ^ 2 * pP (Lq q ((κ * √(1 + t ^ 2), t), lam (nuf f p) (κ * √(1 + t ^ 2), t))) ∂(nuf f p) := integral_nonneg fun q => mul_nonneg (sq_nonneg _) (pP_nn _)
    have p2 : 0 < 2 * κ * (√(1 + t ^ 2))⁻¹ ^ 3 * Ml (nuf f p) (κ * √(1 + t ^ 2), t) := mul_pos (mul_pos (mul_pos two_pos hκ) (pow_pos (inv_pos.mpr (s_pos t)) 3)) (h.Ml_pos _)
    linarith

/-- **The projection.** `cpr κ X e` is the unique point of the cone `{w : ⟪X i, w⟫ ≥ κ ‖w‖}` nearest to `e`, and `cwr` is its normalization for the signed rows `Y_i U_i` and the direction of the posterior mean. -/
theorem cone_projection {κ : ℝ} (hκ : 0 ≤ κ) {d n : ℕ} (z : Fin n → Ed d × Bool) :
    let X := rws (uns z); let e := fitDir (U1 f) d n (uns z)
    cwr (U1 f) κ d n (uns z) = ‖cpr κ X e‖⁻¹ • cpr κ X e ∧ cpr κ X e ∈ TrainingMargin.cone X κ ∧ (∀ w ∈ TrainingMargin.cone X κ, ‖e - cpr κ X e‖ ≤ ‖e - w‖) ∧
      ∀ w ∈ TrainingMargin.cone X κ, ‖e - w‖ ≤ ‖e - cpr κ X e‖ → w = cpr κ X e :=
  ⟨rfl, cpr_near hκ _ _⟩

end Full

#print axioms Full.theorem3
#print axioms Full.near_maximal
#print axioms Full.cost_smooth
#print axioms Full.cone_projection
