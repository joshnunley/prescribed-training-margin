import Full.Lab6
/-! **Theorem 2 of the paper.**

The labelled sample `(U_i, Y_i)`, `i < n`, has fair signs `Y_i` and `U_i = Y_i X_i` with `X_i = G_i v + (Z_i - ⟪Z_i, v⟫ v)`. The margin `G` has the density `f` with respect to the standard normal law.
`Cls f` collects the assumptions: `f` is nonconstant and nondecreasing with finite entropy, `E G² ≥ 1` and the essential infimum of `G` is at most `0`. `p` is the unique maximizer of
`Ψ(q) + (u²/2)(q + log(1 - q))` over `0 ≤ q < 1`. The law of `(ζ, F)` is `zfl dU (U1 f) p`, the scalar cost `D_κ(t)` is `Dk`, `κ_*` is `kst` and `t_κ` is `tst`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p u : ℝ}

/-- `κ_*`, the limit of the largest normalized margin. -/
def kmax (f : ℝ → ℝ) (p u : ℝ) : ℝ := kst (zfl dU (U1 f) p) (u ^ 2)

/-- `p` is the unique maximizer of `Ψ(q) + (u²/2)(q + log(1 - q))` over `0 ≤ q < 1`. -/
def Pmax (f : ℝ → ℝ) (u p : ℝ) : Prop := p ∈ Ico (0:ℝ) 1 ∧
  ∀ q ∈ Ico (0:ℝ) 1, q ≠ p → Psi dU (U1 f) q + u ^ 2 / 2 * (q + Real.log (1 - q)) < Psi dU (U1 f) p + u ^ 2 / 2 * (p + Real.log (1 - p))

theorem Cls.pmx (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) : Mx dU (U1 f) (u ^ 2) p :=
  C.mx (by positivity) ⟨hp.1, fun q hq hne => by unfold Jp; simpa using hp.2 q hq hne⟩

/-- **The test error.** For unit vectors the probability of an error on a fresh pair depends only on `c = ⟪w, v⟫`. It equals `E Φ(-c G / √(1 - c²))` for `|c| < 1`, is continuous up to the
endpoints and decreases strictly in `c`. -/
theorem test_error (C : Cls f) : (∀ (d : ℕ) (v w : Ed d), ‖v‖ = 1 → ‖w‖ = 1 → terr f v w = risk f ⟪w, v⟫) ∧
    (∀ c, -1 < c → c < 1 → risk f c = ∫ x, g1.real (Iic (-(c * x) / √(1 - c ^ 2))) ∂(mlw f)) ∧ Continuous (risk f) ∧ ∀ c c', -1 ≤ c → c < c' → c' ≤ 1 → risk f c' < risk f c :=
  ⟨fun _ _ _ hv hw => C.terr_eq hv hw, fun _ h1 h2 => C.risk_phi h1 h2, C.risk_cont, fun _ _ h1 h h2 => C.risk_lt h1 h h2⟩

/-- **Theorem 2 (optimal test error at fixed training margin).** Let `n → ∞` and `d / n → u² > 0`. The threshold `κ_*` is finite, and `p > 0`.

1. For `0 ≤ κ < κ_*` the sharp error is `bopt f p u² κ = R(√p l(t_κ))`.
   * For every rule computed from the sample and independent randomness, the probability of meeting the margin `κ` with test error below the sharp error minus `η` tends to zero, on average over the
     uniform direction `v`.
   * The same holds at each fixed direction for equivariant rules.
   * There are equivariant rules that meet the margin strictly and whose test error tends to the sharp error, at each fixed direction.
2. For `κ > κ_*` no linear classifier meets the margin, with probability tending to one.
3. If `inf_t D_0(t) > u²` there is no weak separator, with probability tending to one.
4. If `κ_* > 0` the largest normalized margin tends to `κ_*` in probability. -/
theorem theorem2 (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) :
    0 < p ∧ BddAbove {κ : ℝ | 0 ≤ κ ∧ ⨅ t : ℝ, Dk (zfl dU (U1 f) p) κ t < ENNReal.ofReal (u ^ 2)} ∧
    (∀ κ, 0 ≤ κ → κ < kmax f p u →
      (∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)), (∀ k, Measurable (w k)) → ∀ η > 0,
        Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | Mgn κ (w k q) q.1 ∧ terr f v (w k q) < bopt f p (u ^ 2) κ - η} ∂(sphU (Ed (d k)))) atTop (𝓝 0) ∧
        ((∀ k, Eqr (μ k) (w k)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
          Tendsto (fun k => ((smd f (n k) (v k)).prod (μ k)) {q | Mgn κ (w k q) q.1 ∧ terr f (v k) (w k q) < bopt f p (u ^ 2) κ - η}) atTop (𝓝 0))) ∧
      ∃ W : ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d, (∀ d n, Measurable (W d n)) ∧ (∀ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, W d n (rtl O z) = O (W d n z)) ∧
        ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0, Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖W (d k) (n k) z‖ = 1 ∧ (∀ i, κ < sgy (z i).2 * ⟪(z i).1, W (d k) (n k) z⟫) ∧
          |terr f (v k) (W (d k) (n k) z) - bopt f p (u ^ 2) κ| < η)}) atTop (𝓝 0)) ∧
    ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
      (∀ κ, kmax f p u < κ → Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn κ w z}) atTop (𝓝 0)) ∧
      (ENNReal.ofReal (u ^ 2) < ⨅ t : ℝ, Dk (zfl dU (U1 f) p) 0 t → Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn 0 w z}) atTop (𝓝 0)) ∧
      (0 < kmax f p u → ∀ ε > 0, Tendsto (fun k => smd f (n k) (v k) {z | ε ≤ |mrg z - kmax f p u|}) atTop (𝓝 0)) := by
  have H := C.pmx hu hp
  refine ⟨H.p0, (C.sc H.p0 H.uni.mem.2).bdd, fun κ h0 h1 => ⟨fun Ξ _ μ _ w mw η hη => ⟨C.low_avg H h0 h1 hη hn hd μ w mw, fun he v hv => C.low_fix H h0 h1 hη hn hd μ w mw he v hv⟩, ?_⟩,
    fun v hv => ⟨fun κ hk => C.infeasible H hk hn hd v hv, fun hk => C.no_sep H hk hn hd v hv, fun hk ε hε => C.largest H hk hε hn hd v hv⟩⟩
  obtain ⟨W, a, b, c⟩ := C.att H h0 h1
  exact ⟨W, a, b, c n d hn hd⟩

/-- **The unrestricted optimum** is `R(√p)`: without a margin constraint no rule has test error below `R(√p) - η`, and the direction of the posterior mean attains `R(√p)`. -/
theorem unrestricted (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) {η : ℝ} (hη : 0 < η) :
    (∀ (Ξ : ℕ → Type) [∀ k, MeasurableSpace (Ξ k)] (μ : ∀ k, Measure (Ξ k)) [∀ k, IsProbabilityMeasure (μ k)] (w : ∀ k, (Fin (n k) → Ed (d k) × Bool) × Ξ k → Ed (d k)), (∀ k, Measurable (w k)) →
      Tendsto (fun k => ∫⁻ v, ((smd f (n k) v).prod (μ k)) {q | ‖w k q‖ = 1 ∧ terr f v (w k q) < risk f √p - η} ∂(sphU (Ed (d k)))) atTop (𝓝 0)) ∧
    ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
      Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖fitDir (U1 f) (d k) (n k) (uns z)‖ = 1 ∧ |terr f (v k) (fitDir (U1 f) (d k) (n k) (uns z)) - risk f √p| < η)}) atTop (𝓝 0) :=
  ⟨fun _ _ μ _ w mw => C.free_low (C.pmx hu hp) hη hn hd μ w mw, fun v hv => C.free_att (C.pmx hu hp) hη hn hd v hv⟩

/-- **The cost of a training margin.** Within the range of margins the sharp error increases strictly. Every positive margin has a cost compared with the unrestricted optimum `R(√p)`. So does the
zero margin if `P(G < 0) > 0`. If `P(G < 0) = 0`, as for the noiseless threshold, then `κ_* > 0` and the zero margin has no cost. -/
theorem margin_cost (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) :
    (∀ κ κ', 0 ≤ κ → κ < κ' → κ' < kmax f p u → bopt f p (u ^ 2) κ < bopt f p (u ^ 2) κ') ∧
    (∀ κ, 0 ≤ κ → κ < kmax f p u → 0 < κ ∨ mlw f (Iio 0) ≠ 0 → risk f √p < bopt f p (u ^ 2) κ) ∧
    (mlw f (Iio 0) = 0 → 0 < kmax f p u ∧ bopt f p (u ^ 2) 0 = risk f √p) :=
  have H := C.pmx hu hp
  ⟨fun _ _ h0 h h1 => C.cost_inc H h0 h h1, fun _ h0 h1 h => C.cost_pos H h0 h1 h, fun h => C.cost_zero H h⟩

/-- The scalar facts of Section 3.1: `κ_* > 0` exactly when `inf_t D_0(t) < u²`, and `t_κ` is finite, attained and strictly decreasing in `κ`. -/
theorem scalar_geometry (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) :
    (0 < kmax f p u ↔ ⨅ t : ℝ, Dk (zfl dU (U1 f) p) 0 t < ENNReal.ofReal (u ^ 2)) ∧
    (∀ κ, 0 < κ → κ < kmax f p u → ∃ T : ℝ, tst (zfl dU (U1 f) p) (u ^ 2) κ = T ∧ Dk (zfl dU (U1 f) p) κ T ≤ ENNReal.ofReal (u ^ 2)) ∧
    ∀ κ κ', 0 ≤ κ → κ < κ' → κ' < kmax f p u → tst (zfl dU (U1 f) p) (u ^ 2) κ' < tst (zfl dU (U1 f) p) (u ^ 2) κ :=
  have H := C.pmx hu hp
  have h := C.sc H.p0 H.uni.mem.2
  ⟨h.kst_pos H.r0, fun κ h0 h1 => h.tst_fin H.r0 h0.le h1 (h.low κ h0), fun _ _ h0 h1 h2 => h.tst_anti H.r0 h0 h1 h2⟩

end Full

#print axioms Full.test_error
#print axioms Full.theorem2
#print axioms Full.unrestricted
#print axioms Full.margin_cost
#print axioms Full.scalar_geometry
