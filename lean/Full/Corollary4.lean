import Full.Theorem3
import Full.Orc9
/-! **Corollary 4 of the paper**: the oracle gap.

The notation is that of Theorems 2 and 3. The law of the scalar `G` is `mlw f`. The function `J_κ(c) = E (κ - c G - √(1 - c²) N')₊² - u² (1 - c²)` is `orj (mlw f) (u ^ 2) κ c` and `c_or(κ)` is
`cor (mlw f) (u ^ 2) κ`, the largest `c ∈ [0, 1]` with `J_κ(c) ≤ 0`. The best alignment with the true direction that a rule computed from the data can have at margin `κ` is `√p l(t_κ)`, and
its test error is the sharp error `bopt f p (u ^ 2) κ` of Theorem 2. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p u : ℝ}

/-- The best alignment `√p l(t_κ)` of a rule computed from the data, with `l(∞) = 1`. -/
def dal (f : ℝ → ℝ) (p u κ : ℝ) : ℝ := √p * ellE (tst (nuf f p) (u ^ 2) κ)

/-- **Equations (19).** For `0 ≤ κ < κ_*` the maximum in the definition of `c_or(κ)` exists. With access to the true direction `v`, the largest alignment with `v` of a classifier with margin `κ` tends to
`c_or(κ)` in probability: with probability tending to one some classifier with margin `κ` has alignment above `c_or(κ) - ε`, and all of them have alignment below `c_or(κ) + ε`. -/
theorem oracle_alignment (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < kmax f p u) :
    IsGreatest {c : ℝ | c ∈ Icc (0:ℝ) 1 ∧ (∫ q, max 0 (κ - c * q.1 - √(1 - c ^ 2) * q.2) ^ 2 ∂((mlw f).prod g1)) - u ^ 2 * (1 - c ^ 2) ≤ 0} (cor (mlw f) (u ^ 2) κ) ∧
    ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ ε > 0,
      Tendsto (fun k => smd f (n k) (v k) {z | ¬ ((∃ w, Mgn κ w z ∧ cor (mlw f) (u ^ 2) κ - ε < ⟪w, v k⟫) ∧ ∀ w, Mgn κ w z → ⟪w, v k⟫ < cor (mlw f) (u ^ 2) κ + ε)}) atTop (𝓝 0) := by
  have H := C.pmx hu hp
  obtain ⟨t, t0, t1⟩ := (C.sc H.p0 H.uni.mem.2).strict_pt H.r0 h0 h1
  have J := C.gap_lt H h0 t0 t1.le t1
  have a := C.ali_mem H t0
  exact ⟨(C.oml.cor_spec h0 a.1.le a.2 J).1, fun n d hn hd v hv ε hε => C.oracle H.r0 h0 a.1.le a.2 J hn hd v hv hε⟩

/-- **Corollary 4 (the oracle gap).** For `0 ≤ κ < κ_*` with `P(G < κ) > 0` the best alignment of a rule computed from the data is strictly below both bounds `√p` and `c_or(κ)`.
At the largest margin `κ_* > 0` the oracle and the learned alignments coincide: `c_or(κ_*) = √p l(t_*)` with the `t_*` of Theorem 3. Moreover with probability tending to one all classifiers with margin
close to the largest one, also those chosen with access to `v`, have alignment close to `√p l(t_*)`. -/
theorem corollary4 (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) :
    (∀ κ, 0 ≤ κ → κ < kmax f p u → mlw f (Iio κ) ≠ 0 → dal f p u κ < min √p (cor (mlw f) (u ^ 2) κ)) ∧
    (0 < kmax f p u → ∃ T, 0 < T ∧ (∀ t, Dk (nuf f p) (kmax f p u) t ≤ ENNReal.ofReal (u ^ 2) ↔ t = T) ∧ cor (mlw f) (u ^ 2) (kmax f p u) = √p * ell T ∧
      ∀ ε > 0, ∃ δ > 0, ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) →
        Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn (mrg z - δ) w z ∧ ε ≤ |⟪w, v k⟫ - √p * ell T|}) atTop (𝓝 0)) := by
  have H := C.pmx hu hp
  have h := C.sc H.p0 H.uni.mem.2
  constructor
  · intro κ h0 h1 hG
    have hz : ¬ ∀ᵐ q ∂(nuf f p), κ ≤ q.1 := by
      rcases h0.eq_or_lt with e | e
      · subst e; exact C.low_zero H.p0 H.uni.mem.2 hG
      · exact h.low κ e
    obtain ⟨T, e, D⟩ := h.tst_fin H.r0 h0 h1 hz
    obtain ⟨t, t0, t1⟩ := h.strict_pt H.r0 h0 h1
    have tT : t ≤ T := by have := h.tst_ge t1.le; rw [e] at this; exact EReal.coe_le_coe_iff.mp this
    have T0 := t0.trans_le tT
    have J := C.gap_lt H h0 T0 D t1
    have a := C.ali_mem H T0
    have sp := Real.sqrt_pos.mpr H.p0
    have E : dal f p u κ = √p * ell T := by unfold dal; rw [e, ellE_coe]
    rw [E]
    exact lt_min (mul_lt_of_lt_one_right sp (ell_lt T)) (C.oml.cor_spec h0 a.1.le a.2 J).2.1
  · intro hk
    obtain ⟨T, hT⟩ := h.tst_star H.r0 hk
    exact ⟨T, hT.pos, fun t => ⟨hT.uniq t, fun e => by rw [e]; exact hT.eq.le⟩, (C.cor_max H hT hk).csSup_eq, fun ε hε => C.near_ali H hT hk hε⟩

/-- **Equation (20).** Where `E[F b_κ(t)] < 0`, the cost of learning the direction is a maximum over a multiplier `τ`, and at `τ = 0` the objective is `J_κ(√p l(t))`. The objective is `pen f p r κ l τ`,
that is `E (κ - l B - √(1 - l²) N' - τ F)₊² - a (τ - l β)² - u² (1 - l²)` with `β = (1 - p)/p`, `B = ζ - β F` and `a = E F² = u² p²/(1 - p)`. -/
theorem learning_penalty (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) {κ t : ℝ} (hs : ∫ q, q.2 * (κ * √(1 + t ^ 2) - t * q.1) ∂(nuf f p) < 0) :
    IsGreatest (range (pen f p (u ^ 2) κ (ell t))) (((Dk (nuf f p) κ t).toReal - u ^ 2) / (1 + t ^ 2)) ∧ pen f p (u ^ 2) κ (ell t) 0 = orj (mlw f) (u ^ 2) κ (√p * ell t) ∧
      ∫ q, q.2 ^ 2 ∂(nuf f p) = u ^ 2 * p ^ 2 / (1 - p) := by
  have H := C.pmx hu hp
  have h := C.sc H.p0 H.uni.mem.2
  have i1 : Integrable (fun q : ℝ × ℝ => q.2) (nuf f p) := by have := h.prob; exact h.f2.integrable (by norm_num)
  have i2 : Integrable (fun q : ℝ × ℝ => q.2 * q.1) (nuf f p) := h.f2.integrable_mul h.z2
  have e (q : ℝ × ℝ) : q.2 * (κ * √(1 + t ^ 2) - t * q.1) = κ * √(1 + t ^ 2) * q.2 - t * (q.2 * q.1) := by ring
  simp_rw [e] at hs
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at hs
  exact ⟨(C.penalty H (sub_neg.mp hs)).1, (C.penalty H (sub_neg.mp hs)).2, C.f_two H.r0 H.uni⟩
end Full

#print axioms Full.oracle_alignment
#print axioms Full.corollary4
#print axioms Full.learning_penalty
