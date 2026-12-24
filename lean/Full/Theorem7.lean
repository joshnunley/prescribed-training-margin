import Full.Fh3
import Full.Fh7
import Full.Un14
/-! **Theorem 7 of the paper.**

One rule `fas`, whose input is the sample and the required margin only, attains the margin and the sharp error of Theorem 2 for every model of Theorem 2 that satisfies the scalar condition (24) of the
paper (`Easy`). Its first stage `esv` attains the optimal error without a margin. The condition holds for all named examples of the paper at every ratio (`fast_examples`).

The rule has three stages. The candidates `cfd` are the iterates of approximate message passing on a part of the rows, with a score that is learned from the products by a Gaussian mixture fit. The first
stage `esv` returns the candidate with the best value on `⌊√n⌋` reserved rows, among about `log n` iterates. The last stage `fcl` enforces the margin on all rows by primal-dual steps and a correction of
the coordinates that remain violated. Every stage is an explicit finite recursion in products with the data matrix and its transpose. The count of the operations is not part of the formal statement. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {u p : ℝ}

/-- **Theorem 7 (the fast rule).** There are one first stage `V d n` and one family of rules `W κ d n`, measurable and equivariant under rotations, such that for every model of Theorem 2 with condition
(24) the rule `W` meets every margin `0 ≤ κ < κ_*` strictly and its test error tends in probability to the sharp error, and the first stage `V` attains the optimal error `R(√p)` without a margin, at
every fixed direction. -/
theorem theorem7 : ∃ (V : ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d) (W : ℝ → ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d),
    ((∀ d n, Measurable (V d n)) ∧ ∀ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, V d n (rtl O z) = O (V d n z)) ∧
    ((∀ κ d n, Measurable (W κ d n)) ∧ ∀ κ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, W κ d n (rtl O z) = O (W κ d n z)) ∧
    ∀ (f : ℝ → ℝ) (p u : ℝ), Cls f → 0 < u → Pmax f u p → Easy f u p →
      ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0,
        Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖V (d k) (n k) z‖ = 1 ∧ |terr f (v k) (V (d k) (n k) z) - risk f √p| < η)}) atTop (𝓝 0) ∧
        ∀ κ, 0 ≤ κ → κ < kmax f p u →
          Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖W κ (d k) (n k) z‖ = 1 ∧ (∀ i, κ < sgy (z i).2 * ⟪(z i).1, W κ (d k) (n k) z⟫) ∧
            |terr f (v k) (W κ (d k) (n k) z) - bopt f p (u ^ 2) κ| < η)}) atTop (𝓝 0) := by
  have rt {d n : ℕ} (O : Ed d ≃ₗᵢ[ℝ] Ed d) (z : Fin n → Ed d × Bool) : rws (uns (rtl O z)) = fun i => O (rws (uns z) i) := by rw [uns_rot]; rfl
  refine ⟨fun d n z => esv d n (rws (uns z)), fun κ d n z => fas κ d n (rws (uns z)), ⟨fun d n => ?_, fun d n O z => ?_⟩, ⟨fun κ d n => ?_, fun κ d n O z => ?_⟩,
    fun f p u C hu hp E n d hn hd v hv η hη => ?_⟩
  · have := Measurable.comp (g := esv d n) (esv_meas d n) (rws_meas.comp uns_meas)
    exact this
  · beta_reduce
    rw [rt, esv_rot]
  · have := Measurable.comp (g := fas κ d n) (fas_meas κ d n) (rws_meas.comp uns_meas)
    exact this
  · beta_reduce
    rw [rt, fas_rot]
  · have H := C.pmx hu hp
    have hg := Rg.seq hn hd
    have Ey := E.esy C hu H.uni.mem.2.le
    refine ⟨?_, fun κ h0 h1 => ?_⟩
    · refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) ((C.esv_att H Ey hη).comp hg)
      have := C.fix_free (R := esv (d k) (n k)) (b := risk f √p) (η := η) (esv_meas _ _) esv_rot (hv k)
      refine Eq.trans ?_ this.symm
      simp only [true_and, mul_one]
    · refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) ((C.fas_att H Ey h0 h1 hη).comp hg)
      exact (C.fix_rule (R := fas κ (d k) (n k)) (fas_meas κ _ _) fas_rot (hv k)).symm

/-- **Condition (24)** holds, and Theorem 7 applies, when `(1 - s) I(s) / s` decreases strictly. -/
theorem easy_of_decrease {f : ℝ → ℝ} (C : Cls f) (G : StrictAntiOn (fun s => (1 - s) * Isd f s / s) (Ioo 0 1)) (hu : 0 < u) (hp : Pmax f u p) : Easy f u p := Gdec.easy C G hu hp
/-- **The examples of Theorem 7.** For every `u > 0` the Gaussian location model, the logistic and probit links, and the hard threshold with independent flips of probability `η < 1/2` (`η = 0` is the hard
threshold) have a unique maximizer `p`, and they satisfy condition (24). In the location model `p = μ² / (μ² + u²)`. -/
theorem fast_examples (hu : 0 < u) :
    (∀ μ > 0, Pmax (locf μ) u (μ ^ 2 / (μ ^ 2 + u ^ 2)) ∧ Easy (locf μ) u (μ ^ 2 / (μ ^ 2 + u ^ 2))) ∧
    (∀ θ > 0, ∃ p, Pmax (fun x => 2 * logistic θ x) u p ∧ Easy (fun x => 2 * logistic θ x) u p) ∧
    (∀ θ > 0, ∃ p, Pmax (fun x => 2 * probit θ x) u p ∧ Easy (fun x => 2 * probit θ x) u p) ∧
    ∀ η, 0 ≤ η → η < 1 / 2 → ∃ p, Pmax (fun x => 2 * flipped η x) u p ∧ Easy (fun x => 2 * flipped η x) u p := by
  refine ⟨fun μ hμ => ?_, fun θ hθ => (logistic_dec hθ).all (logistic_link hθ).cls hu, fun θ hθ => (probit_dec hθ).all (probit_link hθ).cls hu, fun η h0 h1 => (flipped_dec h0 h1).all (flipped_link h0 h1).cls hu⟩
  obtain ⟨p, hp, he⟩ := (locf_dec hμ).all (locf_cls hμ) hu
  rw [← locf_p hμ hu hp]
  exact ⟨hp, he⟩

/-- `T(p) = p` at the maximizer. -/
theorem fixed_level {f : ℝ → ℝ} (C : Cls f) (hu : 0 < u) (hp : Pmax f u p) : Tsd f u p = p := by
  have H := (C.pmx hu hp).uni
  have hr : 0 < u ^ 2 := by positivity
  have p0 := C.p_pos hr H
  have h := foc C hr H
  have q : 0 < 1 - p := by linarith [H.mem.2]
  rw [div_eq_iff p0.ne'] at h
  have I0 : 0 < Isd f p := pos_of_mul_pos_right (h ▸ (by positivity : 0 < u ^ 2 * p)) q.le
  rw [Tsd, div_eq_iff (by positivity)]
  linarith
end Full

#print axioms Full.theorem7
#print axioms Full.easy_of_decrease
#print axioms Full.fast_examples
#print axioms Full.fixed_level
