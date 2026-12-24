import Full.Un14
/-! **Theorem 6 of the paper.**

One rule `ada`, whose input is the sample and the required margin only, attains the margin and the sharp error of Theorem 2 for every distribution in that theorem. It does not know the density `f`,
the ratio `u²` or any family that contains `f`.

The rule has three steps. The list `sfu k` of bounded positive densities does not depend on `f`. For every pair of a density `s = sfu k` and a number `m` of rows the candidate `cdl` is the direction
of the posterior mean of the first `m` signed rows under the model `s`, up to the sign of the mean of `s`. The estimate `est` is the candidate with the fewest errors on the last `⌊√n⌋` rows, among
the first `(n + 1)² + 1` pairs. The rule `ada` then returns a direction with margin above `κ` and nearly maximal alignment with that estimate (`mxd`). All rows are used in the last step. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- **Theorem 6 (adaptation without a computational restriction).** There is one family of rules `W κ d n`, measurable and equivariant under rotations, such that for every model of Theorem 2 and every
margin `0 ≤ κ < κ_*` the rule meets the margin strictly and its test error tends in probability to the sharp error, at every fixed direction. -/
theorem theorem6 : ∃ W : ℝ → ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d, (∀ κ d n, Measurable (W κ d n)) ∧ (∀ κ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, W κ d n (rtl O z) = O (W κ d n z)) ∧
    ∀ (f : ℝ → ℝ) (p u : ℝ), Cls f → 0 < u → Pmax f u p → ∀ κ, 0 ≤ κ → κ < kmax f p u →
      ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0,
        Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖W κ (d k) (n k) z‖ = 1 ∧ (∀ i, κ < sgy (z i).2 * ⟪(z i).1, W κ (d k) (n k) z⟫) ∧
          |terr f (v k) (W κ (d k) (n k) z) - bopt f p (u ^ 2) κ| < η)}) atTop (𝓝 0) := by
  refine ⟨ada, ada_meas, fun κ d n O z => ada_rot O z, fun f p u C hu hp κ h0 h1 n d hn hd v hv η hη => ?_⟩
  have H := C.pmx hu hp
  have hg := Rg.seq hn hd
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) ((C.ada_att H h0 h1 hη).comp hg)
  exact (C.fix_rule (R := fun x => mxd κ x (est (d k) (n k) x)) (mxw_meas κ (d k) (n k)) (fun O x => by rw [est_rot, mxd_rot]) (hv k)).symm

/-- **The estimate before the last step** attains the unrestricted optimum `R(√p)`, again with one rule for all models. -/
theorem adaptive_direction : ∃ W : ∀ d n : ℕ, (Fin n → Ed d × Bool) → Ed d, (∀ d n, Measurable (W d n)) ∧ (∀ d n (O : Ed d ≃ₗᵢ[ℝ] Ed d) z, W d n (rtl O z) = O (W d n z)) ∧
    ∀ (f : ℝ → ℝ) (p u : ℝ), Cls f → 0 < u → Pmax f u p →
      ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) → ∀ v : ∀ k, Ed (d k), (∀ k, ‖v k‖ = 1) → ∀ η > 0,
        Tendsto (fun k => smd f (n k) (v k) {z | ¬ (‖W (d k) (n k) z‖ = 1 ∧ |terr f (v k) (W (d k) (n k) z) - risk f √p| < η)}) atTop (𝓝 0) := by
  refine ⟨fun d n z => est d n (rws (uns z)), fun d n => ?_, fun d n O z => ?_, fun f p u C hu hp n d hn hd v hv η hη => ?_⟩
  · have := Measurable.comp (g := est d n) (est_meas d n) (rws_meas.comp uns_meas)
    exact this
  · have e : rws (uns (rtl O z)) = fun i => O (rws (uns z) i) := by rw [uns_rot]; rfl
    beta_reduce
    rw [e, est_rot]
  · have H := C.pmx hu hp
    have hg := Rg.seq hn hd
    have E := (C.est_att H hη).comp hg
    refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) E
    have := C.fix_free (R := est (d k) (n k)) (b := risk f √p) (η := η) (est_meas _ _) est_rot (hv k)
    refine Eq.trans ?_ this.symm
    simp only [true_and, mul_one]
end Full

#print axioms Full.theorem6
#print axioms Full.adaptive_direction
