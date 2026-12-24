import Full.LogLim
import Full.Scalar
/-! Proposition 8 of the paper. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology ENNReal
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] {π : Measure S} {h : S → ℝ → ℝ}

/-- **Proposition 8.** Let `n → ∞` and `d / n → u² > 0`. The observations are `n` rows `(M, G v + P_v^⊥ Z)` and the side observation
`√s √d v + g`, where `v` is uniform on the unit sphere. The relative entropy of their law from the null law, divided by `n`, tends to the
maximum of `Ψ(q) + (u²/2)(q + log(1 - q) + s q)` over `0 ≤ q < 1`, which is attained. The log likelihood ratio divided by `n` has the same
limit in probability under the law of the observations. `Ψ(q)` is the relative entropy of `(M, √q G + √(1 - q) N)` from `π ⊗ N(0,1)`. -/
theorem proposition8 (M : Margin π h) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    (∀ q ∈ Icc (0:ℝ) 1, klDiv (noisyLaw π h q) (π.prod g1) = ENNReal.ofReal (Psi π h q)) ∧
    ∃ p ∈ Ico (0:ℝ) 1, IsMaxOn (fun q => Psi π h q + u ^ 2 / 2 * (q + Real.log (1 - q) + s * q)) (Ico 0 1) p ∧
      ∀ n d : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) →
        Tendsto (fun k => (klDiv (obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s)
            (nullLaw π (EuclideanSpace ℝ (Fin (d k))) (n k))).toReal / n k)
          atTop (𝓝 (Psi π h p + u ^ 2 / 2 * (p + Real.log (1 - p) + s * p))) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun k => obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s
          {ω | ε ≤ |llr (obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s)
              (nullLaw π (EuclideanSpace ℝ (Fin (d k))) (n k)) ω / n k -
            (Psi π h p + u ^ 2 / 2 * (p + Real.log (1 - p) + s * p))|}) atTop (𝓝 0) := by
  have ch := M.chan
  refine ⟨fun q hq => psi_kl ch hq.1 hq.2, ?_⟩
  obtain ⟨p, hp, hmax⟩ := jp_max ch.psi_cont ch.psi_mono (l := u ^ 2) (s := s) (by positivity) hs
  exact ⟨p, hp, hmax, fun n d hn hd => ⟨entropy_limit ch hu hs hp hmax hn hd, fun ε hε => loglik_limit ch hu hs hp hmax hn hd hε⟩⟩

end Full

#print axioms Full.proposition8
