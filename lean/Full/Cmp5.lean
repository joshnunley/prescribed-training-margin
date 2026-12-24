import Full.Cmp4
/-! The coupling with an independent Gaussian matrix has cost `o(n ^ 2)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

section
variable (l)
/-- Linear terms are small compared with the square of the number of rows. -/
theorem lin_sq (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, A * k.2 ≤ ε * (k.2 : ℝ) ^ 2 := by
  filter_upwards [Rg.rows.eventually_ge_atTop (A / ε), Rg.pos] with k h1 h2
  rw [div_le_iff₀ hε] at h1
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) h2.le

theorem const_sq (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, A ≤ ε * (k.2 : ℝ) ^ 2 := by
  filter_upwards [lin_sq l |A| hε, Rg.rows.eventually_ge_atTop 1] with k h1 h2
  exact ((le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg A) h2)).trans h1

variable {l}
theorem log_sq (hl : 0 < l) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) : ∀ᶠ k in Rg l, -((k.1 : ℝ) * Real.log (r / √k.1)) ≤ ε * (k.2 : ℝ) ^ 2 := by
  set η := ε / (4 * l * (2 * l)) with hη
  have η0 : 0 < η := by positivity
  filter_upwards [Rg.up hl, Rg.pos, (Rg.dim hl).eventually_ge_atTop 1, lin_sq l (2 * l * (|Real.log r| + 1 / (4 * η))) (half_pos hε)] with k h1 h2 h3 h4
  have d0 : (0:ℝ) < k.1 := by linarith
  have s0 := Real.sqrt_pos.mpr d0
  have s2 := Real.sq_sqrt d0.le
  rw [Real.log_div hr.ne' s0.ne']
  have a1 : Real.log √k.1 ≤ √k.1 := (Real.log_le_sub_one_of_pos s0).trans (by linarith)
  have a2 : √(k.1 : ℝ) ≤ η * k.1 + 1 / (4 * η) := by
    have : 0 ≤ (2 * η * √(k.1 : ℝ) - 1) ^ 2 / (4 * η) := by positivity
    have e : (2 * η * √(k.1 : ℝ) - 1) ^ 2 / (4 * η) = η * √(k.1 : ℝ) ^ 2 + 1 / (4 * η) - √(k.1 : ℝ) := by field_simp; ring
    rw [e, s2] at this; linarith
  have a3 := neg_abs_le (Real.log r)
  have a4 : -(Real.log r - Real.log √k.1) ≤ (|Real.log r| + 1 / (4 * η)) + η * k.1 := by linarith
  have q0 : 0 ≤ |Real.log r| + 1 / (4 * η) := by positivity
  calc -((k.1 : ℝ) * (Real.log r - Real.log √k.1)) = k.1 * -(Real.log r - Real.log √k.1) := by ring
    _ ≤ k.1 * ((|Real.log r| + 1 / (4 * η)) + η * k.1) := mul_le_mul_of_nonneg_left a4 d0.le
    _ = k.1 * (|Real.log r| + 1 / (4 * η)) + η * (k.1 * k.1) := by ring
    _ ≤ 2 * l * k.2 * (|Real.log r| + 1 / (4 * η)) + η * ((2 * l * k.2) * (2 * l * k.2)) := by gcongr
    _ = 2 * l * (|Real.log r| + 1 / (4 * η)) * k.2 + ε / 2 * (k.2 : ℝ) ^ 2 := by rw [hη]; field_simp; ring
    _ ≤ _ := by linarith
end

theorem Cpl.le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    {Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))} {α' : Measure (Sb S E n)} {P : Measure (Dt S E n × E)} {V V' : ℝ} (H : Cpl Γ α' P V) (hV : V ≤ V') : Cpl Γ α' P V' :=
  ⟨H.pg, H.pa, H.data, H.ind, H.cost.le hV, H.nz⟩

/-- The log likelihood has mean `o(n ^ 2)`. -/
theorem inf_sq (ch : Chan π h) (hl : 0 < l) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).inf (sphU (Ed k.1)) ≤ ε * (k.2 : ℝ) ^ 2 := by
  filter_upwards [(At_lim ch hl hs).eventually (eventually_le_nhds (lt_add_one (Jm (Psi π h) l s))), lin_sq l (Jm (Psi π h) l s + 1) hε, Rg.pos, (Rg.dim hl).eventually_ge_atTop 1] with k k1 k2 k3 k4
  have d1 : 1 ≤ k.1 := by exact_mod_cast k4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  rw [dat_inf ch sphU_sph]
  exact ((div_le_iff₀ k3).mp k1).trans k2

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (L : ℝ) {b : ℝ} (hb : 0 < b)
include T hl hu hb

/-- Crude bound for the determinant of the data matrix. -/
theorem Ph_lin (h0 : 0 ≤ p) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ z in Ft l, Integrable (fun ω => Ph b (AA h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) L ω)) (Mz ch z) ∧
    ∫ ω, |Ph b (AA h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) L ω)| ∂(Mz ch z) ≤ Q * z.2.2.2 := by
  have := ch.prob
  have := mark_nonempty π
  obtain ⟨K, W⟩ := T.wk hu.mem.2 h0
  have K0 := W.K0
  obtain ⟨B, B0, hB⟩ := T.op_z ch hl 1
  refine ⟨2 * l * ((|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * (K * B)), by positivity, ?_⟩
  filter_upwards [hB, Zg_ev hl] with z a1 g
  simp only [mul_one, pow_one] at a1
  have n0 := g.n0
  obtain ⟨i1, i2⟩ := T.Ph_crude ch g.sph hu.mem.2 L hb W a1
  refine ⟨i1, i2.trans ?_⟩
  rw [ed_dim]
  have e : (z.2.2.1 : ℝ) * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * ((z.2.2.2 : ℝ)⁻¹ * (K * (z.2.2.1 * (B * z.2.2.2)))) =
      z.2.2.1 * ((|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * (K * B)) := by field_simp
  rw [e]
  calc _ ≤ 2 * l * z.2.2.2 * ((|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * (K * B)) := mul_le_mul_of_nonneg_right g.up (by positivity)
    _ = _ := by ring

/-- **Coupling with an independent Gaussian matrix**, at a cost of `o(n ^ 2)`. -/
theorem cpl_z (h0 : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, ∃ (Γ : Measure ((Sb S (Ed z.2.2.1) z.2.2.2 × (Fin z.2.2.2 → Ed z.2.2.1)) × (Fin z.2.2.2 → Ed z.2.2.1))) (α' : Measure (Sb S (Ed z.2.2.1) z.2.2.2)),
    Cpl Γ α' (Pz h1 h2 p ch L b z) (ε * (z.2.2.2 : ℝ) ^ 2) := by
  obtain ⟨Q, Q0, hQ⟩ := T.Ph_lin ch hl hu L hb h0
  set ε' := ε / 18 with hε'
  have e0 : 0 < ε' := by positivity
  filter_upwards [Zg_ev hl, hQ, Ft_k (lin_sq l Q e0),
    Ft_s (l := l) (P := fun s k => (dat ch (Ed k.1) k.2 (sst (Ed k.1) s)).inf (sphU (Ed k.1)) ≤ ε' * (k.2 : ℝ) ^ 2) (by filter_upwards [self_mem_nhdsWithin] with s hs; exact inf_sq ch hl (le_of_lt hs) e0),
    Ft_rs (l := l) (P := fun r _ k => -((k.1 : ℝ) * Real.log (r / √k.1)) ≤ ε' * (k.2 : ℝ) ^ 2) (fun r hr => Eventually.of_forall fun _ => log_sq hl hr e0),
    Ft_rs (l := l) (P := fun r _ k => 2⁻¹ * (1 + r ^ 2 / b ^ 2) ≤ ε' * (k.2 : ℝ) ^ 2) (fun r _ => Eventually.of_forall fun _ => const_sq l _ e0),
    Ft_k (const_sq l 1 e0)] with z g q1 q2 q3 q4 q5 q6
  have := g.nt
  have h3 : Mb (Mz ch z) (fun ω => Ph b (AA h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) L ω)) (ε' * (z.2.2.2 : ℝ) ^ 2) :=
    ⟨q1.1, ((integral_mono q1.1 q1.1.abs fun ω => le_abs_self _).trans q1.2).trans q2⟩
  have e5 : rz z ^ 2 * (b⁻¹) ^ 2 * (Module.finrank ℝ (Ed z.2.2.1) : ℝ) = z.1 ^ 2 / b ^ 2 := by rw [ed_dim, mul_right_comm, g.R2]; field_simp
  obtain ⟨Γ, α', H⟩ := T.cpl_P1 ch g.sph hu.mem.2 L hb g.R0 (V := 5 * (ε' * (z.2.2.2 : ℝ) ^ 2)) q3 h3 (by
    rw [e5, ed_dim]
    have e6 : rz z = z.1 / √z.2.2.1 := rfl
    rw [e6]
    have : 0 ≤ ε' * (z.2.2.2 : ℝ) ^ 2 := by positivity
    linarith) (by positivity)
  exact ⟨Γ, α', H.le (by rw [hε'] at q6 ⊢; linarith)⟩
end Smo
end Full
