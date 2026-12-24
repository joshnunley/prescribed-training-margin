import Full.Lln
import MarginDual
/-! **The scalar cost** (10) and its dual formula. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Cost
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F H D : Ω → ℝ} {l v : ℝ}

/-- `inf {E D² : D ≥ H, E[F D] = 0}`, with the value `∞` if there is no such `D`. -/
def cost (μ : Measure Ω) (H F : Ω → ℝ) : ℝ≥0∞ := ⨅ (D : Ω → ℝ) (_ : Allowed μ F H D), ENNReal.ofReal (∫ ω, D ω ^ 2 ∂μ)

theorem ml_mul {A B : Ω → ℝ} (a : MemLp A 2 μ) (b : MemLp B 2 μ) : Integrable (fun x => A x * B x) μ := a.integrable_mul b
theorem ml_sq {A : Ω → ℝ} (a : MemLp A 2 μ) : Integrable (fun x => A x ^ 2) μ := by simpa only [sq] using ml_mul a a

theorem root_ex (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x) (neg : ∫ x, F x * H x ∂μ < 0) : ∃ l, ∫ x, F x * clipped H F l x ∂μ = 0 := by
  have ml (l : ℝ) : MemLp (clipped H F l) 2 μ := h.sup (f.const_mul l)
  have ii (l : ℝ) := ml_mul f (ml l)
  have lip (l l' : ℝ) : |(∫ x, F x * clipped H F l x ∂μ) - ∫ x, F x * clipped H F l' x ∂μ| ≤ (∫ x, F x ^ 2 ∂μ) * |l - l'| := by
    rw [← integral_sub (ii l) (ii l'), ← integral_mul_const]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae ((ii l).sub (ii l')).abs ((ml_sq f).mul_const _) ?_)
    filter_upwards [pos] with x hx
    have : |clipped H F l x - clipped H F l' x| ≤ |l * F x - l' * F x| := by
      unfold clipped
      exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    rw [← mul_sub, abs_mul, abs_of_pos hx]
    calc F x * |clipped H F l x - clipped H F l' x| ≤ F x * |l * F x - l' * F x| := mul_le_mul_of_nonneg_left this hx.le
      _ = _ := by rw [← sub_mul, abs_mul, abs_of_pos hx]; ring
  have ct : Continuous fun l => ∫ x, F x * clipped H F l x ∂μ := by
    have a0 : 0 ≤ ∫ x, F x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    refine (LipschitzWith.of_dist_le_mul (K := ⟨_, a0⟩) fun l l' => ?_).continuous
    simp only [Real.dist_eq]
    exact lip l l'
  have lim : Tendsto (fun k : ℕ => ∫ x, F x * clipped H F (-(k:ℝ)) x ∂μ) atTop (𝓝 (∫ x, F x * H x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x * H x|) (fun k => (ii _).aestronglyMeasurable) (ml_mul f h).abs (fun k => ?_) ?_
    · filter_upwards [pos] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have : -(k:ℝ) * F x ≤ 0 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k
                                    nlinarith
      unfold clipped
      rcases le_total (H x) (-(k:ℝ) * F x) with q | q
      · rw [max_eq_right q, abs_of_nonpos this, abs_of_nonpos (q.trans this)]; linarith
      · rw [max_eq_left q]
    · filter_upwards [pos] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (-H x / F x)
      filter_upwards [eventually_ge_atTop m] with k hk
      have : -H x / F x ≤ k := hm.trans (by exact_mod_cast hk)
      rw [div_le_iff₀ hx] at this
      unfold clipped
      rw [max_eq_left (by linarith)]
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds neg)).exists
  have h0 : 0 ≤ ∫ x, F x * clipped H F 0 x ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [pos] with x hx
    exact mul_nonneg hx.le (by unfold clipped; simp)
  obtain ⟨l, -, hl⟩ := intermediate_value_Icc (a := -(k:ℝ)) (b := 0) (by simp) ct.continuousOn ⟨hk.le, h0⟩
  exact ⟨l, hl⟩

/-- Dual value at a large negative multiplier. -/
theorem dual_neg (f : MemLp F 2 μ) (h : MemLp H 2 μ) (k : ℝ) :
    dualValue μ H F (-k) = (∫ x, H x ^ 2 ∂μ) + 2 * k * (∫ x, F x * H x ∂μ) - ∫ x, max 0 (-(H x + k * F x)) ^ 2 ∂μ := by
  have m1 : MemLp (fun x => max 0 (-(H x + k * F x))) 2 μ := (MemLp.zero (ε := ℝ)).sup (h.add (f.const_mul k)).neg
  have e (x : Ω) : max 0 (H x - -k * F x) ^ 2 = H x ^ 2 + 2 * k * (F x * H x) + k ^ 2 * F x ^ 2 - max 0 (-(H x + k * F x)) ^ 2 := by
    rcases le_total 0 (H x + k * F x) with q | q
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have i1 : Integrable (fun x => H x ^ 2 + 2 * k * (F x * H x)) μ := (ml_sq h).add ((ml_mul f h).const_mul _)
  have i2 : Integrable (fun x => H x ^ 2 + 2 * k * (F x * H x) + k ^ 2 * F x ^ 2) μ := i1.add ((ml_sq f).const_mul _)
  rw [dualValue]
  simp only [e]
  rw [integral_sub i2 (ml_sq m1), integral_add i1 ((ml_sq f).const_mul _), integral_add (ml_sq h) ((ml_mul f h).const_mul _), integral_const_mul, integral_const_mul]
  ring

theorem rest_lim (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x) : Tendsto (fun k : ℕ => ∫ x, max 0 (-(H x + (k:ℝ) * F x)) ^ 2 ∂μ) atTop (𝓝 0) := by
  have m1 (k : ℝ) : MemLp (fun x => max 0 (-(H x + k * F x))) 2 μ := (MemLp.zero (ε := ℝ)).sup (h.add (f.const_mul k)).neg
  have : Tendsto (fun k : ℕ => ∫ x, max 0 (-(H x + (k:ℝ) * F x)) ^ 2 ∂μ) atTop (𝓝 (∫ x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => H x ^ 2) (fun k => (ml_sq (m1 k)).aestronglyMeasurable) (ml_sq h) (fun k => ?_) ?_
    · filter_upwards [pos] with x hx
      have h1 : 0 ≤ (k:ℝ) * F x := mul_nonneg (Nat.cast_nonneg k) hx.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_total 0 (H x + k * F x) with q | q
      · rw [max_eq_left (by linarith)]; simpa using sq_nonneg (H x)
      · rw [max_eq_right (by linarith)]; nlinarith
    · filter_upwards [pos] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (-H x / F x)
      filter_upwards [eventually_ge_atTop m] with k hk
      have : -H x / F x ≤ k := hm.trans (by exact_mod_cast hk)
      rw [div_le_iff₀ hx] at this
      rw [max_eq_left (by linarith)]; simp
  simpa using this

theorem cost_ge (f : MemLp F 2 μ) (h : MemLp H 2 μ) (l : ℝ) : ENNReal.ofReal (dualValue μ H F l) ≤ cost μ H F :=
  le_iInf₂ fun _ hD => ENNReal.ofReal_le_ofReal (lower f h hD l)

theorem cost_le_of (d : Allowed μ F H D) : cost μ H F ≤ ENNReal.ofReal (∫ ω, D ω ^ 2 ∂μ) := iInf₂_le D d

theorem cost_lt {w : ℝ≥0∞} : cost μ H F < w ↔ ∃ D, Allowed μ F H D ∧ ENNReal.ofReal (∫ ω, D ω ^ 2 ∂μ) < w := by
  unfold cost
  simp only [iInf_lt_iff, exists_prop]

/-- **Dual formula for the scalar cost.** -/
theorem cost_le (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x) (hv : 0 ≤ v) : cost μ H F ≤ ENNReal.ofReal v ↔ ∀ l, dualValue μ H F l ≤ v := by
  refine ⟨fun hc l => (ENNReal.ofReal_le_ofReal_iff hv).mp ((cost_ge f h l).trans hc), fun hd => ?_⟩
  rcases lt_or_ge (∫ x, F x * H x ∂μ) 0 with neg | nn
  · obtain ⟨l, hl⟩ := root_ex f h pos neg
    refine (cost_le_of (root f h hl)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← (attained f h hl).1]; exact hd l
  · have R := rest_lim f h pos
    have key (k : ℕ) : (∫ x, H x ^ 2 ∂μ) + 2 * k * (∫ x, F x * H x ∂μ) ≤ v + ∫ x, max 0 (-(H x + (k:ℝ) * F x)) ^ 2 ∂μ := by
      have := hd (-(k:ℝ)); rw [dual_neg f h] at this; linarith
    have R1 : Tendsto (fun k : ℕ => v + ∫ x, max 0 (-(H x + (k:ℝ) * F x)) ^ 2 ∂μ) atTop (𝓝 (v + 0)) := R.const_add v
    rw [add_zero] at R1
    have h2 : 0 ≤ ∫ x, H x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have zero : ∫ x, F x * H x ∂μ = 0 := by
      refine le_antisymm (le_of_not_gt fun p => ?_) nn
      obtain ⟨k0, hk0⟩ := exists_nat_ge ((v + 1) / (∫ x, F x * H x ∂μ))
      obtain ⟨k, a, b⟩ := ((R1.eventually (gt_mem_nhds (show v < v + 1 by linarith))).and (eventually_ge_atTop k0)).exists
      have c : (v + 1) / (∫ x, F x * H x ∂μ) ≤ k := hk0.trans (by exact_mod_cast b)
      rw [div_le_iff₀ p] at c
      have := key k
      nlinarith
    refine (cost_le_of (D := H) ⟨h, Eventually.of_forall fun _ => le_rfl, zero⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    refine ge_of_tendsto R1 (Eventually.of_forall fun k => ?_)
    have := key k
    rw [zero] at this; linarith

/-- If the hurdle has a negative weighted mean, the cost is the dual value at some multiplier. -/
theorem cost_eq (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x) (neg : ∫ x, F x * H x ∂μ < 0) : ∃ l, cost μ H F ≤ ENNReal.ofReal (dualValue μ H F l) := by
  obtain ⟨l, hl⟩ := root_ex f h pos neg
  exact ⟨l, by rw [(attained f h hl).1]; exact cost_le_of (root f h hl)⟩

theorem cost_need (f : MemLp F 2 μ) (h : MemLp H 2 μ) (pos : ∀ᵐ x ∂μ, 0 < F x) (hc : cost μ H F < ⊤) : ∫ x, F x * H x ∂μ ≤ 0 := by
  obtain ⟨D, hD, -⟩ := cost_lt.mp hc
  exact necessary f h (pos.mono fun _ hx => hx.le) hD

theorem cost_mono {H' : Ω → ℝ} (hh : H' ≤ᵐ[μ] H) : cost μ H' F ≤ cost μ H F :=
  le_iInf₂ fun D hD => iInf₂_le D ⟨hD.square, hh.trans hD.lower, hD.orth⟩

/-- Mixtures of allowed displacements. -/
theorem allowed_mix {H' H'' D' : Ω → ℝ} (f : MemLp F 2 μ) (d : Allowed μ F H D) (d' : Allowed μ F H' D') {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hh : ∀ᵐ x ∂μ, H'' x ≤ (1 - α) * H x + α * H' x) :
    Allowed μ F H'' (fun x => (1 - α) * D x + α * D' x) ∧ ∫ x, ((1 - α) * D x + α * D' x) ^ 2 ∂μ ≤ (1 - α) * (∫ x, D x ^ 2 ∂μ) + α * ∫ x, D' x ^ 2 ∂μ := by
  have m : MemLp (fun x => (1 - α) * D x + α * D' x) 2 μ := (d.square.const_mul _).add (d'.square.const_mul _)
  refine ⟨⟨m, ?_, ?_⟩, ?_⟩
  · filter_upwards [hh, d.lower, d'.lower] with x a b c
    exact a.trans (add_le_add (mul_le_mul_of_nonneg_left b (by linarith)) (mul_le_mul_of_nonneg_left c h0))
  · have e (x : Ω) : F x * ((1 - α) * D x + α * D' x) = (1 - α) * (F x * D x) + α * (F x * D' x) := by ring
    simp only [e]
    rw [integral_add ((ml_mul f d.square).const_mul _) ((ml_mul f d'.square).const_mul _), integral_const_mul, integral_const_mul, d.orth, d'.orth]; simp
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((ml_sq d.square).const_mul _) ((ml_sq d'.square).const_mul _)]
    refine integral_mono (ml_sq m) (((ml_sq d.square).const_mul _).add ((ml_sq d'.square).const_mul _)) fun x => ?_
    simp only
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (D x - D' x))]
end Full
