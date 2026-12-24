import Full.Fa6
import Full.Rb3
/-! **Averages of the sources**: inner products of rows and of fresh vectors converge in probability. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} {r : ℝ}

/-- One row of the sources. -/
abbrev Src : Type := ℝ × (ℕ → ℝ)
/-- Law of the sources for the sizes `k = (d, n)`. -/
abbrev lP (ν : Measure ℝ) (k : ℕ × ℕ) : Measure (Lz (Ed k.1) k.2) := lzm ν (Ed k.1) k.2

/-- The values of `F` on the rows, divided by `√n`. -/
def io (F : Src → ℝ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.2 := (√(k.2:ℝ))⁻¹ • cvc fun j => F (ω.1 j)
/-- Fresh vector `j`, divided by `√n`. -/
def fvr (j : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.1 := (√(k.2:ℝ))⁻¹ • ω.2 j

theorem inv_sq_n (n : ℕ) : (√(n:ℝ))⁻¹ * (√(n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]

theorem io_add (F F' : Src → ℝ) (k : ℕ × ℕ) (ω) : io (fun x => F x + F' x) k ω = io F k ω + io F' k ω := by
  unfold io; rw [← smul_add]; congr 1
theorem io_smul (a : ℝ) (F : Src → ℝ) (k : ℕ × ℕ) (ω) : io (fun x => a * F x) k ω = a • io F k ω := by
  unfold io; rw [smul_comm]; congr 1
theorem io_sum {κ : Type} (s : Finset κ) (F : κ → Src → ℝ) (k : ℕ × ℕ) (ω) : io (fun x => ∑ i ∈ s, F i x) k ω = ∑ i ∈ s, io (F i) k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold io; ext j; simp [cvc]
  | insert i s hi ih => rw [Finset.sum_insert hi, ← ih, ← io_add]; congr 1; funext x; rw [Finset.sum_insert hi]

theorem io_ip_eq (F F' : Src → ℝ) (k : ℕ × ℕ) (ω) : ⟪io F k ω, io F' k ω⟫ = avr (fun x => F x * F' x) ω.1 := by
  unfold io
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_sq_n, cvc_inner, avr, div_eq_inv_mul]

variable [IsProbabilityMeasure ν]

/-- **Law of large numbers** for the rows. -/
theorem lln_src {φ : Src → ℝ} (mφ : Measurable φ) (hφ : Integrable φ (rwm ν)) : TP (Rg r) (lP ν) (fun _ ω => avr φ ω.1) (∫ x, φ x ∂(rwm ν)) := by
  intro ε hε
  have a := (Sm.comp (lln (μ := rwm ν) mφ hφ (half_pos hε)) (Rg.snd (r := r)))
  have b := a.map (ν := lP ν) (f := fun k ω => ω.1) (fun k => measurable_fst) (fun k => by rw [lP, lzm, Measure.map_fst_prod, measure_univ, one_smul])
  exact b.mono (Eventually.of_forall fun k ω h => lt_of_lt_of_le (half_lt_self hε) h)

theorem io_ip {F F' : Src → ℝ} (mF : Measurable F) (mF' : Measurable F') (h : Integrable (fun x => F x * F' x) (rwm ν)) : TP (Rg r) (lP ν) (fun k ω => ⟪io F k ω, io F' k ω⟫) (∫ x, F x * F' x ∂(rwm ν)) :=
  (lln_src (mF.mul mF') h).congr fun k ω => io_ip_eq F F' k ω

theorem A_mp (j : ℕ) (k : ℕ × ℕ) : MeasurePreserving (fun ω : Lz (Ed k.1) k.2 => ω.2 j) (lP ν k) (stdGaussian (Ed k.1)) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussian (Ed k.1)) j).comp measurePreserving_snd

theorem fvr_norm (hr : 0 < r) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ‖fvr j k ω‖) √r := by
  intro ε hε
  have b := (nmh hr (half_pos hε)).map (ν := lP ν) (f := fun k ω => ω.2 j) (fun k => (A_mp (ν := ν) j k).measurable) (fun k => (A_mp j k).map_eq)
  refine b.mono (Eventually.of_forall fun k ω h => lt_of_lt_of_le (half_lt_self hε) ?_)
  have h : ε ≤ |‖fvr j k ω‖ - √r| := h
  rwa [fvr, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul] at h

theorem fvr_self (hr : 0 < r) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr j k ω, fvr j k ω⟫) r :=
  (((fvr_norm (ν := ν) hr j).mul (fvr_norm hr j)).cast (Real.mul_self_sqrt hr.le)).congr fun _ _ => real_inner_self_eq_norm_mul_norm _

theorem fvr_dir {v : ∀ k : ℕ × ℕ, Ed k.1} (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr j k ω, v k⟫) 0 := by
  intro ε hε
  have T : Tendsto (fun k : ℕ × ℕ => ENNReal.ofReal (1 / (ε / 2 * √(k.2:ℝ)) ^ 2)) (Rg r) (𝓝 0) := by
    have a : Tendsto (fun k : ℕ × ℕ => 1 / (ε / 2 * √(k.2:ℝ)) ^ 2) (Rg r) (𝓝 0) := by
      have b : Tendsto (fun x : ℝ => 1 / (ε / 2 * √x) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_sqrt_atTop.const_mul_atTop (half_pos hε)))
      exact b.comp Rg.rows
    simpa using ENNReal.tendsto_ofReal a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hv, Rg.pos (l := r)] with k h1 k0
  have sn := Real.sqrt_pos.mpr k0
  refine le_trans ?_ (tail_e h1 (M := ε / 2 * √(k.2:ℝ)) (by positivity))
  rw [← (A_mp (ν := ν) j k).map_eq]
  refine le_trans (measure_mono fun ω h => ?_) (Measure.le_map_apply (A_mp (ν := ν) j k).measurable.aemeasurable _)
  have h : ε ≤ |⟪fvr j k ω, v k⟫ - 0| := h
  change ε / 2 * √(k.2:ℝ) < |⟪ω.2 j, v k⟫|
  rw [sub_zero, fvr, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr sn), ← div_eq_inv_mul, le_div_iff₀ sn] at h
  nlinarith

theorem A_ip (k : ℕ × ℕ) {i j : ℕ} (h : i ≠ j) : ∫⁻ ω, ENNReal.ofReal (⟪ω.2 i, ω.2 j⟫ ^ 2) ∂(lP ν k) = ENNReal.ofReal k.1 := by
  have m : Measurable fun ω : Lz (Ed k.1) k.2 => ENNReal.ofReal (⟪ω.2 i, ω.2 j⟫ ^ 2) := by fun_prop
  have m2 : Measurable fun p : Lz (Ed k.1) k.2 × Ed k.1 => ENNReal.ofReal (⟪p.1.2 i, p.2⟫ ^ 2) := by fun_prop
  refine ((uA_mp (n := k.2) (E := Ed k.1) ν j).lintegral_comp m).symm.trans ?_
  have e (p : Lz (Ed k.1) k.2 × Ed k.1) : ENNReal.ofReal (⟪(uA j p.1 p.2).2 i, (uA j p.1 p.2).2 j⟫ ^ 2) = ENNReal.ofReal (⟪p.1.2 i, p.2⟫ ^ 2) := by rw [uA_ne h, uA_self]
  simp only [e]
  refine (lintegral_prod _ m2.aemeasurable).trans ?_
  have e2 (ω : Lz (Ed k.1) k.2) : ∫⁻ a, ENNReal.ofReal (⟪ω.2 i, a⟫ ^ 2) ∂(stdGaussian (Ed k.1)) = ENNReal.ofReal (‖ω.2 i‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((ip_mom (ω.2 i)).2.2.1.congr (Eventually.of_forall fun a => by rw [real_inner_comm])) (Eventually.of_forall fun a => sq_nonneg _)]
    congr 1
    rw [← inner_sq (ω.2 i)]
    exact integral_congr_ae (Eventually.of_forall fun a => by beta_reduce; rw [real_inner_comm])
  simp only [e2]
  have m3 : Measurable fun a : Ed k.1 => ENNReal.ofReal (‖a‖ ^ 2) := by fun_prop
  refine ((A_mp (ν := ν) i k).lintegral_comp m3).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal norm_sq_int (Eventually.of_forall fun a => sq_nonneg _), norm_sq_mean, finrank_euclideanSpace_fin]

theorem fvr_ip {i j : ℕ} (h : i ≠ j) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr i k ω, fvr j k ω⟫) 0 := by
  intro ε hε
  have T : Tendsto (fun k : ℕ × ℕ => ENNReal.ofReal ((ε ^ 2)⁻¹ * ((k.1:ℝ) / k.2 * (k.2:ℝ)⁻¹))) (Rg r) (𝓝 0) := by
    have a := (Rg.ratio (l := r)).mul (tendsto_inv_atTop_zero.comp (Rg.rows (l := r)))
    simpa using ENNReal.tendsto_ofReal (a.const_mul (ε ^ 2)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Rg.pos (l := r)] with k k0
  have m : Measurable fun ω : Lz (Ed k.1) k.2 => ENNReal.ofReal (⟪ω.2 i, ω.2 j⟫ ^ 2) := by fun_prop
  have hc : ENNReal.ofReal ((ε * k.2) ^ 2) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have M := meas_ge_le_lintegral_div m.aemeasurable hc ENNReal.ofReal_ne_top (μ := lP ν k)
  rw [A_ip k h, ← ENNReal.ofReal_div_of_pos (by positivity)] at M
  have e : (k.1:ℝ) / (ε * k.2) ^ 2 = (ε ^ 2)⁻¹ * ((k.1:ℝ) / k.2 * (k.2:ℝ)⁻¹) := by field_simp
  rw [e] at M
  refine (measure_mono fun ω h => ?_).trans M
  have h : ε ≤ |⟪fvr i k ω, fvr j k ω⟫ - 0| := h
  rw [sub_zero, fvr, fvr, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_sq_n, abs_mul, abs_of_pos (inv_pos.mpr k0), ← div_eq_inv_mul, le_div_iff₀ k0] at h
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs ⟪ω.2 i, ω.2 j⟫]
  exact pow_le_pow_left₀ (by positivity) h 2
end Full
