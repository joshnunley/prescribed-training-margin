import Full.Smooth
import Full.Ent
/-! The entropy formula for every margin channel of finite entropy. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h' : S → ℝ → ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dir_law [IsProbabilityMeasure π] {σ : Measure E} (hσ : Sph σ) :
    ((π.prod (stdGaussian E)).prod σ).map (fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫)) = π.prod g1 := by
  have := hσ.prob
  have m : Measurable fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable fun p : (S × E) × E => F (p.1.1, ⟪p.1.2, p.2⟫) := hF.comp m
  rw [lintegral_map hF m, lintegral_prod_symm _ hG.aemeasurable]
  have e : ∀ᵐ v ∂σ, ∫⁻ y : S × E, F (y.1, ⟪y.2, v⟫) ∂(π.prod (stdGaussian E)) = ∫⁻ z, F z ∂(π.prod g1) := hσ.nm.mono fun v hv => by
    rw [g1, ← row_law hv, lintegral_map hF (by fun_prop)]
  refine (lintegral_congr_ae e).trans ?_
  simp

/-- Close channels have close one-row entropies. -/
theorem Near.row {ε : ℝ} (hn : Near π h h' ε) (ch : Chan π h) (ch' : Chan π h') {σ : Measure E} (hσ : Sph σ) :
    |(rw1 E ch).inf σ - (rw1 E ch').inf σ| ≤ ε := by
  have := hσ.prob
  have := ch.prob
  exact hn (S × E) E (π.prod (stdGaussian E)) σ (fun p => (p.1.1, ⟪p.1.2, p.2⟫)) (by fun_prop) (dir_law hσ)

/-- Replacing the channel in every row. -/
theorem Near.tow {ε : ℝ} (hn : Near π h h' ε) (ch : Chan π h) (ch' : Chan π h') (e : Ex E) (n : ℕ) : ∀ {ρ : Measure E}, Sph ρ →
    |(Ex.tow (rw1 E ch) e n).inf ρ - (Ex.tow (rw1 E ch') e n).inf ρ| ≤ n * ε := by
  induction n with
  | zero => intro ρ _; simp [Ex.tow]
  | succ n ih =>
    intro ρ hρ
    set r := rw1 E ch
    set r' := rw1 E ch'
    set f := Ex.tow r e n with hf
    set f' := Ex.tow r' e n with hf'
    change |(r.mul f).inf ρ - (r'.mul f').inf ρ| ≤ _
    have a1 : |(r.mul f).inf ρ - (r'.mul f).inf ρ| ≤ ε := by
      rw [Ex.inf_comm, Ex.inf_comm (e := r'), Ex.inf_mul _ _ hρ, Ex.inf_mul _ _ hρ, add_sub_add_left_eq_sub, ← Ex.av_sub _ hρ r.obs_inf r'.obs_inf]
      refine (Ex.av_abs _ _ ρ).trans ?_
      rw [← Ex.av_const f hρ ε]
      exact Ex.av_mono _ hρ (r.obs_inf.sub r'.obs_inf).abs (Obs.const ε) fun σ hσ => hn.row ch ch' hσ
    have a2 : |(r'.mul f).inf ρ - (r'.mul f').inf ρ| ≤ n * ε := by
      rw [Ex.inf_mul _ _ hρ, Ex.inf_mul _ _ hρ, add_sub_add_left_eq_sub, ← Ex.av_sub _ hρ f.obs_inf f'.obs_inf]
      refine (Ex.av_abs _ _ ρ).trans ?_
      rw [← Ex.av_const r' hρ (n * ε)]
      exact Ex.av_mono _ hρ (f.obs_inf.sub f'.obs_inf).abs (Obs.const _) fun σ hσ => ih hσ
    refine (abs_sub_le _ _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    push_cast; ring

theorem Near.At {ε : ℝ} (hn : Near π h h' ε) (ch : Chan π h) (ch' : Chan π h') {ρ : Measure E} (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    |At ch ρ n t - At ch' ρ n t| ≤ n * ε := hn.tow ch ch' (sd E t) n hρ
end

theorem mark_law [IsProbabilityMeasure π] {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ((π.prod g1).prod g1).map (fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2)) = π.prod g1 := by
  have m : Measurable fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG : Measurable fun p : (S × ℝ) × ℝ => F (p.1.1, √q * p.1.2 + √(1 - q) * p.2) := hF.comp m
  rw [lintegral_map hF m, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hG.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun a => ?_
  have m2 : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hF2 : Measurable fun x => F (a, x) := hF.comp measurable_prodMk_left
  conv_rhs => rw [← g1_mix h0 h1]
  have hG2 : Measurable fun p : ℝ × ℝ => F (a, √q * p.1 + √(1 - q) * p.2) := hF2.comp m2
  rw [lintegral_map hF2 m2, lintegral_prod _ hG2.aemeasurable]

theorem Chan.psi_int (ch : Chan π h) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Integrable (fun y : S × ℝ => klFun (gm (h y.1) q (√q * y.2))) (π.prod g1) := by
  have := ch.prob
  exact mix_kl (W := fun p : (S × ℝ) × ℝ => (p.1.1, √q * p.1.2 + √(1 - q) * p.2)) (f := fun p : S × ℝ => h p.1 p.2) (by fun_prop)
    (mark_law h0 h1) ch.meas (fun _ => ch.nn _ _) ch.int ch.ent

theorem Chan.psi_eq (ch : Chan π h) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Psi π h q = ∫ y : S × ℝ, klFun (gm (h y.1) q (√q * y.2)) ∂(π.prod g1) := by
  have := ch.prob
  rw [integral_prod _ (ch.psi_int h0 h1)]; rfl

theorem Near.psi {ε : ℝ} (hn : Near π h h' ε) (ch : Chan π h) (ch' : Chan π h') {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : |Psi π h q - Psi π h' q| ≤ ε := by
  have := ch.prob
  rw [ch.psi_eq hq.1 hq.2, ch'.psi_eq hq.1 hq.2]
  exact hn (S × ℝ) ℝ (π.prod g1) g1 (fun p => (p.1.1, √q * p.1.2 + √(1 - q) * p.2)) (by fun_prop) (mark_law hq.1 hq.2)

namespace Chan
variable (ch : Chan π h)
include ch

theorem psi_nn (q : ℝ) : 0 ≤ Psi π h q :=
  integral_nonneg fun _ => integral_nonneg fun _ => klFun_nonneg (integral_nonneg fun _ => ch.nn _ _)

theorem psi_mono : MonotoneOn (Psi π h) (Icc 0 1) := fun x hx y hy hxy => by
  have := ch.prob
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h', c, C, Λ, T, ch', hn⟩ := approx ch (half_pos hε)
  have h1 := abs_le.mp (hn.psi ch ch' hx)
  have h2 := abs_le.mp (hn.psi ch ch' hy)
  have h3 := Full.psi_mono (π := π) T ch'.meas hx hy hxy
  linarith [h1.2, h2.1]

theorem psi_convex : ConvexOn ℝ (Icc 0 1) (Psi π h) := by
  have := ch.prob
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨h', c, C, Λ, T, ch', hn⟩ := approx ch (half_pos hε)
  have h1 := abs_le.mp (hn.psi ch ch' hx)
  have h2 := abs_le.mp (hn.psi ch ch' hy)
  have h4 := abs_le.mp (hn.psi ch ch' (convex_Icc (0:ℝ) 1 hx hy ha hb hab))
  have h3 := (Full.psi_convex (π := π) T ch'.meas).2 hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have h5 := mul_le_mul_of_nonneg_left h1.1 ha
  have h6 := mul_le_mul_of_nonneg_left h2.1 hb
  have h7 : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
  linarith [h4.2]

theorem psi_cont : ContinuousOn (Psi π h) (Icc 0 1) := by
  have := ch.prob
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨h', c, C, Λ, T, ch', hn⟩ := approx ch (half_pos hε)
  refine ⟨Psi π h', Full.psi_cont (π := π) T ch'.meas, fun q hq => hu ?_⟩
  rw [Real.dist_eq]; linarith [hn.psi ch ch' hq]

end Chan

theorem Us_near {F F' : ℝ → ℝ} {d n t ε : ℝ} (hd : 0 ≤ d) (hm' : MonotoneOn F' (Icc 0 1)) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (h : ∀ q ∈ Icc (0:ℝ) 1, |F q - F' q| ≤ ε) : Us d F n t ≤ Us d F' n t + n * ε := Us_le fun r hr => by
  have h1 := le_Us hd hm' hn ht hr
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (h r ⟨hr.1, hr.2.le⟩)).2 hn
  unfold obj at *; linarith

/-- **The entropy formula (Proposition 8).** Relative entropy of the data after `N` rows and a side observation of strength `t`,
uniformly in `N` and `t` of the order of the dimension. -/
theorem entropy (ch : Chan π h) {α S₀ ε : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S₀) (hε : 0 < ε) : ∃ D : ℕ,
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (ρ : Measure E), Sph ρ → Ex.Rot ρ → D ≤ Module.finrank ℝ E → ∀ (N : ℕ) (t : ℝ≥0), (N:ℝ) ≤ α * Module.finrank ℝ E →
      (t:ℝ) ≤ S₀ * Module.finrank ℝ E → |At ch ρ N t - Us (Module.finrank ℝ E) (Psi π h) N t| ≤ ε * Module.finrank ℝ E := by
  have := ch.prob
  set ε1 := ε / (4 * (α + 1)) with hε1
  have e10 : 0 < ε1 := by positivity
  have e11 : α * ε1 ≤ ε / 4 := by
    rw [hε1, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  obtain ⟨h', c, C, Λ, T, ch', hn⟩ := approx ch e10
  obtain ⟨D, hD⟩ := T.entropy ch' hα hS (half_pos hε)
  refine ⟨D, fun E _ _ _ _ _ ρ hρ hr hdim N t hN ht => ?_⟩
  have h1 := hD E ρ hρ hr hdim N t hN ht
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have h2 := hn.At ch ch' hρ N t
  have h3 := Us_near d0 (Full.psi_mono (π := π) T ch'.meas) N.cast_nonneg (NNReal.coe_nonneg t) fun q hq => hn.psi ch ch' hq
  have h4 := Us_near d0 ch.psi_mono N.cast_nonneg (NNReal.coe_nonneg t) fun q hq => (abs_sub_comm _ _).trans_le (hn.psi ch ch' hq)
  have h5 : N * ε1 ≤ ε / 4 * d := by
    have a1 := mul_le_mul_of_nonneg_right hN e10.le
    have a2 := mul_le_mul_of_nonneg_right e11 d0
    linarith
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Full
