import Full.Gen1
import Full.Mo3
/-! **Second moment of the score** `F` for a general channel. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l : ℝ}

theorem of_lint {X : Type} [MeasurableSpace X] {μ : Measure X} {φ : X → ℝ} (mφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) {b : ℝ} (hb : 0 ≤ b) (h : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ ENNReal.ofReal b) : Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ b := by
  have i : Integrable φ μ := (lintegral_ofReal_ne_top_iff_integrable mφ.aestronglyMeasurable (Eventually.of_forall h0)).mp (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp h

theorem sq_near {θ x y : ℝ} (h0 : 0 < θ) : |x ^ 2 - y ^ 2| ≤ θ * y ^ 2 + (1 / θ + 1) * (x - y) ^ 2 := by
  have k : 2 * |y * (x - y)| ≤ θ * y ^ 2 + 1 / θ * (x - y) ^ 2 := by
    have e : θ * y ^ 2 + 1 / θ * (x - y) ^ 2 - 2 * |y * (x - y)| = 1 / θ * (θ * |y| - |x - y|) ^ 2 := by
      rw [abs_mul, ← sq_abs y, ← sq_abs (x - y)]; field_simp; ring
    have : 0 ≤ 1 / θ * (θ * |y| - |x - y|) ^ 2 := by positivity
    linarith
  have e : x ^ 2 - y ^ 2 = 2 * (y * (x - y)) + (x - y) ^ 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg (x - y))]
  linarith

/-- **`E F² = u² p² / (1 - p)`** at the maximizer `p`, for every channel. -/
theorem nv_sq_all [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (fin : Integrable (fun q : S × ℝ × ℝ => q.2.2 ^ 2) (nv π h p)) :
    ∫ q, q.2.2 ^ 2 ∂(nv π h p) = l * p ^ 2 / (1 - p) := by
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  set A := ∫ q, q.2.2 ^ 2 ∂(nv π h p)
  set b : ℝ → ℝ := fun x => l * x ^ 2 / (1 - x) with hb
  have bc : ContinuousAt b p := ContinuousAt.div (by fun_prop) (by fun_prop) q0.ne'
  have b0 : 0 ≤ b p := by simp only [hb]; positivity
  refine eq_of_forall_dist_le fun η hη => ?_
  rw [Real.dist_eq]
  set θ := min 1 (η / 2 / (b p + 3)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θ2 : θ * (b p + 3) ≤ η / 2 := by
    calc _ ≤ η / 2 / (b p + 3) * (b p + 3) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨κ', k0', hκ'⟩ := Metric.eventually_nhds_iff.mp (bc.eventually (Metric.ball_mem_nhds (b p) (lt_min one_pos (half_pos hη))))
  obtain ⟨κ, k0, H⟩ := nv_near ch hp p1 (show 0 < θ ^ 2 by positivity)
  obtain ⟨g, g1', g2', c, C, Λ, p', θ', f1, f2, f3, M2, M3, T, cg, hp', n1, D⟩ := near_smo ch hl hu (show 0 < min κ (min (p / 2) (κ' / 2)) by positivity)
  have z : min κ (min (p / 2) (κ' / 2)) ≤ κ := min_le_left _ _
  have n2 := n1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have n3 := n1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have r0 : 0 < p' := by linarith [(abs_le.mp n2).1]
  have r2 := hp'.mem.2
  have bn : |b p' - b p| < min 1 (η / 2) := hκ' (y := p') (by rw [Real.dist_eq]; linarith)
  have b1 := (abs_lt.mp (bn.trans_le (min_le_left _ _))).2
  have b2 := bn.trans_le (min_le_right _ _)
  obtain ⟨-, -, Γ, a, b', d, e⟩ := H g p' θ' f1 f2 f3 M2 M3 ⟨D.c1, D.c2, D.c3, D.t0, D.t1, D.te.trans z, D.hbe.trans z, D.e2, D.e3, D.k2.trans z, D.k3.trans z, D.b2, D.b3, D.m2, D.m3, D.mb.trans z⟩ (n1.trans z)
  have m : Measurable fun q : S × ℝ × ℝ => q.2.2 ^ 2 := by fun_prop
  have bp : 0 ≤ b p' := by simp only [hb]; exact div_nonneg (by positivity) (by linarith)
  have i1 : Integrable (fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => q.1.2.2 ^ 2) Γ := by
    rw [← b'] at fin; exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp fin
  have e1 : ∫ q, q.1.2.2 ^ 2 ∂Γ = A := by
    have := integral_map (μ := Γ) measurable_fst.aemeasurable (f := fun q : S × ℝ × ℝ => q.2.2 ^ 2) m.aestronglyMeasurable
    rw [b'] at this; exact this.symm
  have s1 := nv_sq T cg hl hp' r0
  have s2 : ∫⁻ q, ENNReal.ofReal (q.2.2.2 ^ 2) ∂Γ = ENNReal.ofReal (b p') := by
    rw [← s1, ← d, lintegral_map m.ennreal_ofReal measurable_snd]
  obtain ⟨i2, -⟩ := of_lint (φ := fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => q.2.2.2 ^ 2) (by fun_prop) (fun _ => sq_nonneg _) bp s2.le
  have e2 : ∫ q, q.2.2.2 ^ 2 ∂Γ = b p' := by
    rw [← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun _ => sq_nonneg _)] at s2
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) bp).mp s2
  obtain ⟨i3, e3⟩ := of_lint (μ := Γ) (φ := fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => (q.1.2.2 - q.2.2.2) ^ 2) (by fun_prop) (fun _ => sq_nonneg _) (sq_nonneg θ)
    ((lintegral_mono fun q => (by unfold c3; exact le_add_self)).trans e)
  have key : |A - b p'| ≤ θ * b p' + (1 / θ + 1) * θ ^ 2 := by
    rw [← e1, ← e2, ← integral_sub i1 i2]
    have j : Integrable (fun q : (S × ℝ × ℝ) × (S × ℝ × ℝ) => θ * q.2.2.2 ^ 2 + (1 / θ + 1) * (q.1.2.2 - q.2.2.2) ^ 2) Γ := (i2.const_mul θ).add (i3.const_mul (1 / θ + 1))
    refine abs_integral_le_integral_abs.trans ((integral_mono (i1.sub i2).abs j fun q => sq_near θ0).trans ?_)
    rw [integral_add (i2.const_mul θ) (i3.const_mul _), integral_const_mul, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (by positivity))
  have e4 : (1 / θ + 1) * θ ^ 2 = θ + θ ^ 2 := by field_simp
  rw [e4] at key
  have := abs_sub_le A (b p') (b p)
  nlinarith

/-- The second moment of `F` in the scalar problem. -/
theorem Cls.f_two {f : ℝ → ℝ} (C : Cls f) (hl : 0 < l) (hu : Uni (Psi dU (U1 f)) l p) : ∫ q, q.2 ^ 2 ∂(zfl dU (U1 f) p) = l * p ^ 2 / (1 - p) := by
  have hp := C.p_pos hl hu
  have h := C.sc hp hu.mem.2
  have e : zfl dU (U1 f) p = (nv dU (U1 f) p).map Prod.snd := by rw [zfl, trip_eq C.marg.chan hp.le hu.mem.2.le]
  have i := ml_sq h.f2
  rw [e] at i ⊢
  rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
  exact nv_sq_all C.marg.chan hl hu hp ((integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp i)
end Full
