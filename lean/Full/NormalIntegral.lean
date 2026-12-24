import Full.Theorem3
import Full.Nm5
import Full.Nm6
/-! **One normal integral for two Gaussian classes** (Section 4.2 of the paper).

The two classes have means `±μ v` and identity covariance. This is the model with density `locf μ` (`Full.locf_law`). Here `m₀ = √(μ² + u²)` is `m0 μ u`, `p = μ²/m₀²` is `pg μ u`, `K(x) = E (x - N)₊` is `pK x`,
`Φ(x)` is `pP x`, `φ(x)` is `gph x` and `V(x) = Var (x - N)₊` is `vK x`. The curve is `l_x = √(1 - V(x)/u²)`, that is `lx (u ^ 2) x`, and `κ_x = m₀ l_x - K(-x)`, that is `kx (m0 μ u) (u ^ 2) x`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {μ u κ x : ℝ}

/-- The law of `(ζ, F)` for two Gaussian classes: `ζ` is a standard normal variable shifted by `m₀` and `F = √p μ` is constant. -/
theorem locf_nu (hμ : 0 < μ) (hu : 0 < u) : nuf (locf μ) (pg μ u) = gnu (m0 μ u) (√(pg μ u) * μ) := by
  obtain ⟨p0, p1⟩ := pg_mem hμ hu
  have e : μ / √(pg μ u) = m0 μ u := by rw [pg_sqrt hμ]; have := (m0_pos hμ u).ne'; field_simp
  rw [nuf, locf_zfl hμ p0 p1, e]; rfl

theorem locf_sc (hμ : 0 < μ) (hu : 0 < u) : Sc (gnu (m0 μ u) (√(pg μ u) * μ)) := by
  obtain ⟨p0, p1⟩ := pg_mem hμ hu
  rw [← locf_nu hμ hu]; exact (locf_cls hμ).sc p0 p1

theorem locf_f (hμ : 0 < μ) (hu : 0 < u) : 0 < √(pg μ u) * μ := mul_pos (Real.sqrt_pos.mpr (pg_mem hμ hu).1) hμ

/-- The test error at the alignment `√p l`. -/
theorem locf_err (hμ : 0 < μ) (u : ℝ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : risk (locf μ) (√(pg μ u) * l) = pP (-(μ ^ 2 * l / m0 μ u)) := by
  have mp := m0_pos hμ u
  have a : μ / m0 μ u ≤ 1 := (div_le_one mp).mpr (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u]))
  have b : 0 ≤ μ / m0 μ u := by positivity
  rw [pg_sqrt hμ, locf_risk ⟨by nlinarith, by nlinarith⟩]
  congr 1; field_simp

/-- **The scalars of two Gaussian classes.** The overlap is `p = μ²/m₀²`, `ζ` is `N(m₀, 1)` and `F = √p μ` is constant, and the fitted direction is the normalized sum of the signed rows. -/
theorem gaussian_classes (hμ : 0 < μ) (hu : 0 < u) :
    Cls (locf μ) ∧ (∀ (d : ℕ) (v : Ed d), ‖v‖ = 1 → obv (locf μ) v = gcl μ v) ∧ Pmax (locf μ) u (pg μ u) ∧ nuf (locf μ) (pg μ u) = g1.map (fun x => (x + m0 μ u, √(pg μ u) * μ)) ∧
      ∀ (d n : ℕ) (z : Fin n → Ed d × Bool), fitDir (U1 (locf μ)) d n (uns z) = ‖∑ i, sgy (z i).2 • (z i).1‖⁻¹ • ∑ i, sgy (z i).2 • (z i).1 :=
  ⟨locf_cls hμ, fun _ _ hv => locf_law hμ hv, locf_max hμ hu, locf_nu hμ hu, fun d n z => locf_dir hμ d n (uns z)⟩

/-- **The functions `K` and `V`** and the derivative of the margin along the curve. -/
theorem normal_functions (hr : 0 < u) (m : ℝ) :
    (∀ x, pK x = ∫ y, max 0 (x - y) ∂g1 ∧ pK x = x * pP x + gph x) ∧
    (∀ x, vK x = (∫ y, max 0 (x - y) ^ 2 ∂g1) - (∫ y, max 0 (x - y) ∂g1) ^ 2 ∧ vK x = (1 + x ^ 2) * pP x + x * gph x - pK x ^ 2) ∧
    (∀ x, HasDerivAt vK (2 * pK x * pP (-x)) x ∧ 0 < 2 * pK x * pP (-x)) ∧
    ∀ x, vK x < u ^ 2 → HasDerivAt (kx m (u ^ 2)) (pP (-x) * (1 - m * pK x / (u ^ 2 * lx (u ^ 2) x))) x :=
  ⟨fun x => ⟨rfl, pK_eq x⟩, fun x => ⟨rfl, vK_eq x⟩, fun x => ⟨vK_der x, mul_pos (mul_pos two_pos (pK_pos x)) (pP_pos _)⟩, fun _ hx => kx_der (by positivity) hx⟩

/-- **Equation (21): the optimal curve for two Gaussian classes.** On the set `V(x) < u²` the margin `κ_x` has a unique maximum, at the unique solution of `K(x) = u² l_x / m₀`. It increases strictly before this point and
decreases strictly after it. The largest margin `κ_*` is the maximum if this is positive, and zero otherwise. For `0 ≤ κ < κ_*` there is exactly one point `x` on the increasing branch with `κ_x = κ`, there
`l(t_κ) = l_x`, and the sharp error is `Φ(-μ² l_x / m₀)`. If `κ_* > 0` the error `R(t_*)` of maximum margin is given by the same formula at the maximum, so the optimal curve runs from the first zero of `κ_x` to the maximum. -/
theorem normal_integral (hμ : 0 < μ) (hu : 0 < u) : ∃ X : ℝ,
    (vK X < u ^ 2 ∧ pK X = u ^ 2 * lx (u ^ 2) X / m0 μ u ∧ ∀ y, vK y < u ^ 2 → pK y = u ^ 2 * lx (u ^ 2) y / m0 μ u → y = X) ∧
    (StrictMonoOn (kx (m0 μ u) (u ^ 2)) (Iic X) ∧ StrictAntiOn (kx (m0 μ u) (u ^ 2)) {y | X ≤ y ∧ vK y < u ^ 2} ∧ ∀ y, vK y < u ^ 2 → y ≠ X → kx (m0 μ u) (u ^ 2) y < kx (m0 μ u) (u ^ 2) X) ∧
    kmax (locf μ) (pg μ u) u = max 0 (kx (m0 μ u) (u ^ 2) X) ∧
    (∀ κ, 0 ≤ κ → κ < kmax (locf μ) (pg μ u) u → ∃! x, x < X ∧ kx (m0 μ u) (u ^ 2) x = κ) ∧
    (∀ κ x, 0 ≤ κ → x < X → kx (m0 μ u) (u ^ 2) x = κ → ellE (tst (nuf (locf μ) (pg μ u)) (u ^ 2) κ) = lx (u ^ 2) x ∧ bopt (locf μ) (pg μ u) (u ^ 2) κ = pP (-(μ ^ 2 * lx (u ^ 2) x / m0 μ u))) ∧
    (0 < kmax (locf μ) (pg μ u) u → ∃ T, 0 < T ∧ (∀ t, Dk (nuf (locf μ) (pg μ u)) (kmax (locf μ) (pg μ u) u) t ≤ ENNReal.ofReal (u ^ 2) ↔ t = T) ∧ ell T = lx (u ^ 2) X ∧
      Rtt (locf μ) (pg μ u) T = pP (-(μ ^ 2 * lx (u ^ 2) X / m0 μ u))) := by
  have r0 : 0 < u ^ 2 := by positivity
  have mp := m0_pos hμ u
  obtain ⟨X, hX, hp⟩ := peak mp r0
  have h := locf_sc hμ hu
  have ha := locf_f hμ hu
  have K := crv_kst h ha mp r0 hX hp
  have ek : kmax (locf μ) (pg μ u) u = max 0 (kx (m0 μ u) (u ^ 2) X) := by rw [kmax, show zfl dU (U1 (locf μ)) (pg μ u) = _ from locf_nu hμ hu, K]
  obtain ⟨s1, s2⟩ := peak_sign mp r0 hX hp
  obtain ⟨m1, m2⟩ := kx_mono mp r0 hX hp
  refine ⟨X, ⟨hX, by rw [← hp]; field_simp, fun y hy e => ?_⟩, ⟨m1, m2, fun y hy ne => kx_max mp r0 hX hp hy ne⟩, ek, fun κ h0 h1 => ?_, fun κ x h0 hx e => ?_, fun hk => ?_⟩
  · have e : m0 μ u * pK y = u ^ 2 * lx (u ^ 2) y := by rw [e]; field_simp
    rcases lt_trichotomy y X with g | g | g
    · exact absurd e (s1 y g).ne
    · exact g
    · exact absurd e (s2 y g hy).ne'
  · rw [ek] at h1
    exact kx_inv mp r0 hX hp ((lt_max_iff.mp h1).resolve_left (not_lt.mpr h0))
  · have T : ellE (tst (nuf (locf μ) (pg μ u)) (u ^ 2) κ) = lx (u ^ 2) x := by rw [locf_nu hμ hu]; exact crv_tst h ha mp r0 hX hp h0 hx e
    refine ⟨T, ?_⟩
    rw [bopt, show zfl dU (U1 (locf μ)) (pg μ u) = nuf (locf μ) (pg μ u) from rfl, T]
    exact locf_err hμ u (lx_nn _ _) (lx_lt r0 _).le
  · have kp : 0 < kx (m0 μ u) (u ^ 2) X := by rw [ek] at hk; exact (lt_max_iff.mp hk).resolve_left (lt_irrefl _)
    have ek' : kmax (locf μ) (pg μ u) u = kx (m0 μ u) (u ^ 2) X := by rw [ek, max_eq_right kp.le]
    obtain ⟨t, t0, t1⟩ := lx_t r0 hX
    have D := crv_mem h ha r0 hX kp.le t1
    obtain ⟨T, hT⟩ := h.tst_star r0 (by rw [K]; exact lt_max_of_lt_right kp)
    have K' : kst (gnu (m0 μ u) (√(pg μ u) * μ)) (u ^ 2) = kx (m0 μ u) (u ^ 2) X := by rw [K, max_eq_right kp.le]
    have uq := hT.uniq
    have eq := hT.eq
    rw [K'] at uq eq
    obtain rfl := uq t D
    refine ⟨t, t0, fun s => ?_, t1, ?_⟩
    · rw [ek', locf_nu hμ hu]
      exact ⟨uq s, fun e => by rw [e]; exact D⟩
    · rw [Rtt, t1]; exact locf_err hμ u (lx_nn _ _) (lx_lt r0 _).le
end Full

#print axioms Full.gaussian_classes
#print axioms Full.normal_functions
#print axioms Full.normal_integral
