import Full.Nm3
/-! **The scalar cost for a constant score**, and the optimal curve for two Gaussian classes. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open TrainingMargin.Cost
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {μ u p r x y z m a0 κ t T v l : ℝ} {ν : Measure (ℝ × ℝ)}

/-- `z = -K(-x)` has a solution for every `z < 0`. -/
theorem nK_ex (hz : z < 0) : ∃ x, -pK (-x) = z := by
  have c : Continuous fun x => -pK (-x) := by have := pK_cont; fun_prop
  obtain ⟨a, ha⟩ : ∃ a, z < -pK (-a) := by
    obtain ⟨y, hy⟩ := (K_lim.eventually (gt_mem_nhds (neg_pos.mpr hz))).exists
    exact ⟨y, by linarith⟩
  refine mem_range_of_exists_le_of_exists_ge c ⟨z, ?_⟩ ⟨a, ha.le⟩
  have := pK_sub z; have := pK_nn z; linarith

theorem nK_mono : StrictMono fun x => -pK (-x) := fun _ _ h => neg_lt_neg (pK_mono (neg_lt_neg h))

/-- `E (y - N)₊² - (y - z)²` is largest at the point with `x - K(x) = z`. -/
theorem V_max (hz : -pK (-x) = z) (y : ℝ) : pV y - (y - z) ^ 2 ≤ vK x := by
  have D (y : ℝ) : HasDerivAt (fun y => pV y - (y - z) ^ 2) (2 * (pK (-y) - pK (-x))) y := by
    have := (pV_der y).fun_sub (((hasDerivAt_id y).sub_const z).fun_pow 2)
    convert! this using 1
    have := pK_sub y
    simp only [id]; push_cast; rw [← hz]; linear_combination (-2) * this
  have e : pV x - (x - z) ^ 2 = vK x := by
    have := pK_sub x
    unfold vK; rw [← hz, show x - -pK (-x) = pK x by linarith]
  have cc : Continuous fun y => pV y - (y - z) ^ 2 := by have := pV_cont; fun_prop
  rw [← e]
  rcases le_total y x with h | h
  · refine monotoneOn_of_deriv_nonneg (convex_Iic x) cc.continuousOn (fun y _ => (D y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
    rw [interior_Iic] at hy
    rw [(D y).deriv]; linarith [pK_mono (neg_lt_neg hy)]
  · refine antitoneOn_of_deriv_nonpos (convex_Ici x) cc.continuousOn (fun y _ => (D y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    rw [interior_Ici] at hy
    rw [(D y).deriv]; linarith [pK_mono (neg_lt_neg hy)]

/-- Law of a constant score. -/
def gnu (m a0 : ℝ) : Measure (ℝ × ℝ) := g1.map fun x => (x + m, a0)

theorem gnu_int {φ : ℝ × ℝ → ℝ} (mφ : Measurable φ) : ∫ q, φ q ∂(gnu m a0) = ∫ x, φ (x + m, a0) ∂g1 :=
  integral_map (by fun_prop) mφ.aestronglyMeasurable

/-- The dual value for a constant score. -/
theorem gnu_J (m a0 κ t l : ℝ) : Jv (gnu m a0) ((κ * √(1 + t ^ 2), t), l) = (1 + t ^ 2) * pV (κ - m * ell t - l * a0 / √(1 + t ^ 2)) := by
  have sp := s_pos t
  have ss := s_sq t
  set s := √(1 + t ^ 2) with hs
  set y := κ - m * ell t - l * a0 / s with hy
  have b : s * ell t = t := by rw [hs]; unfold ell; field_simp
  have ey : κ * s - t * m - l * a0 = s * y := by rw [hy]; field_simp; linear_combination m * b
  rw [Jv, gnu_int (φ := fun q => pV (Lq q ((κ * s, t), l))) (pV_cont.measurable.comp (by simp only [Lq_ap]; fun_prop))]
  have e (x : ℝ) : Lq (x + m, a0) ((κ * s, t), l) = s * y - t * x := by rw [Lq_ap, ← ey]; ring
  simp only [e]
  have m0 : MemLp (fun _ : ℝ × ℝ => s * y) 2 (g1.prod g1) := memLp_const _
  have m1 : MemLp (fun q : ℝ × ℝ => t * q.1) 2 (g1.prod g1) := (g1_ml2.comp_fst g1).const_mul t
  have m2 : MemLp (fun q : ℝ × ℝ => q.2) 2 (g1.prod g1) := g1_ml2.comp_snd g1
  have m3 : MemLp (fun q : ℝ × ℝ => max 0 (s * y - t * q.1 - q.2)) 2 (g1.prod g1) := (MemLp.zero (ε := ℝ)).sup ((m0.sub m1).sub m2)
  have a1 : ∫ q : ℝ × ℝ, max 0 (s * y - t * q.1 - q.2) ^ 2 ∂(g1.prod g1) = ∫ x, pV (s * y - t * x) ∂g1 := integral_prod _ (ml_sq m3)
  have a2 : (g1.prod g1).map (fun q => t * q.1 + 1 * q.2) = g1.map fun x => s * x := by
    rw [g1_add, show t ^ 2 + 1 ^ 2 = 1 + t ^ 2 by ring]
  have mm : Measurable fun x : ℝ => max 0 (s * y - x) ^ 2 := by fun_prop
  have a3 := integral_map (μ := g1.prod g1) (φ := fun q : ℝ × ℝ => t * q.1 + 1 * q.2) (by fun_prop) mm.aestronglyMeasurable
  have a4 := integral_map (μ := g1) (φ := fun x : ℝ => s * x) (by fun_prop) mm.aestronglyMeasurable
  rw [a2, a4] at a3
  rw [← a1, pV, ← ss, ← integral_const_mul]
  have e1 (x : ℝ) : max 0 (s * y - s * x) ^ 2 = s ^ 2 * max 0 (y - x) ^ 2 := by
    rw [← mul_sub, ← mul_zero s, ← mul_max_of_nonneg _ _ sp.le, mul_zero, mul_pow]
  have e2 (q : ℝ × ℝ) : max 0 (s * y - (t * q.1 + 1 * q.2)) ^ 2 = max 0 (s * y - t * q.1 - q.2) ^ 2 := by congr 2; ring
  simp only [e1, e2] at a3
  exact a3.symm

theorem gnu_af (m a0 : ℝ) : af (gnu m a0) = a0 ^ 2 := by
  rw [af, gnu_int (by fun_prop)]; simp

/-- **The scalar cost for a constant score** is `(1 + t²) V(x)` with `x - K(x) = κ - m l(t)`. -/
theorem gnu_cost (h : Sc (gnu m a0)) (ha : 0 < a0) (hz : -pK (-x) = κ - m * ell t) (hv : 0 ≤ v) : Dk (gnu m a0) κ t ≤ ENNReal.ofReal v ↔ (1 + t ^ 2) * vK x ≤ v := by
  have sp := s_pos t
  have ss := s_sq t
  have e (l : ℝ) : dualValue ((gnu m a0).prod g1) (hur κ t) Fo l = (1 + t ^ 2) * (pV (κ - m * ell t - l * a0 / √(1 + t ^ 2)) - (κ - m * ell t - l * a0 / √(1 + t ^ 2) - (κ - m * ell t)) ^ 2) := by
    rw [h.dual_eq, gnu_J, gnu_af, mul_sub]
    congr 1
    rw [show κ - m * ell t - l * a0 / √(1 + t ^ 2) - (κ - m * ell t) = -(l * a0 / √(1 + t ^ 2)) by ring, neg_sq, div_pow, ss]
    field_simp
  rw [h.Dk_le hv]
  constructor
  · intro hh
    have a := hh (-(pK x * √(1 + t ^ 2) / a0))
    rw [e] at a
    have b : -(pK x * √(1 + t ^ 2) / a0) * a0 / √(1 + t ^ 2) = -pK x := by field_simp
    have c := pK_sub x
    rw [b, ← hz, show -pK (-x) - -pK x = x by linarith, show x - -pK (-x) = pK x by linarith] at a
    exact a
  · intro hh l
    rw [e]
    exact (mul_le_mul_of_nonneg_left (V_max hz _) (by positivity)).trans hh

theorem ell_one (t : ℝ) : (1 + t ^ 2) * (1 - ell t ^ 2) = 1 := by rw [ell_sq, inv_pow, s_sq]; exact mul_inv_cancel₀ (by positivity)

/-- Feasibility in terms of the curve. -/
theorem gnu_feas (h : Sc (gnu m a0)) (hκ : 0 ≤ κ) (ha : 0 < a0) (hr : 0 < r) (hz : -pK (-x) = κ - m * ell t) (ht : 0 ≤ ell t) : Dk (gnu m a0) κ t ≤ ENNReal.ofReal r ↔ vK x < r ∧ ell t ≤ lx r x := by
  rw [gnu_cost h ha hz hr.le]
  have o := ell_one t
  have p0 : 0 < 1 + t ^ 2 := by positivity
  have k : (1 + t ^ 2) * vK x ≤ r ↔ ell t ^ 2 ≤ 1 - vK x / r := by
    rw [le_sub_comm, div_le_iff₀ hr]
    constructor
    · intro h1
      refine le_of_mul_le_mul_left ?_ p0
      calc _ ≤ r := h1
        _ = _ := by linear_combination (-r) * o
    · intro h1
      calc _ ≤ (1 + t ^ 2) * ((1 - ell t ^ 2) * r) := mul_le_mul_of_nonneg_left h1 p0.le
        _ = _ := by linear_combination r * o
  rw [k]
  constructor
  · intro h1
    have h2 : vK x < r := by
      by_contra h3
      have h4 : 1 ≤ vK x / r := (one_le_div hr).mpr (not_lt.mp h3)
      have h5 : ell t ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have h6 : ell t = 0 := pow_eq_zero_iff two_ne_zero |>.mp h5
      rw [h6, mul_zero, sub_zero] at hz
      linarith [pK_pos (-x)]
    exact ⟨h2, Real.le_sqrt_of_sq_le h1⟩
  · rintro ⟨h1, h2⟩
    rw [← lx_sq hr h1]; exact pow_le_pow_left₀ ht h2 2
end Full
