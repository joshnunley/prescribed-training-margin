import Full.Fc3
/-! **The mixture fit**: conditional gradient steps on a grid of means, with inner products given by evaluations of a normal density. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {m n N : ℕ} {q x : ℝ}

/-- The first index with the smallest value. -/
def amn (G : Fin (N + 1) → ℝ) : Fin (N + 1) := (Finset.univ.filter fun k => ∀ l, G k ≤ G l).min' (by
  obtain ⟨k, -, h⟩ := Finset.exists_min_image Finset.univ G ⟨0, Finset.mem_univ _⟩
  exact ⟨k, by simpa using fun l => h l (Finset.mem_univ l)⟩)

theorem amn_spec (G : Fin (N + 1) → ℝ) (l : Fin (N + 1)) : G (amn G) ≤ G l :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun k => ∀ l, G k ≤ G l) _)).2 l

theorem amn_iff (G : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : amn G = k ↔ (∀ l, G k ≤ G l) ∧ ∀ k', (∀ l, G k' ≤ G l) → k ≤ k' := by
  constructor
  · rintro rfl
    exact ⟨amn_spec G, fun k' h => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) (h2 _ (amn_spec G))

theorem amn_meas : Measurable (amn (N := N)) := by
  refine measurable_to_countable' fun k => ?_
  have e : amn (N := N) ⁻¹' {k} = {G | (∀ l, G k ≤ G l) ∧ ∀ k', (∀ l, G k' ≤ G l) → k ≤ k'} := by ext G; exact amn_iff G k
  rw [e]
  have h (k : Fin (N + 1)) : MeasurableSet {G : Fin (N + 1) → ℝ | ∀ l, G k ≤ G l} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun l => measurableSet_le (measurable_pi_apply k) (measurable_pi_apply l)
  refine (h k).inter ?_
  change MeasurableSet {G : Fin (N + 1) → ℝ | ∀ k', (∀ l, G k' ≤ G l) → k ≤ k'}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k' => ?_
  by_cases c : k ≤ k'
  · simp [c]
  · simp only [c, imp_false]; exact (h k').compl

/-- The grid of means `j / m` for `|j| ≤ m²`. -/
def gpt (m : ℕ) (k : Fin (2 * m ^ 2 + 1)) : ℝ := ((k:ℝ) - (m:ℝ) ^ 2) / m

/-- Half the derivative of the squared distance in the direction of component `k`. -/
def grd (m : ℕ) (q : ℝ) (y : Fin n → ℝ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (k : Fin (2 * m ^ 2 + 1)) : ℝ :=
  ∑ l, w l * kgu (2 * q + 2) (gpt m l - gpt m k) - (∑ i, kgu (q + 2) (y i - gpt m k)) / n

/-- **The fitted weights** after `j` conditional gradient steps, started at the component with mean zero. -/
def fww (m : ℕ) (q : ℝ) (y : Fin n → ℝ) : ℕ → Fin (2 * m ^ 2 + 1) → ℝ
  | 0 => fun k => if k = ⟨m ^ 2, by omega⟩ then 1 else 0
  | j + 1 => fun k => (1 - 2 / ((j:ℝ) + 2)) * fww m q y j k + 2 / ((j:ℝ) + 2) * if k = amn (grd m q y (fww m q y j)) then 1 else 0

theorem fww_wts (m : ℕ) (q : ℝ) (y : Fin n → ℝ) (j : ℕ) : (∀ k, 0 ≤ fww m q y j k) ∧ ∑ k, fww m q y j k = 1 := by
  induction j with
  | zero =>
    refine ⟨fun k => ?_, ?_⟩
    · unfold fww; split_ifs <;> norm_num
    · unfold fww; rw [Finset.sum_ite_eq']; simp
  | succ j ih =>
    have p : (0:ℝ) ≤ 2 / ((j:ℝ) + 2) := by positivity
    have p' : 2 / ((j:ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    refine ⟨fun k => ?_, ?_⟩
    · unfold fww
      refine add_nonneg (mul_nonneg (sub_nonneg.mpr p') (ih.1 k)) (mul_nonneg p ?_)
      split_ifs <;> norm_num
    · unfold fww
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih.2, Finset.sum_ite_eq']
      simp

/-- A finite mixture of the means in the grid. -/
def mixw (m : ℕ) (w : Fin (2 * m ^ 2 + 1) → ℝ) : Measure ℝ := ∑ k, ENNReal.ofReal (w k) • Measure.dirac (gpt m k)

variable {w : Fin (2 * m ^ 2 + 1) → ℝ}

theorem mixw_prob (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) : IsProbabilityMeasure (mixw m w) := by
  constructor
  rw [mixw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => w0 k, w1, ENNReal.ofReal_one]

theorem mixw_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (w0 : ∀ k, 0 ≤ w k) (F : ℝ → E) : ∫ a, F a ∂(mixw m w) = ∑ k, w k • F (gpt m k) := by
  have i (k : Fin (2 * m ^ 2 + 1)) : Integrable F (ENNReal.ofReal (w k) • Measure.dirac (gpt m k)) := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [mixw, integral_finsetSum_measure fun k _ => i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (w0 k)]

/-- One component. -/
def ptf (q a t : ℝ) : ℂ := gwt q t • eit a t
/-- The transform of the empirical law. -/
def emt (y : Fin n → ℝ) (t : ℝ) : ℂ := ∑ i, (n:ℝ)⁻¹ • ptf 0 (y i) t

theorem gwt_le (hq : 0 ≤ q) (t : ℝ) : gwt q t ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hq (sq_nonneg t); linarith)
theorem ptf_norm (hq : 0 ≤ q) (a t : ℝ) : ‖ptf q a t‖ ≤ 1 := by
  rw [ptf, norm_smul, eit_norm, mul_one, Real.norm_of_nonneg (gwt_pos _ _).le]; exact gwt_le hq t
theorem ptf_meas (q a : ℝ) : Measurable (ptf q a) := by
  have h : Continuous (eit a) := eit_cont.comp (by fun_prop : Continuous fun t : ℝ => (a, t))
  exact ((gwt_cont q).smul h).measurable
theorem ptf_L2 (hq : 0 ≤ q) (a : ℝ) : MemLp (ptf q a) 2 muh := MemLp.of_bound (ptf_meas q a).aestronglyMeasurable 1 (Eventually.of_forall (ptf_norm hq a))

theorem ptf_inner {v v' : ℝ} (hv : 0 ≤ v) (hv' : 0 ≤ v') (a b : ℝ) : ⟪Lf (ptf v a), Lf (ptf v' b)⟫ = kgu (v + v' + 2) (a - b) :=
  (Lf_inner (ptf_L2 hv a) (ptf_L2 hv' b)).trans (dph_inner hv hv')

theorem ptf_le (hq : 0 ≤ q) (a : ℝ) : ‖Lf (ptf q a)‖ ≤ 1 := by
  have h : ‖Lf (ptf q a)‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, ptf_inner hq hq, sub_self, kgu, gex]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith))
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h

theorem mixw_mft (w0 : ∀ k, 0 ≤ w k) (q : ℝ) : mft (mixw m w) q = fun t => ∑ k, w k • ptf q (gpt m k) t := funext fun t => by
  rw [mft_eq, mixw_int w0, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem emt_L2 (y : Fin n → ℝ) : MemLp (emt y) 2 muh := by
  have h (i : Fin n) : MemLp (fun t => (n:ℝ)⁻¹ • ptf 0 (y i) t) 2 muh := (ptf_L2 le_rfl (y i)).const_smul (n:ℝ)⁻¹
  exact memLp_finsetSum _ fun i _ => h i

theorem grd_eq (hq : 0 ≤ q) (y : Fin n → ℝ) (w : Fin (2 * m ^ 2 + 1) → ℝ) (k : Fin (2 * m ^ 2 + 1)) : grd m q y w k = ⟪∑ l, w l • Lf (ptf q (gpt m l)) - Lf (emt y), Lf (ptf q (gpt m k))⟫ := by
  have e : Lf (emt y) = ∑ i, (n:ℝ)⁻¹ • Lf (ptf 0 (y i)) := Lf_sum _ (fun _ => (n:ℝ)⁻¹) fun i => ptf_L2 le_rfl (y i)
  rw [inner_sub_left, e, sum_inner, sum_inner, grd]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, ptf_inner hq hq, two_mul]
  · rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, ptf_inner le_rfl hq, zero_add]

/-- **Guarantee of the fit**: the squared distance to the empirical law is within `16 / (J + 2)` of the smallest over mixtures of the grid. -/
theorem fww_fit (hq : 0 ≤ q) (y : Fin n → ℝ) (w0 : ∀ k, 0 ≤ w k) (w1 : ∑ k, w k = 1) (j : ℕ) :
    ‖Lf (mft (mixw m (fww m q y (j + 1))) q) - Lf (emt y)‖ ^ 2 ≤ ‖Lf (mft (mixw m w) q) - Lf (emt y)‖ ^ 2 + 16 / ((j:ℝ) + 3) := by
  have c {w : Fin (2 * m ^ 2 + 1) → ℝ} (w0 : ∀ k, 0 ≤ w k) : Lf (mft (mixw m w) q) = ∑ k, w k • Lf (ptf q (gpt m k)) := by
    rw [mixw_mft w0]; exact Lf_sum _ _ fun k => ptf_L2 hq _
  rw [c (fww_wts m q y (j + 1)).1, c w0]
  have sg (k0 : Fin (2 * m ^ 2 + 1)) : ∑ k, (if k = k0 then (1:ℝ) else 0) • Lf (ptf q (gpt m k)) = Lf (ptf q (gpt m k0)) := by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine fw_gap (x := fun j => ∑ k, fww m q y j k • Lf (ptf q (gpt m k))) (κ := fun j => amn (grd m q y (fww m q y j))) (fun k => ptf_le hq _) ?_ (fun j => ?_) (fun j k => ?_) w0 w1 j
  · simp only [fww]; rw [sg]; exact ptf_le hq _
  · rw [Finset.smul_sum, ← sg (amn _), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]; rfl
  · rw [← grd_eq hq, ← grd_eq hq]; exact amn_spec _ _
end Full
