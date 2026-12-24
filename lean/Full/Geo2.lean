import Full.Geo1
/-! **The scalar cost `D_κ(t)`**: mixtures, large `t`, the largest margin and the best alignment. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Cost
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ κ' t t' v r : ℝ}

/-- `l(t) = t / √(1 + t²)`. -/
def ell (t : ℝ) : ℝ := t / √(1 + t ^ 2)
/-- `l` on the extended line, with `l(±∞) = ±1`. -/
def ellE (x : EReal) : ℝ := if x = ⊤ then 1 else if x = ⊥ then -1 else ell x.toReal

theorem s_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
theorem s_sq (t : ℝ) : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
theorem ell_sq (t : ℝ) : 1 - ell t ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 := by
  have := s_sq t
  have := (s_pos t).ne'
  unfold ell; field_simp; linarith
theorem ell_lt (t : ℝ) : ell t < 1 := by
  rw [ell, div_lt_one (s_pos t)]
  refine Real.lt_sqrt_of_sq_lt (by linarith)
theorem ell_neg (t : ℝ) : ell (-t) = -ell t := by unfold ell; rw [neg_sq, neg_div]
theorem ell_gt (t : ℝ) : -1 < ell t := by have := ell_lt (-t); rw [ell_neg] at this; linarith
theorem ell_cont : Continuous ell := by
  unfold ell
  exact continuous_id.div (by fun_prop) fun t => (s_pos t).ne'
/-- Inverse of `l`. -/
theorem ell_inv {c : ℝ} (h0 : -1 < c) (h1 : c < 1) : ell (c / √(1 - c ^ 2)) = c := by
  have p : 0 < 1 - c ^ 2 := by nlinarith
  have q := Real.sqrt_pos.mpr p
  have sq := Real.sq_sqrt p.le
  have e : √(1 + (c / √(1 - c ^ 2)) ^ 2) = (√(1 - c ^ 2))⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr q.le)]
    congr 1
    rw [div_pow, inv_pow, sq]; field_simp; ring
  rw [ell, e]; field_simp
theorem ell_mono : StrictMono ell := by
  have e : ell = fun t => Real.sin (Real.arctan t) := funext fun t => (Real.sin_arctan t).symm
  rw [e]
  exact fun a b hab => Real.strictMonoOn_sin ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩ ⟨(Real.neg_pi_div_two_lt_arctan b).le, (Real.arctan_lt_pi_div_two b).le⟩ (Real.arctan_strictMono hab)

namespace Sc
variable (h : Sc ν)
include h

/-- Mixtures of a point of cost at most `v` and a strictly better point with a larger margin. -/
theorem mix (hκ : 0 ≤ κ) (hκ' : κ < κ') (hv : 0 < v) (hD : Dk ν κ t ≤ ENNReal.ofReal v) (hD' : Dk ν κ' t' < ENNReal.ofReal v) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ∃ κ'' > κ, Dk ν κ'' ((1 - α) * t + α * t') < ENNReal.ofReal v ∧ κ'' * √(1 + ((1 - α) * t + α * t') ^ 2) * (∫ q, q.2 ∂ν) < ((1 - α) * t + α * t') * ∫ q, q.2 * q.1 ∂ν := by
  set T := (1 - α) * t + α * t' with hT
  have := s_pos t; have := s_pos t'; have pT := s_pos T
  have cvx : √(1 + T ^ 2) ≤ (1 - α) * √(1 + t ^ 2) + α * √(1 + t' ^ 2) := by
    have a1 := s_sq t; have a2 := s_sq t'
    have cs : 1 + t * t' ≤ √(1 + t ^ 2) * √(1 + t' ^ 2) := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity)); rw [mul_pow, a1, a2]; nlinarith [sq_nonneg (t - t')]
    refine Real.sqrt_le_iff.mpr ⟨by have : 0 ≤ 1 - α := by linarith
                                    positivity, ?_⟩
    have b := mul_le_mul_of_nonneg_left cs (mul_nonneg h0.le (sub_nonneg.mpr h1))
    have e : ((1 - α) * √(1 + t ^ 2) + α * √(1 + t' ^ 2)) ^ 2 = (1 - α) ^ 2 * (1 + t ^ 2) + α ^ 2 * (1 + t' ^ 2) + 2 * (α * (1 - α) * (√(1 + t ^ 2) * √(1 + t' ^ 2))) := by
      linear_combination (1 - α) ^ 2 * a1 + α ^ 2 * a2
    rw [e, hT]; linarith
  obtain ⟨D', d', hD'⟩ := cost_lt.mp hD'
  rw [ENNReal.ofReal_lt_ofReal_iff hv] at hD'
  set v' := ∫ ω, D' ω ^ 2 ∂(ν.prod g1)
  have : Dk ν κ t < ENNReal.ofReal (v + α * (v - v') / 2) := hD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith))
  obtain ⟨D, d, hD⟩ := cost_lt.mp this
  rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)] at hD
  -- the larger margin
  set δ := α * (κ' - κ) * √(1 + t' ^ 2) / √(1 + T ^ 2) with hδ
  have δ0 : 0 < δ := by have := sub_pos.mpr hκ'; positivity
  have eδ : δ * √(1 + T ^ 2) = α * (κ' - κ) * √(1 + t' ^ 2) := div_mul_cancel₀ _ pT.ne'
  have hh (ω : (ℝ × ℝ) × ℝ) : hur (κ + δ) T ω ≤ (1 - α) * hur κ t ω + α * hur κ' t' ω := by
    unfold hur
    have := mul_le_mul_of_nonneg_left cvx hκ
    have e : (κ + δ) * √(1 + T ^ 2) = κ * √(1 + T ^ 2) + α * (κ' - κ) * √(1 + t' ^ 2) := by rw [add_mul, eδ]
    rw [e, hT]; nlinarith
  obtain ⟨m1, m2⟩ := allowed_mix h.fml d d' h0.le h1 (Eventually.of_forall hh)
  have fin : Dk ν (κ + δ) T ≤ ENNReal.ofReal v := by
    refine (cost_le_of m1).trans (ENNReal.ofReal_le_ofReal (m2.trans ?_))
    have x1 := mul_le_mul_of_nonneg_left hD.le (sub_nonneg.mpr h1)
    have x2 := mul_nonneg h0.le (mul_nonneg h0.le (sub_nonneg.mpr hD'.le))
    have x3 := mul_nonneg h0.le (sub_nonneg.mpr hD'.le)
    linarith
  exact ⟨κ + δ / 2, by linarith, h.strict hv (by linarith) fin⟩

/-- If `ζ ≥ κ` almost surely, larger values of `t` are cheaper. -/
theorem anti (hκ : 0 ≤ κ) (hz : ∀ᵐ q ∂ν, κ ≤ q.1) (htt : t ≤ t') : Dk ν κ t' ≤ Dk ν κ t := by
  refine cost_mono ?_
  filter_upwards [h.fst_mp.quasiMeasurePreserving.ae hz] with ω hω
  have lip : √(1 + t' ^ 2) ≤ √(1 + t ^ 2) + (t' - t) := by
    refine Real.sqrt_le_iff.mpr ⟨by have := s_pos t; linarith, ?_⟩
    have a := s_sq t
    have b : t ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr htt) (sub_nonneg.mpr b)]
  unfold hur
  nlinarith [mul_le_mul_of_nonneg_left lip hκ, mul_nonneg (sub_nonneg.mpr htt) (sub_nonneg.mpr hω)]

/-- If `ζ > 0` almost surely, the cost at margin zero tends to zero as `t → ∞`. -/
theorem zero_lim (hz : ∀ᵐ q ∂ν, 0 < q.1) (hv : 0 < v) : ∃ t : ℝ, Dk ν 0 t < ENNReal.ofReal v := by
  have := h.p2
  set δ := √v / 4 with hδ
  have δ0 : 0 < δ := by have := Real.sqrt_pos.mpr hv; positivity
  have δv : 16 * δ ^ 2 = v := by rw [hδ, div_pow, Real.sq_sqrt hv.le]; ring
  let M : ℕ → (ℝ × ℝ) × ℝ → ℝ := fun k ω => max (-(k:ℝ) * ω.1.1 - ω.2) (-δ)
  have mM (k : ℕ) : MemLp (M k) 2 (ν.prod g1) := ((h.zml.const_mul (-(k:ℝ))).sub h.nml).sup (memLp_const _)
  have z1 := h.fst_mp.quasiMeasurePreserving.ae hz
  have bd (k : ℕ) : ∀ᵐ ω ∂(ν.prod g1), |M k ω| ≤ |ω.2| + δ := by
    filter_upwards [z1] with ω hω
    have : 0 ≤ (k:ℝ) * ω.1.1 := mul_nonneg (Nat.cast_nonneg k) hω.le
    refine abs_le.mpr ⟨?_, max_le ?_ ?_⟩
    · exact le_trans (by linarith [abs_nonneg ω.2]) (le_max_right _ _)
    · linarith [neg_abs_le ω.2]
    · linarith [abs_nonneg ω.2]
  have pt : ∀ᵐ ω ∂(ν.prod g1), Tendsto (fun k => M k ω) atTop (𝓝 (-δ)) := by
    filter_upwards [z1] with ω hω
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge ((|ω.2| + δ) / ω.1.1)
    filter_upwards [eventually_ge_atTop m] with k hk
    have : (|ω.2| + δ) / ω.1.1 ≤ k := hm.trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hω] at this
    exact (max_eq_right (by linarith [neg_abs_le ω.2])).symm
  have nb : MemLp (fun ω : (ℝ × ℝ) × ℝ => |ω.2| + δ) 2 (ν.prod g1) := h.nml.abs.add (memLp_const _)
  have l1 : Tendsto (fun k => ∫ ω, Fo ω * M k ω ∂(ν.prod g1)) atTop (𝓝 (∫ ω, Fo ω * -δ ∂(ν.prod g1))) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |Fo ω| * (|ω.2| + δ)) (fun k => (ml_mul h.fml (mM k)).aestronglyMeasurable) (ml_mul h.fml.abs nb) (fun k => ?_) ?_
    · filter_upwards [bd k] with ω hω
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    · filter_upwards [pt] with ω hω; exact hω.const_mul _
  have l2 : Tendsto (fun k => ∫ ω, M k ω ^ 2 ∂(ν.prod g1)) atTop (𝓝 (∫ _, (-δ) ^ 2 ∂(ν.prod g1))) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => (|ω.2| + δ) ^ 2) (fun k => (ml_sq (mM k)).aestronglyMeasurable) (ml_sq nb) (fun k => ?_) ?_
    · filter_upwards [bd k] with ω hω
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · filter_upwards [pt] with ω hω; exact hω.pow _
  have e1 : ∫ ω, Fo ω ∂(ν.prod g1) = ∫ q, q.2 ∂ν := by
    conv_rhs => rw [← h.fst_mp.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
    rfl
  have fm := h.fm
  set a := ∫ q, q.2 ∂ν
  rw [integral_mul_const, e1] at l1
  rw [integral_const, probReal_univ, one_smul] at l2
  let c : ℕ → ℝ := fun k => -(∫ ω, Fo ω * M k ω ∂(ν.prod g1)) / a
  have l3 : Tendsto c atTop (𝓝 δ) := by
    have := l1.neg.div_const a
    rwa [show -(a * -δ) / a = δ by field_simp] at this
  obtain ⟨k, k1, k2, k3⟩ := ((l2.eventually (gt_mem_nhds (show (-δ) ^ 2 < 2 * δ ^ 2 by nlinarith [pow_pos δ0 2]))).and ((l3.eventually (lt_mem_nhds δ0)).and (l3.eventually (gt_mem_nhds (show δ < 2 * δ by linarith))))).exists
  have al : Allowed (ν.prod g1) Fo (hur 0 k) fun ω => M k ω + c k := by
    refine ⟨(mM k).add (memLp_const _), Eventually.of_forall fun ω => ?_, ?_⟩
    · have : -(k:ℝ) * ω.1.1 - ω.2 ≤ M k ω := le_max_left _ _
      simp only [hur]; linarith
    · simp only [mul_add]
      rw [integral_add (ml_mul h.fml (mM k)) ((h.fml.integrable (by norm_num)).mul_const _), integral_mul_const, e1]
      simp only [c]; field_simp; ring
  refine ⟨k, (cost_le_of al).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hv).mpr ?_)⟩
  have i := ml_sq (mM k)
  calc ∫ ω, (M k ω + c k) ^ 2 ∂(ν.prod g1) ≤ ∫ ω, (2 * M k ω ^ 2 + 2 * c k ^ 2) ∂(ν.prod g1) :=
        integral_mono (ml_sq al.square) ((i.const_mul 2).add (integrable_const _)) fun ω => by simp only; nlinarith [sq_nonneg (M k ω - c k)]
    _ = 2 * (∫ ω, M k ω ^ 2 ∂(ν.prod g1)) + 2 * c k ^ 2 := by rw [integral_add (i.const_mul 2) (integrable_const _), integral_const_mul]; simp
    _ < v := by rw [← δv]; nlinarith
end Sc
end Full
