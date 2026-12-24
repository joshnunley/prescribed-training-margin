import Full.Geo2
/-! **The largest margin `κ_*`, the best alignment `t_κ` and the excluded inner products.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Cost
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ κ' t t' v r c : ℝ}

/-- `κ_* = sup {κ ≥ 0 : inf_t D_κ(t) < u²}`, and `0` if there is no such `κ`. Here `r = u²`. -/
def kst (ν : Measure (ℝ × ℝ)) (r : ℝ) : ℝ := sSup {κ : ℝ | 0 ≤ κ ∧ ⨅ t : ℝ, Dk ν κ t < ENNReal.ofReal r}
/-- `t_κ = sup {t : D_κ(t) ≤ u²}` in the extended line. -/
def tst (ν : Measure (ℝ × ℝ)) (r κ : ℝ) : EReal := ⨆ (t : ℝ) (_ : Dk ν κ t ≤ ENNReal.ofReal r), (t : EReal)

/-- Score deficit of a unit vector with inner product `c` with the axis. -/
def dfc (κ c l : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ := κ - c * ω.1.1 - √(1 - c ^ 2) * ω.2 - l * ω.1.2
/-- Inner products `c` with the axis that are excluded at margin `κ`. -/
def forb (ν : Measure (ℝ × ℝ)) (r κ c : ℝ) : Prop := ∃ l : ℝ, (1 - c ^ 2) * r + l ^ 2 * (∫ q, q.2 ^ 2 ∂ν) < ∫ ω, max 0 (dfc κ c l ω) ^ 2 ∂(ν.prod g1)

theorem ellE_coe (t : ℝ) : ellE t = ell t := by simp [ellE]
theorem ellE_top : ellE ⊤ = 1 := by simp [ellE]

namespace Sc
variable (h : Sc ν)
include h

theorem f_sq : ∫ ω, Fo ω ^ 2 ∂(ν.prod g1) = ∫ q, q.2 ^ 2 ∂ν := by
  conv_rhs => rw [← h.fst_mp.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
  rfl

theorem dml (κ c l : ℝ) : MemLp (dfc κ c l) 2 (ν.prod g1) := by
  have := h.p2
  exact (((memLp_const _).sub (h.zml.const_mul c)).sub (h.nml.const_mul _)).sub (h.fml.const_mul l)
theorem dml' (κ c l : ℝ) : MemLp (fun ω => max 0 (dfc κ c l ω)) 2 (ν.prod g1) := (MemLp.zero (ε := ℝ)).sup (h.dml κ c l)

theorem forb_iff (hr : 0 ≤ r) : forb ν r κ (ell t) ↔ ¬ Dk ν κ t ≤ ENNReal.ofReal r := by
  rw [h.Dk_le hr, not_forall]
  have sp := s_pos t
  have e1 : √(1 - ell t ^ 2) = (√(1 + t ^ 2))⁻¹ := by rw [ell_sq, Real.sqrt_sq (inv_nonneg.mpr sp.le)]
  have e2 (l : ℝ) (ω : (ℝ × ℝ) × ℝ) : max 0 (dfc κ (ell t) (l * (√(1 + t ^ 2))⁻¹) ω) ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 * max 0 (hur κ t ω - l * Fo ω) ^ 2 := by
    rw [← mul_pow, mul_max_of_nonneg _ _ (inv_nonneg.mpr sp.le), mul_zero]
    congr 2
    unfold dfc hur Fo
    rw [e1, ell]; field_simp
  have e3 (l : ℝ) : ((1 - ell t ^ 2) * r + (l * (√(1 + t ^ 2))⁻¹) ^ 2 * (∫ q, q.2 ^ 2 ∂ν) < ∫ ω, max 0 (dfc κ (ell t) (l * (√(1 + t ^ 2))⁻¹) ω) ^ 2 ∂(ν.prod g1)) ↔ ¬ dualValue (ν.prod g1) (hur κ t) Fo l ≤ r := by
    simp only [e2]
    rw [integral_const_mul, ell_sq, mul_pow, dualValue, h.f_sq, not_le]
    have p : 0 < (√(1 + t ^ 2))⁻¹ ^ 2 := by positivity
    rw [show (√(1 + t ^ 2))⁻¹ ^ 2 * r + l ^ 2 * (√(1 + t ^ 2))⁻¹ ^ 2 * (∫ q, q.2 ^ 2 ∂ν) = (√(1 + t ^ 2))⁻¹ ^ 2 * (r + l ^ 2 * ∫ q, q.2 ^ 2 ∂ν) by ring, mul_lt_mul_iff_right₀ p, lt_sub_iff_add_lt]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l * √(1 + t ^ 2), (e3 _).mp ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ sp.ne', mul_one]
  · rintro ⟨l, hl⟩
    exact ⟨_, (e3 l).mpr hl⟩

theorem forb_one (hz : ¬ ∀ᵐ q ∂ν, κ ≤ q.1) : forb ν r κ 1 := by
  refine ⟨0, ?_⟩
  rw [one_pow, sub_self, zero_mul, zero_pow two_ne_zero, zero_mul, add_zero]
  refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (ml_sq (h.dml' κ 1 0))).mpr (pos_iff_ne_zero.mpr fun h0 => hz ?_)
  have a : ∀ᵐ ω ∂(ν.prod g1), κ ≤ ω.1.1 := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    have hω : ¬ κ ≤ ω.1.1 := hω
    have : 0 < dfc κ 1 0 ω := by unfold dfc; simp; linarith
    exact (pow_pos (lt_of_lt_of_le this (le_max_right _ _)) 2).ne'
  rw [← h.fst_mp.map_eq, ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_const measurable_fst)]
  exact a

theorem forb_neg (hκ : 0 ≤ κ) : forb ν r κ (-1) := by
  refine ⟨0, ?_⟩
  rw [neg_one_sq, sub_self, zero_mul, zero_pow two_ne_zero, zero_mul, add_zero]
  refine (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (ml_sq (h.dml' κ (-1) 0))).mpr (pos_iff_ne_zero.mpr fun h0 => ?_)
  have a : ∀ᵐ ω ∂(ν.prod g1), ω.1.1 ≤ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    have hω : ¬ ω.1.1 ≤ 0 := hω
    have : 0 < dfc κ (-1) 0 ω := by unfold dfc; simp; linarith
    exact (pow_pos (lt_of_lt_of_le this (le_max_right _ _)) 2).ne'
  have b : ∀ᵐ q ∂ν, q.1 ≤ 0 := by
    rw [← h.fst_mp.map_eq, ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_fst measurable_const)]
    exact a
  have : ∫ q, q.2 * q.1 ∂ν ≤ 0 := integral_nonpos_of_ae (by filter_upwards [b, h.pos] with q h1 h2; exact mul_nonpos_of_nonneg_of_nonpos h2.le h1)
  exact absurd h.zf (not_lt.mpr this)

theorem dom (κ0 l : ℝ) : Integrable (fun ω : (ℝ × ℝ) × ℝ => (|κ0| + 1 + |ω.1.1| + |ω.2| + |l| * |Fo ω|) ^ 2) (ν.prod g1) := by
  have := h.p2
  have m1 : MemLp (fun ω : (ℝ × ℝ) × ℝ => |κ0| + 1 + |ω.1.1|) 2 (ν.prod g1) := (memLp_const (|κ0| + 1)).add h.zml.abs
  have m2 : MemLp (fun ω : (ℝ × ℝ) × ℝ => |κ0| + 1 + |ω.1.1| + |ω.2|) 2 (ν.prod g1) := m1.add h.nml.abs
  have m3 : MemLp (fun ω : (ℝ × ℝ) × ℝ => |κ0| + 1 + |ω.1.1| + |ω.2| + |l| * |Fo ω|) 2 (ν.prod g1) := m2.add (h.fml.abs.const_mul |l|)
  exact ml_sq m3

theorem dfc_bd {κ0 c l : ℝ} (hκ : κ ≤ |κ0| + 1) (hc : c ∈ Icc (-1:ℝ) 1) (ω : (ℝ × ℝ) × ℝ) : max 0 (dfc κ c l ω) ≤ |κ0| + 1 + |ω.1.1| + |ω.2| + |l| * |Fo ω| := by
  refine max_le (by positivity) ?_
  have a2 : |c * ω.1.1| ≤ |ω.1.1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hc)
  have a3 : |√(1 - c ^ 2) * ω.2| ≤ |ω.2| := by
    rw [abs_mul]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])
  have a4 : |l * Fo ω| = |l| * |Fo ω| := abs_mul _ _
  have b4 := neg_abs_le (l * Fo ω)
  unfold dfc
  have : l * ω.1.2 = l * Fo ω := rfl
  linarith [neg_abs_le (c * ω.1.1), neg_abs_le (√(1 - c ^ 2) * ω.2)]

/-- The excluded pairs form an open set. -/
theorem forb_open {κ0 c0 : ℝ} (hc : c0 ∈ Icc (-1:ℝ) 1) (hf : forb ν r κ0 c0) : ∀ᶠ p in 𝓝[univ ×ˢ Icc (-1:ℝ) 1] (κ0, c0), forb ν r p.1 p.2 := by
  have := h.p2
  obtain ⟨l, hl⟩ := hf
  set S : Set (ℝ × ℝ) := Icc (κ0 - 1) (κ0 + 1) ×ˢ Icc (-1:ℝ) 1 with hS
  have c1 : ContinuousOn (fun p : ℝ × ℝ => ∫ ω, max 0 (dfc p.1 p.2 l ω) ^ 2 ∂(ν.prod g1)) S := by
    refine continuousOn_of_dominated (bound := fun ω => (|κ0| + 1 + |ω.1.1| + |ω.2| + |l| * |Fo ω|) ^ 2) (fun p _ => (ml_sq (h.dml' _ _ _)).aestronglyMeasurable) (fun p hp => Eventually.of_forall fun ω => ?_) ?_ (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_left _ _) (h.dfc_bd (by linarith [hp.1.2, le_abs_self κ0]) hp.2 ω) 2
    · exact h.dom κ0 l
    · refine Continuous.continuousOn ?_
      unfold dfc; fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => (1 - p.2 ^ 2) * r + l ^ 2 * (∫ q, q.2 ^ 2 ∂ν)) S := Continuous.continuousOn (by fun_prop)
  have hp : (κ0, c0) ∈ S := ⟨⟨by linarith, by linarith⟩, hc⟩
  have ev := (c2 _ hp).eventually_lt (c1 _ hp) hl
  have e : 𝓝[univ ×ˢ Icc (-1:ℝ) 1] (κ0, c0) = 𝓝[S] (κ0, c0) := by
    have a : 𝓝[Icc (κ0 - 1) (κ0 + 1)] κ0 = 𝓝 κ0 := nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith) (by linarith))
    rw [nhdsWithin_prod_eq, hS, nhdsWithin_prod_eq, nhdsWithin_univ, a]
  rw [e]
  exact ev.mono fun p hp => ⟨l, hp⟩

/-! ### The two critical values -/

theorem bdd : BddAbove {κ : ℝ | 0 ≤ κ ∧ ⨅ t : ℝ, Dk ν κ t < ENNReal.ofReal r} := by
  refine ⟨(∫ q, q.2 * q.1 ∂ν) / ∫ q, q.2 ∂ν, fun κ ⟨hκ, hi⟩ => ?_⟩
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hi
  rw [le_div_iff₀ h.fm]
  have a := h.need (ht.trans_le le_top)
  have b := s_pos t
  have c : t ≤ √(1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have d := mul_le_mul_of_nonneg_right c h.zf.le
  nlinarith

theorem kst_nn : 0 ≤ kst ν r := Real.sSup_nonneg fun _ hx => hx.1

theorem lt_kst (hκ : 0 ≤ κ) (hk : κ < kst ν r) : ∃ κ' > κ, ∃ t, Dk ν κ' t < ENNReal.ofReal r := by
  have ne : {κ : ℝ | 0 ≤ κ ∧ ⨅ t : ℝ, Dk ν κ t < ENNReal.ofReal r}.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [kst, hn, Real.sSup_empty] at hk; linarith
  obtain ⟨κ', ⟨-, a⟩, b⟩ := exists_lt_of_lt_csSup ne hk
  exact ⟨κ', b, iInf_lt_iff.mp a⟩

theorem gt_kst (hr : 0 < r) (hk : kst ν r < κ) (t : ℝ) : ¬ Dk ν κ t ≤ ENNReal.ofReal r := by
  intro hD
  have a := h.strict hr (show (kst ν r + κ) / 2 < κ by linarith) hD
  have b := h.kst_nn (r := r)
  have := le_csSup h.bdd (show (kst ν r + κ) / 2 ∈ _ from ⟨by linarith, iInf_lt_iff.mpr ⟨t, a.1⟩⟩)
  change (kst ν r + κ) / 2 ≤ kst ν r at this
  linarith

theorem eq_ell (hc : c ∈ Icc (-1:ℝ) 1) : c = -1 ∨ c = 1 ∨ ∃ t, c = ell t := by
  rcases eq_or_lt_of_le hc.1 with a | a
  · exact Or.inl a.symm
  rcases eq_or_lt_of_le hc.2 with b | b
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨_, (ell_inv a b).symm⟩)

/-- Above `κ_*` every inner product is excluded. -/
theorem forb_gt (hr : 0 < r) (hk : kst ν r < κ) (hc : c ∈ Icc (-1:ℝ) 1) : forb ν r κ c := by
  have h0 := h.kst_nn (r := r)
  rcases h.eq_ell hc with rfl | rfl | ⟨t, rfl⟩
  · exact h.forb_neg (by linarith)
  · exact h.forb_one (h.low κ (by linarith))
  · exact (h.forb_iff hr.le).mpr (h.gt_kst hr hk t)

/-- If `D_0 > u²` everywhere, every inner product is excluded at margin zero. -/
theorem forb_zero (hr : 0 < r) (hk : ∀ t : ℝ, ENNReal.ofReal r < Dk ν 0 t) (hc : c ∈ Icc (-1:ℝ) 1) : forb ν r 0 c := by
  rcases h.eq_ell hc with rfl | rfl | ⟨t, rfl⟩
  · exact h.forb_neg le_rfl
  · refine h.forb_one fun hz => ?_
    obtain ⟨t, ht⟩ := h.zero_lim (h.zz hz) hr
    exact absurd ht (not_lt.mpr (hk t).le)
  · exact (h.forb_iff hr.le).mpr (not_le.mpr (hk t))

theorem tst_ge (ht : Dk ν κ t ≤ ENNReal.ofReal r) : (t : EReal) ≤ tst ν r κ := le_iSup₂ (f := fun (t : ℝ) (_ : Dk ν κ t ≤ ENNReal.ofReal r) => (t : EReal)) t ht

/-- Below `κ_*` the inner products beyond `l(t_κ)` are excluded. -/
theorem forb_beyond (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) (hc : c ∈ Icc (-1:ℝ) 1) (hg : ellE (tst ν r κ) < c) : forb ν r κ c := by
  obtain ⟨κ', a, t0, b⟩ := h.lt_kst hκ hk
  have b0 := (h.strict hr a b.le).1.le
  rcases h.eq_ell hc with rfl | rfl | ⟨t, rfl⟩
  · exact h.forb_neg hκ
  · refine h.forb_one fun hz => ?_
    have top : tst ν r κ = ⊤ := by
      refine EReal.eq_top_iff_forall_lt _ |>.mpr fun y => ?_
      refine lt_of_lt_of_le ?_ (h.tst_ge (t := max t0 (y + 1)) ((h.anti hκ hz (le_max_left _ _)).trans b0))
      exact_mod_cast lt_of_lt_of_le (lt_add_one y) (le_max_right _ _)
    rw [top, ellE_top] at hg; exact lt_irrefl _ hg
  · refine (h.forb_iff hr.le).mpr fun ht => ?_
    have g := h.tst_ge ht
    induction hx : tst ν r κ using EReal.rec with
    | bot => rw [hx] at g; simp at g
    | top => rw [hx, ellE_top] at hg; exact absurd hg (not_lt.mpr (ell_lt t).le)
    | coe x => rw [hx] at g hg; rw [ellE_coe] at hg; exact absurd (ell_mono.lt_iff_lt.mp hg) (not_lt.mpr (by exact_mod_cast g))

theorem tst_nn (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) : 0 ≤ tst ν r κ := by
  obtain ⟨κ', a, t0, b⟩ := h.lt_kst hκ hk
  have b0 := (h.strict hr a b.le).1
  exact (by exact_mod_cast h.t_nn hκ (b0.trans_le le_top) : (0:EReal) ≤ t0).trans (h.tst_ge b0.le)

/-- Inner products close to `l(t_κ)` are reached with strict inequalities at a larger margin. -/
theorem reach (hr : 0 < r) (hκ : 0 ≤ κ) (hk : κ < kst ν r) (hc : c < ellE (tst ν r κ)) :
    ∃ κ' > κ, ∃ t, 0 ≤ t ∧ c < ell t ∧ Dk ν κ' t < ENNReal.ofReal r ∧ κ' * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν := by
  obtain ⟨κ1, a, t0, b⟩ := h.lt_kst hκ hk
  -- a point of cost at most `u²` beyond `c`
  obtain ⟨t1, d1, d2⟩ : ∃ t1, Dk ν κ t1 ≤ ENNReal.ofReal r ∧ c < ell t1 := by
    by_contra hn
    push Not at hn
    have b0 := (h.strict hr a b.le).1
    have tn := h.tst_nn hr hκ hk
    have c1 : c < 1 := by
      refine hc.trans_le ?_
      unfold ellE; split_ifs
      · exact le_rfl
      · norm_num
      · exact (ell_lt _).le
    have c0 : -1 < c := lt_of_lt_of_le (ell_gt t0) (hn t0 b0.le)
    have le : tst ν r κ ≤ ((c / √(1 - c ^ 2) : ℝ) : EReal) := iSup₂_le fun t ht => by
      have := hn t ht
      rw [← ell_inv c0 c1] at this
      exact_mod_cast ell_mono.le_iff_le.mp this
    induction hx : tst ν r κ using EReal.rec with
    | bot => rw [hx] at tn; simp at tn
    | top => rw [hx] at le; simp at le
    | coe x =>
      rw [hx] at le hc; rw [ellE_coe] at hc
      have := ell_mono.monotone (by exact_mod_cast le : x ≤ c / √(1 - c ^ 2))
      rw [ell_inv c0 c1] at this; linarith
  -- a small step towards the strictly better point
  have ct : Tendsto (fun α : ℝ => ell ((1 - α) * t1 + α * t0)) (𝓝[>] 0) (𝓝 (ell t1)) := by
    have : Continuous fun α : ℝ => ell ((1 - α) * t1 + α * t0) := ell_cont.comp (by fun_prop)
    have := this.tendsto 0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨α, e1, e2, e3⟩ := ((ct.eventually (lt_mem_nhds d2)).and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  obtain ⟨κ'', f1, f2, f3⟩ := h.mix hκ a hr d1 b e2 e3
  exact ⟨κ'', f1, _, h.t_nn (hκ.trans f1.le) (f2.trans_le le_top), e1, f2, f3⟩
end Sc
end Full
