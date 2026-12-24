import Full.Gi6
import Full.Flip
/-! **Approximation of the scalar rule** `k(m, ζ) = E[χ(M, G) | M = m, ζ]` by functions with a uniform modulus of continuity, and symmetric channels. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k : S → ℝ → ℝ} {p η K : ℝ}

section
variable [Fintype S] [MeasurableSingletonClass S]

theorem nice_of (mH : ∀ m, Measurable (H m)) (bH : ∀ m y, |H m y| ≤ K) (mod : ∀ m, ∀ η > 0, ∃ A, 0 ≤ A ∧ ∀ y y', |H m y - H m y'| ≤ η + A * |y - y'|) : Nice H K := by
  refine ⟨measurable_from_prod_countable_right mH, bH, fun η hη => ?_⟩
  choose A A0 hA using fun m => mod m η hη
  refine ⟨∑ m, A m, Finset.sum_nonneg fun m _ => A0 m, fun m y y' => (hA m y y').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))⟩
  exact Finset.single_le_sum (f := A) (fun m _ => A0 m) (Finset.mem_univ m)

/-- The rule is continuous at the points of the open range. -/
theorem k_cont (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (h0 : 0 < p) (h1 : p < 1) (hk : ∀ m b, k m (Rc h p m b / √p) = Kc h χ p m b) (m : S) (b : ℝ) :
    ContinuousAt (fun y => k m (y / √p)) (Rc h p m b) := by
  have c1 := Kc_cont M mχ bχ h0 h1 m
  have c2 := Rc_cont M h0 h1 m
  have mo := Rc_smono M h0 h1 m
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp (c1.continuousAt (x := b)) ε hε
  have l1 := mo (show b - δ / 2 < b by linarith)
  have l2 := mo (show b < b + δ / 2 by linarith)
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds l1 l2)
  refine ⟨r, r0, fun {y} hy => ?_⟩
  obtain ⟨b', hb', rfl⟩ := intermediate_value_Icc (show b - δ / 2 ≤ b + δ / 2 by linarith) c2.continuousOn (Ioo_subset_Icc_self (hr hy))
  rw [hk, hk]
  refine hδ ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hb'.1], by linarith [hb'.2]⟩) (show δ / 2 < δ by linarith)

theorem clamp_lip (a b y y' : ℝ) : |max a (min y b) - max a (min y' b)| ≤ |y - y'| :=
  (abs_max_sub_max_le_abs _ _ _).trans' (by rw [max_comm a, max_comm a]) |>.trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))

/-- A continuous function on an interval, continued by constants. -/
theorem clamp_mod {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cu : ContinuousOn u (Icc a b)) (bu : ∀ y, |u y| ≤ K) (hη : 0 < η) : ∃ A, 0 ≤ A ∧ ∀ y y', |u (max a (min y b)) - u (max a (min y' b))| ≤ η + A * |y - y'| := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (bu 0)
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous cu) η hη
  have me (y : ℝ) : max a (min y b) ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  refine ⟨2 * K / δ, by positivity, fun y y' => ?_⟩
  by_cases c : |y - y'| < δ
  · have := hδ _ (me y) _ (me y') (by rw [Real.dist_eq]; exact (clamp_lip a b y y').trans_lt c)
    rw [Real.dist_eq] at this
    exact this.le.trans (le_add_of_nonneg_right (by positivity))
  · have c := not_lt.mp c
    have : 2 * K ≤ 2 * K / δ * |y - y'| := by rw [div_mul_eq_mul_div, le_div_iff₀ δ0]; exact mul_le_mul_of_nonneg_left c (by positivity)
    exact ((abs_sub _ _).trans (by linarith [bu (max a (min y b)), bu (max a (min y' b))] : _ ≤ 2 * K)).trans (by linarith)

/-- Mass of the score outside an interval. -/
theorem tail_sm (M : Margin π h) (h0 : 0 < p) (h1 : p < 1) (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ ∫ q in {q : S × ℝ | R < |q.2|}, sm h p q.1 q.2 ∂(π.prod g1) ≤ η := by
  have := M.prob
  have i := (sm_ib M.chan.meas M.chan.int h0.le h1.le).2.1
  have t := tendsto_setIntegral_of_antitone (μ := π.prod g1) (f := fun q : S × ℝ => sm h p q.1 q.2) (s := fun n : ℕ => {q : S × ℝ | (n:ℝ) < |q.2|})
    (fun n => measurableSet_lt measurable_const (by fun_prop)) (fun a b hab q (hq : (b:ℝ) < |q.2|) => lt_of_le_of_lt (by exact_mod_cast hab) hq) ⟨0, i.integrableOn⟩
  have e : ⋂ n : ℕ, {q : S × ℝ | (n:ℝ) < |q.2|} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |q.2|
    exact lt_asymm hn (Set.mem_iInter.mp hq n)
  rw [e, setIntegral_empty] at t
  obtain ⟨n, h1, h2⟩ := ((t.eventually (ge_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, by exact_mod_cast h2, h1⟩

/-- **Approximation of the rule.** -/
theorem build (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (h0 : 0 < p) (h1 : p < 1) (mk : Measurable (Function.uncurry k)) (bk : ∀ m y, |k m y| ≤ K)
    (hk : ∀ m b, k m (Rc h p m b / √p) = Kc h χ p m b) (hη : 0 < η) :
    ∃ H θ, Nice H K ∧ Nice θ 1 ∧ (∀ m y, 0 ≤ θ m y) ∧ (∀ m y, |H m y - k m (y / √p)| ≤ 2 * K * θ m y) ∧ Lm π h χ H p ≤ η ∧ Lm π h (fun _ _ => 0) θ p ≤ η := by
  have := M.prob
  obtain ⟨R, R0, hR⟩ := tail_sm M h0 h1 (show 0 < η / (2 * K + 1) by positivity)
  have i := (sm_ib M.chan.meas M.chan.int h0.le h1.le).2.1
  have mo := Rc_smono M h0 h1
  have co := Rc_cont M h0 h1
  have l1 (m : S) : Rc h p m (-(2 * R)) < Rc h p m (-R) := mo m (by linarith)
  have l2 (m : S) : Rc h p m R < Rc h p m (2 * R) := mo m (by linarith)
  have l3 (m : S) : Rc h p m (-R) < Rc h p m R := mo m (by linarith)
  have mk1 (m : S) : Measurable fun y => k m (y / √p) := (mk.comp measurable_prodMk_left).comp (measurable_id.div_const _)
  set H : S → ℝ → ℝ := fun m y => k m (max (Rc h p m (-(2 * R))) (min y (Rc h p m (2 * R))) / √p) with hH
  set θ : S → ℝ → ℝ := fun m y => min 1 (max 0 (max ((y - Rc h p m R) / (Rc h p m (2 * R) - Rc h p m R)) ((Rc h p m (-R) - y) / (Rc h p m (-R) - Rc h p m (-(2 * R)))))) with hθ
  have θ0 (m : S) (y : ℝ) : 0 ≤ θ m y := le_min zero_le_one (le_max_left _ _)
  have θ1 (m : S) (y : ℝ) : θ m y ≤ 1 := min_le_left _ _
  have cu (m : S) : ContinuousOn (fun y => k m (y / √p)) (Icc (Rc h p m (-(2 * R))) (Rc h p m (2 * R))) := fun y hy => by
    obtain ⟨b, -, rfl⟩ := intermediate_value_Icc (show -(2 * R) ≤ 2 * R by linarith) (co m).continuousOn hy
    exact (k_cont M mχ bχ h0 h1 hk m b).continuousWithinAt
  have NH : Nice H K := nice_of (fun m => (mk1 m).comp (by fun_prop : Measurable fun y => max (Rc h p m (-(2 * R))) (min y (Rc h p m (2 * R))))) (fun m y => bk _ _) fun m η hη =>
    clamp_mod (u := fun y => k m (y / √p)) (((l1 m).trans (l3 m)).trans (l2 m)).le (cu m) (fun y => bk _ _) hη
  have Nθ : Nice θ 1 := by
    refine nice_of (fun m => by simp only [hθ]; fun_prop) (fun m y => by rw [abs_of_nonneg (θ0 m y)]; exact θ1 m y) fun m η hη => ?_
    have d1 : 0 < Rc h p m (2 * R) - Rc h p m R := by linarith [l2 m]
    have d2 : 0 < Rc h p m (-R) - Rc h p m (-(2 * R)) := by linarith [l1 m]
    refine ⟨(Rc h p m (2 * R) - Rc h p m R)⁻¹ + (Rc h p m (-R) - Rc h p m (-(2 * R)))⁻¹, by positivity, fun y y' => ?_⟩
    have a1 : |(y - Rc h p m R) / (Rc h p m (2 * R) - Rc h p m R) - (y' - Rc h p m R) / (Rc h p m (2 * R) - Rc h p m R)| = (Rc h p m (2 * R) - Rc h p m R)⁻¹ * |y - y'| := by
      rw [← abs_of_pos (inv_pos.mpr d1), ← abs_mul]; congr 1; field_simp; ring
    have a2 : |(Rc h p m (-R) - y) / (Rc h p m (-R) - Rc h p m (-(2 * R))) - (Rc h p m (-R) - y') / (Rc h p m (-R) - Rc h p m (-(2 * R)))| = (Rc h p m (-R) - Rc h p m (-(2 * R)))⁻¹ * |y - y'| := by
      rw [abs_sub_comm y y', ← abs_of_pos (inv_pos.mpr d2), ← abs_mul]; congr 1; field_simp; ring
    have b1 := abs_max_sub_max_le_max ((y - Rc h p m R) / (Rc h p m (2 * R) - Rc h p m R)) ((Rc h p m (-R) - y) / (Rc h p m (-R) - Rc h p m (-(2 * R)))) ((y' - Rc h p m R) / (Rc h p m (2 * R) - Rc h p m R))
      ((Rc h p m (-R) - y') / (Rc h p m (-R) - Rc h p m (-(2 * R))))
    rw [a1, a2] at b1
    have b2 := b1.trans (max_le_add_of_nonneg (by positivity) (by positivity))
    simp only [hθ]
    refine le_trans ?_ (b2.trans (by rw [add_mul]; linarith))
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have near (m : S) (y : ℝ) : |H m y - k m (y / √p)| ≤ 2 * K * θ m y := by
    have big : |H m y - k m (y / √p)| ≤ 2 * K * 1 := (abs_sub _ _).trans (by linarith [bk m (max (Rc h p m (-(2 * R))) (min y (Rc h p m (2 * R))) / √p), bk m (y / √p)])
    by_cases c1 : Rc h p m (2 * R) < y
    · have : θ m y = 1 := by
        refine min_eq_left (le_max_of_le_right (le_max_of_le_left ?_))
        rw [one_le_div (by linarith [l2 m])]; linarith
      rw [this]; exact big
    · by_cases c2 : y < Rc h p m (-(2 * R))
      · have : θ m y = 1 := by
          refine min_eq_left (le_max_of_le_right (le_max_of_le_right ?_))
          rw [one_le_div (by linarith [l1 m])]; linarith
        rw [this]; exact big
      · have : H m y = k m (y / √p) := by simp only [hH]; rw [min_eq_left (not_lt.mp c1), max_eq_right (not_lt.mp c2)]
        rw [this, sub_self, abs_zero]; exact mul_nonneg (by positivity) (θ0 m y)
  have ms : MeasurableSet {q : S × ℝ | R < |q.2|} := measurableSet_lt measurable_const (by fun_prop)
  have fin {G : S × ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2 * K + 1) (hG : ∀ q, 0 ≤ G q) (hG' : ∀ q : S × ℝ, G q ≤ c * {q : S × ℝ | R < |q.2|}.indicator (fun q => sm h p q.1 q.2) q) : ∫ q, G q ∂(π.prod g1) ≤ η := by
    refine (integral_mono_of_nonneg (Eventually.of_forall hG) ((i.indicator ms).const_mul c) (Eventually.of_forall hG')).trans ?_
    rw [integral_const_mul, integral_indicator ms]
    have e : 0 ≤ ∫ q in {q : S × ℝ | R < |q.2|}, sm h p q.1 q.2 ∂(π.prod g1) := integral_nonneg fun q => sm_nn M.nn _ _ _
    refine (mul_le_mul hc' hR e (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine ⟨H, θ, NH, Nθ, θ0, near, ?_, ?_⟩
  · refine fin (c := 2 * K) (by positivity) (by linarith) (fun q => abs_nonneg _) fun q => ?_
    have s := sm_pos M h0 h1 q.1 q.2
    have e : sm (hx h χ) p q.1 q.2 = sm h p q.1 q.2 * k q.1 (Rc h p q.1 q.2 / √p) := by rw [hk, Kc, mul_div_cancel₀ _ s.ne']
    rw [e, ← mul_sub, abs_mul, abs_of_pos s, abs_sub_comm]
    by_cases c : R < |q.2|
    · rw [Set.indicator_of_mem (show q ∈ {q : S × ℝ | R < |q.2|} from c), mul_comm]
      exact mul_le_mul_of_nonneg_right ((near _ _).trans (mul_le_of_le_one_right (by positivity) (θ1 _ _))) s.le
    · have c' := abs_le.mp (not_lt.mp c)
      have : H q.1 (Rc h p q.1 q.2) = k q.1 (Rc h p q.1 q.2 / √p) := by
        simp only [hH]; rw [min_eq_left ((mo q.1).monotone (by linarith)), max_eq_right ((mo q.1).monotone (by linarith))]
      rw [this, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun q _ => sm_nn M.nn _ _ _) q)
  · refine fin (c := 1) zero_le_one (by linarith) (fun q => abs_nonneg _) fun q => ?_
    have s := sm_pos M h0 h1 q.1 q.2
    have e : sm (hx h fun _ _ => 0) p q.1 q.2 = 0 := by simp [sm, hx]
    rw [e, zero_sub, abs_neg, abs_mul, abs_of_pos s, abs_of_nonneg (θ0 _ _), one_mul]
    by_cases c : R < |q.2|
    · rw [Set.indicator_of_mem (show q ∈ {q : S × ℝ | R < |q.2|} from c)]
      exact mul_le_of_le_one_right s.le (θ1 _ _)
    · have c' := abs_le.mp (not_lt.mp c)
      have : θ q.1 (Rc h p q.1 q.2) = 0 := by
        have x1 := (mo q.1).monotone c'.1
        have x2 := (mo q.1).monotone c'.2
        have y1 : (Rc h p q.1 q.2 - Rc h p q.1 R) / (Rc h p q.1 (2 * R) - Rc h p q.1 R) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [l2 q.1])
        have y2 : (Rc h p q.1 (-R) - Rc h p q.1 q.2) / (Rc h p q.1 (-R) - Rc h p q.1 (-(2 * R))) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [l1 q.1])
        simp only [hθ]
        rw [max_eq_left (max_le y1 y2), min_eq_right zero_le_one]
      rw [this, mul_zero]
      exact Set.indicator_nonneg (fun q _ => sm_nn M.nn _ _ _) q

end

/-- Reflection of the second argument. -/
def ngf (χ : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => χ m (-x)

theorem Nice.ngf (hH : Nice H K) : Nice (ngf H) K := by
  refine ⟨hH.meas.comp (by fun_prop : Measurable fun q : S × ℝ => (q.1, -q.2)), fun m y => hH.bd _ _, fun η hη => ?_⟩
  obtain ⟨A, A0, hA⟩ := hH.mod η hη
  refine ⟨A, A0, fun m y y' => (hA m (-y) (-y')).trans (le_of_eq ?_)⟩
  rw [← abs_neg (-y - -y')]; congr 3; ring

/-- For a symmetric channel the scalar comparison is invariant under reflection. -/
theorem Lm_neg (ch : Chan π h) (hS : Sy π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Lm π h (ngf χ) (ngf H) p = Lm π h χ H p := by
  have := ch.prob
  have E : ∀ᵐ q : S × ℝ ∂(π.prod g1), ∀ᵐ z ∂g1, h q.1 (-(√p * q.2 + √(1 - p) * z)) = h q.1 (√p * q.2 + √(1 - p) * z) := by
    have a := hS.even ch
    rw [← mark_law (π := π) h0 h1] at a
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) a)
  set Φ : S × ℝ → ℝ := fun q => |sm (hx h χ) p q.1 q.2 - sm h p q.1 q.2 * H q.1 (Rc h p q.1 q.2)| with hΦ
  have R : MeasurePreserving (fun q : S × ℝ => (q.1, -q.2)) (π.prod g1) (π.prod g1) := (MeasurePreserving.id π).prod neg_mp
  have e1 : Lm π h (ngf χ) (ngf H) p = ∫ q : S × ℝ, Φ (q.1, -q.2) ∂(π.prod g1) := by
    refine integral_congr_ae (E.mono fun q hq => ?_)
    have fl {F G : ℝ → ℝ} (H : ∀ᵐ z ∂g1, F (√p * q.2 + √(1 - p) * z) = G (√p * -q.2 + √(1 - p) * -z)) : ∫ z, F (√p * q.2 + √(1 - p) * z) ∂g1 = ∫ z, G (√p * -q.2 + √(1 - p) * z) ∂g1 := by
      rw [integral_congr_ae H]
      exact neg_mp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun z => G (√p * -q.2 + √(1 - p) * z))
    have ex (z : ℝ) : √p * -q.2 + √(1 - p) * -z = -(√p * q.2 + √(1 - p) * z) := by ring
    have a1 : sm (hx h (ngf χ)) p q.1 q.2 = sm (hx h χ) p q.1 (-q.2) := fl (F := hx h (ngf χ) q.1) (G := hx h χ q.1) (hq.mono fun z hz => by rw [ex]; simp only [hx, ngf]; rw [hz])
    have a2 : sm h p q.1 q.2 = sm h p q.1 (-q.2) := fl (F := h q.1) (G := h q.1) (hq.mono fun z hz => by rw [ex, hz])
    have a3 : sm (m1f h) p q.1 q.2 = -sm (m1f h) p q.1 (-q.2) := by
      have := fl (F := m1f h q.1) (G := fun x => -m1f h q.1 x) (hq.mono fun z hz => by rw [ex]; simp only [m1f]; rw [hz]; ring)
      rw [integral_neg] at this; exact this
    have a4 : Rc h p q.1 q.2 = -Rc h p q.1 (-q.2) := by rw [Rc, a3, a2, neg_div]; rfl
    simp only [hΦ]
    rw [a1, a2, a4, ngf, neg_neg]
  rw [e1]
  have em : MeasurableEmbedding (fun q : S × ℝ => (q.1, -q.2)) := MeasurableEmbedding.id.prodMap (MeasurableEquiv.neg ℝ).measurableEmbedding
  exact R.integral_comp em Φ
end Full
