import Full.Apx5
import Mathlib.Topology.Algebra.Module.Cardinality
/-! **Approximation by smooth channels with a unique scalar maximizer**, second part. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {F : ℝ → ℝ} {ε c C Λ l : ℝ}

/-- The penalty of the scalar problem separates different scales. -/
theorem pen_lt {x x' s s' : ℝ} (h0 : 0 ≤ x') (h1 : x' < x) (h2 : 0 < s') (h3 : s' < s) (h4 : x * s < 1) :
    (x * s + Real.log (1 - x * s)) - (x' * s + Real.log (1 - x' * s)) < (x * s' + Real.log (1 - x * s')) - (x' * s' + Real.log (1 - x' * s')) := by
  have x0 : 0 < x := h0.trans_lt h1
  have a1 : 0 < 1 - x * s := by linarith
  have a2 : 0 < 1 - x' * s := by nlinarith
  have a3 : 0 < 1 - x * s' := by nlinarith
  have a4 : 0 < 1 - x' * s' := by nlinarith
  have D : 0 < (x - x') * (s - s') := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h3)
  set N := (1 - x * s) * (1 - x' * s') with hN
  set M := (1 - x' * s) * (1 - x * s') with hM
  have M0 : 0 < M := by positivity
  have N0 : 0 < N := by positivity
  have e : M - N = (x - x') * (s - s') := by rw [hM, hN]; ring
  have M1 : M ≤ 1 := by
    refine mul_le_one₀ ?_ a3.le ?_
    · nlinarith [mul_nonneg h0 (h2.trans h3).le]
    · nlinarith
  have ne : N / M ≠ 1 := by rw [Ne, div_eq_one_iff_eq M0.ne']; linarith
  have b := Real.log_lt_sub_one_of_pos (div_pos N0 M0) ne
  have b1 : N / M - 1 ≤ -((x - x') * (s - s')) := by
    have : N / M - 1 = -((x - x') * (s - s')) / M := by rw [← e]; field_simp; ring
    rw [this, div_le_iff₀ M0]; nlinarith
  rw [Real.log_div N0.ne' M0.ne', hN, hM, Real.log_mul a1.ne' a4.ne', Real.log_mul a2.ne' a3.ne'] at b
  nlinarith

/-- Location of a maximizer for the scaled problem. -/
def opt (F : ℝ → ℝ) (l t x : ℝ) : Prop := ∃ q ∈ Ico (0:ℝ) 1, x = t * q ∧ IsMaxOn (Jp (fun q => F (t * q)) l 0) (Ico 0 1) q

theorem opt_ord (hl : 0 < l) {t t' x x' : ℝ} (t0 : 0 < t) (ht : t < t') (hx : opt F l t x) (hx' : opt F l t' x') : x ≤ x' := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨q, hq, e, m⟩ := hx
  obtain ⟨q', hq', e', m'⟩ := hx'
  have t0' : 0 < t' := t0.trans ht
  have x0 : 0 ≤ x' := by rw [e']; exact mul_nonneg t0'.le hq'.1
  have xt : x < t := by rw [e]; exact mul_lt_of_lt_one_right t0 hq.2
  have u1 : x' / t ∈ Ico (0:ℝ) 1 := ⟨by positivity, (div_lt_one t0).mpr (hcon.trans xt)⟩
  have u2 : x / t' ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (x0.trans hcon.le) t0'.le, (div_lt_one t0').mpr (xt.trans ht)⟩
  have a1 : Jp (fun q => F (t * q)) l 0 (x' / t) ≤ Jp (fun q => F (t * q)) l 0 q := m u1
  have a2 : Jp (fun q => F (t' * q)) l 0 (x / t') ≤ Jp (fun q => F (t' * q)) l 0 q' := m' u2
  have q1 : q = x * t⁻¹ := by rw [e]; field_simp
  have q2 : q' = x' * t'⁻¹ := by rw [e']; field_simp
  have r1 : t * (x' * t⁻¹) = x' := by field_simp
  have r2 : t' * (x * t'⁻¹) = x := by field_simp
  have r3 : t * (x * t⁻¹) = x := by field_simp
  have r4 : t' * (x' * t'⁻¹) = x' := by field_simp
  simp only [Jp, div_eq_mul_inv, q1, q2, r1, r2, r3, r4, zero_mul, add_zero] at a1 a2
  have b := pen_lt x0 hcon (inv_pos.mpr t0') ((inv_lt_inv₀ t0' t0).mpr ht) (by rw [← div_eq_mul_inv, div_lt_one t0]; exact xt)
  have := mul_lt_mul_of_pos_left b (show 0 < l / 2 by positivity)
  linarith

/-- **Ties occur for countably many scales only.** -/
theorem uni_scale (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1)) (hl : 0 < l) : {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧ ¬ ∃ p, Uni (fun q => F (t * q)) l p}.Countable := by
  let band (r : ℝ) : Set ℝ := {z | 0 < r ∧ ∃ p q, opt F l r p ∧ opt F l r q ∧ z ∈ Ioo p q}
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := band) ?_ ?_ ?_
  · intro r _ s _ h
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨r0, p, q, hp, hq, hz⟩ ⟨s0, a, b, ha, hb, hy⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact (opt_ord hl r0 h hq ha).not_gt (hy.1.trans hz.2)
    · exact (opt_ord hl s0 h hb hp).not_gt (hz.1.trans hy.2)
  · intro r _
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro z ⟨r0, p, q, hp, hq, hz⟩
    exact ⟨Ioo p q, fun _ hy => ⟨r0, p, q, hp, hq, hy⟩, isOpen_Ioo, hz⟩
  · rintro t ⟨ht, hn⟩
    have tm {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : t * q ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ht.1.le hq.1, mul_le_one₀ ht.2.le hq.1 hq.2⟩
    have c' : ContinuousOn (fun q => F (t * q)) (Icc 0 1) := hc.comp (by fun_prop) fun q hq => tm hq
    have m' : MonotoneOn (fun q => F (t * q)) (Icc 0 1) := fun a ha b hb hab => hm (tm ha) (tm hb) (mul_le_mul_of_nonneg_left hab ht.1.le)
    obtain ⟨p, hp, mp⟩ := jp_max c' m' hl le_rfl
    have : ∃ q ∈ Ico (0:ℝ) 1, q ≠ p ∧ Jp (fun q => F (t * q)) l 0 p ≤ Jp (fun q => F (t * q)) l 0 q := by
      by_contra hcon
      push Not at hcon
      exact hn ⟨p, hp, hcon⟩
    obtain ⟨q, hq, ne, hpq⟩ := this
    have mq : IsMaxOn (Jp (fun q => F (t * q)) l 0) (Ico 0 1) q := fun y hy => (show _ ≤ _ from mp hy).trans hpq
    have op : opt F l t (t * p) := ⟨p, hp, rfl, mp⟩
    have oq : opt F l t (t * q) := ⟨q, hq, rfl, mq⟩
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨z, hz⟩ := nonempty_Ioo.mpr (mul_lt_mul_of_pos_left h ht.1)
      exact ⟨z, ht.1, _, _, oq, op, hz⟩
    · obtain ⟨z, hz⟩ := nonempty_Ioo.mpr (mul_lt_mul_of_pos_left h ht.1)
      exact ⟨z, ht.1, _, _, op, oq, hz⟩

/-- Uniform integrability of a fixed weight against bounded functions. -/
theorem ui_bd {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {w : X → ℝ} (mw : Measurable w) (iw : Integrable w ν) (w0 : ∀ x, 0 ≤ w x) {B : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : X → ℝ, Measurable a → (∀ x, 0 ≤ a x) → (∀ x, a x ≤ B) → ∫ x, a x ∂ν ≤ δ → Mb ν (fun x => a x * w x) ε := by
  have t : Tendsto (fun k : ℕ => ∫ x, w x - min (w x) k ∂ν) atTop (𝓝 (∫ _x, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence w (fun k => (mw.sub (mw.min measurable_const)).aestronglyMeasurable) iw (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]; exact sub_le_self _ (le_min (w0 x) k.cast_nonneg)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈w x⌉₊] with k hk
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hk)), sub_self]
  rw [integral_zero] at t
  obtain ⟨k, hk⟩ := (t.eventually (eventually_lt_nhds (show 0 < ε / (2 * B) by positivity))).exists
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  refine ⟨ε / (2 * (k + 1)), by positivity, fun a ma a0 a1 ha => ?_⟩
  have ia : Integrable a ν := Integrable.of_bound ma.aestronglyMeasurable B (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (a0 x)]; exact a1 x)
  have im : Integrable (fun x => w x - min (w x) k) ν := iw.sub (Integrable.mono' iw (mw.min measurable_const).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (le_min (w0 x) k0)]; exact min_le_left _ _))
  have b0 : Mb ν a (ε / (2 * (k + 1))) := ⟨ia, ha⟩
  have b1 : Mb ν (fun x => k * a x) (k * (ε / (2 * (k + 1)))) := b0.cmul k0
  have b3 : Mb ν (fun x => w x - min (w x) k) (ε / (2 * B)) := ⟨im, hk.le⟩
  have b2 : Mb ν (fun x => B * (w x - min (w x) k)) (B * (ε / (2 * B))) := b3.cmul hB.le
  refine (Mb.mono (b1.add b2) (ma.mul mw).aestronglyMeasurable (Eventually.of_forall fun x => mul_nonneg (a0 x) (w0 x)) (Eventually.of_forall fun x => ?_)).le ?_
  · have r1 : a x * min (w x) k ≤ k * a x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (a0 x)
    have r2 : a x * (w x - min (w x) k) ≤ B * (w x - min (w x) k) := mul_le_mul_of_nonneg_right (a1 x) (sub_nonneg.mpr (min_le_left _ _))
    change a x * w x ≤ k * a x + B * (w x - min (w x) k)
    linarith
  · have r1 : k * (ε / (2 * (k + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : ε / 2 * (2 * (k + 1)) = k * ε + ε := by ring
      linarith
    have r2 : B * (ε / (2 * B)) = ε / 2 := by field_simp
    linarith

/-- **Approximation by smooth channels with a unique maximizer.** -/
theorem apx (ch : Chan π h) (hl : 0 < l) (hε : 0 < ε) : ∃ g g1' g2' c C Λ p C', Smo g g1' g2' c C Λ ∧ Chan π g ∧ (∀ m x, g m x ≤ C') ∧ Uni (Psi π g) l p ∧
    Mb (π.prod g1) (fun p => |h p.1 p.2 - g p.1 p.2| * wg h p) ε ∧ lg C' * ∫ p : S × ℝ, |h p.1 p.2 - g p.1 p.2| ∂(π.prod g1) ≤ ε := by
  have := ch.prob
  have mw := ch.wg_meas
  have w0 (p) : 0 ≤ wg h p := zero_le_one.trans (wg_nn h p)
  obtain ⟨a, c0', C, hc0', C1, lo', hi, cha, D1, D2⟩ := trunc ch (half_pos hε)
  have C0 : 0 < C := by linarith
  set c0 := min c0' 1 with hc0
  have c00 : 0 < c0 := by positivity
  have cC : c0 ≤ C := (min_le_right _ _).trans C1
  have lo (m x) : c0 ≤ a m x := (min_le_left _ _).trans (lo' m x)
  have ab (m x) : |a m x| ≤ C := by rw [abs_of_nonneg (c00.le.trans (lo m x))]; exact hi m x
  obtain ⟨δ, d0, hδ⟩ := ui_bd mw ch.wg_mb.1 w0 (show 0 < 2 * C by positivity) (half_pos hε)
  have l0 := lg_nn (2 * C)
  set η := min δ (ε / (2 * (lg (2 * C) + 1))) with hη
  have η0 : 0 < η := by positivity
  have η3 : 0 < η / 3 := by positivity
  -- Lipschitz densities
  obtain ⟨t, ht, ht1⟩ := ((sm_l1 cha ab η3).and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  obtain ⟨ca, loa, hia⟩ := sm_chan cha c00.le lo hi ht1.1.le ht1.2.le
  have Ta : Tam (sm a t) c0 C (2 * C * (√t / √(1 - t))) := ⟨c00, loa, fun m => ⟨fun x => by rw [abs_of_nonneg (c00.le.trans (loa m x))]; exact hia m x, sm_lip cha.meas ab ht1.2 m⟩⟩
  -- smooth densities
  obtain ⟨b, b1, b2, Λ, Tb, cb, b0, hib, nb⟩ := smo_near ca Ta cC η3
  have abb (m x) : |b m x| ≤ 2 * C := by rw [abs_of_nonneg (b0 m x)]; exact hib m x
  -- a scale with a unique maximizer
  obtain ⟨r, hr, hr'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := ℝ))).mp ((sm_l1 cb abb η3).and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))))
  obtain ⟨s, hs, hs1⟩ := (Set.Countable.dense_compl ℝ (uni_scale cb.psi_cont cb.psi_mono hl)).exists_between hr
  obtain ⟨hs2, hs3⟩ := hr' hs1
  have hU : ∃ p, Uni (fun q => Psi π b (s * q)) l p := by
    by_contra hcon; exact hs ⟨hs3, hcon⟩
  obtain ⟨p, hp⟩ := hU
  obtain ⟨cc, loc, hic⟩ := sm_chan cb le_rfl b0 hib hs3.1.le hs3.2.le
  have Tc := Tb.sm cb hs3.1.le hs3.2.le
  have hu : Uni (Psi π (sm b s)) l p := by
    have e {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) : Jp (Psi π (sm b s)) l 0 q = Jp (fun q => Psi π b (s * q)) l 0 q := by
      unfold Jp; rw [sm_psi cb.meas abb hs3.1.le hs3.2.le hq.1 hq.2.le]
    refine ⟨hp.mem, fun q hq hne => ?_⟩
    rw [e hq, e hp.mem]; exact hp.lt q hq hne
  -- distances
  set A : S × ℝ → ℝ := fun p => |a p.1 p.2 - sm b s p.1 p.2| with hA
  have iab := (cha.int.sub cc.int).abs
  have mA : Measurable A := (cha.meas.sub cc.meas).abs
  have A1 (p) : A p ≤ 2 * C := by
    simp only [hA]; rw [abs_le]
    constructor <;> linarith [lo p.1 p.2, hi p.1 p.2, loc p.1 p.2, hic p.1 p.2]
  have IA : ∫ p, A p ∂(π.prod g1) ≤ η := by
    have j1 : Mb (π.prod g1) (fun p : S × ℝ => |a p.1 p.2 - sm a t p.1 p.2|) (η / 3) := ⟨(cha.int.sub ca.int).abs, ht⟩
    have j2 : Mb (π.prod g1) (fun p : S × ℝ => |b p.1 p.2 - sm b s p.1 p.2|) (η / 3) := ⟨(cb.int.sub cc.int).abs, hs2⟩
    refine ((Mb.mono ((j1.add (Mb.const (η / 3))).add j2) mA.aestronglyMeasurable (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun p => ?_)).le (by linarith : η / 3 + η / 3 + η / 3 ≤ η)).2
    have t1 := abs_sub_le (a p.1 p.2) (sm a t p.1 p.2) (sm b s p.1 p.2)
    have t2 := abs_sub_le (sm a t p.1 p.2) (b p.1 p.2) (sm b s p.1 p.2)
    have t3 := nb p.1 p.2
    simp only [hA]; linarith
  have MA := hδ A mA (fun _ => abs_nonneg _) A1 (IA.trans (min_le_left _ _))
  have tri (p : S × ℝ) : |h p.1 p.2 - sm b s p.1 p.2| ≤ |h p.1 p.2 - a p.1 p.2| + A p := abs_sub_le _ _ _
  have mD : Measurable fun p : S × ℝ => |h p.1 p.2 - sm b s p.1 p.2| := (ch.meas.sub cc.meas).abs
  refine ⟨sm b s, _, _, _, _, _, p, 2 * C, Tc, cc, hic, hu, ?_, ?_⟩
  · refine (Mb.mono (D1.add MA) (mD.mul mw).aestronglyMeasurable (Eventually.of_forall fun p => mul_nonneg (abs_nonneg _) (w0 p)) (Eventually.of_forall fun p => ?_)).le (by linarith)
    exact (mul_le_mul_of_nonneg_right (tri p) (w0 p)).trans (le_of_eq (add_mul _ _ _))
  · have j1 := integral_mono (ch.int.sub cc.int).abs ((ch.int.sub cha.int).abs.add iab) tri
    have j2 := integral_add (ch.int.sub cha.int).abs iab
    simp only [Pi.add_apply, Pi.sub_apply] at j1 j2
    rw [j2] at j1
    have j3 : lg (2 * C) * ∫ p, A p ∂(π.prod g1) ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left (IA.trans (min_le_right _ _)) l0).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have j4 := mul_le_mul_of_nonneg_left j1 l0
    rw [mul_add] at j4
    linarith
end Full
