import Full.Model
/-! Proposition 8: the limit of the relative entropy per row. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}

/-- The objective of the entropy formula at ratio `λ = u²` and side strength `s`. -/
def Jp (F : ℝ → ℝ) (l s q : ℝ) : ℝ := F q + l / 2 * (q + Real.log (1 - q) + s * q)

theorem obj_scale (F : ℝ → ℝ) {n : ℝ} (hn : 0 < n) (d s q : ℝ) : obj d F n (s * d) q = n * Jp F (d / n) s q := by
  unfold obj Jp; field_simp

section
variable {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1))
include hc hm

theorem jp_cont (l s : ℝ) : ContinuousOn (Jp F l s) (Ico 0 1) := by
  unfold Jp
  refine (hc.mono Ico_subset_Icc_self).add (continuousOn_const.mul ((continuousOn_id.add ?_).add (continuousOn_const.mul continuousOn_id)))
  exact (continuousOn_const.sub continuousOn_id).log fun q hq => (sub_pos.mpr hq.2).ne'

/-- The objective has a maximizer. -/
theorem jp_max {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : ∃ p ∈ Ico (0:ℝ) 1, IsMaxOn (Jp F l s) (Ico 0 1) p := by
  set K := 2 / l * (F 1 - F 0) + 1 + s with hK
  have h01 := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have K0 : 0 < K := by
    have : 0 ≤ 2 / l * (F 1 - F 0) := mul_nonneg (by positivity) (sub_nonneg.mpr h01)
    linarith
  set θ := 1 - Real.exp (-K) with hθ
  have e1 : Real.exp (-K) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have t0 : 0 ≤ θ := by linarith
  have t1 : θ < 1 := by linarith [Real.exp_pos (-K)]
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, t0⟩ ((jp_cont hc hm l s).mono (Icc_subset_Ico_right t1))
  refine ⟨p, ⟨hp.1, hp.2.trans_lt t1⟩, fun q hq => ?_⟩
  rcases le_total q θ with h | h
  · exact hmax ⟨hq.1, h⟩
  · have h0 : Jp F l s 0 ≤ Jp F l s p := hmax ⟨le_rfl, t0⟩
    refine le_trans ?_ h0
    have h1 : Real.log (1 - q) ≤ -K := by
      rw [Real.log_le_iff_le_exp (by linarith [hq.2])]; linarith
    have h2 := hm ⟨hq.1, hq.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq.2.le
    have h3 : s * q ≤ s := mul_le_of_le_one_right hs hq.2.le
    have h4 : l / 2 * (q + Real.log (1 - q) + s * q) ≤ l / 2 * (1 + -K + s) := mul_le_mul_of_nonneg_left (by linarith [hq.2]) (by positivity)
    have h5 : l / 2 * (1 + -K + s) = -(F 1 - F 0) := by rw [hK]; field_simp; ring
    have h6 : Jp F l s 0 = F 0 := by simp [Jp]
    rw [h6]; unfold Jp; linarith

/-- The value of the variational problem. -/
theorem jp_sup {l s p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) (h : IsMaxOn (Jp F l s) (Ico 0 1) p) {n d : ℝ} (hn : 0 < n) (hl : d / n = l) :
    Us d F n (s * d) = n * Jp F l s p := by
  subst hl
  refine IsGreatest.csSup_eq ⟨⟨p, hp, obj_scale F hn d s p⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [obj_scale F hn]
  exact mul_le_mul_of_nonneg_left (h hq) hn.le

/-- Continuity of the value in the ratio. -/
theorem jp_lim {l s p : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (hp : p ∈ Ico (0:ℝ) 1) (h : IsMaxOn (Jp F l s) (Ico 0 1) p) {ι : Type*} {f : Filter ι} {n d : ι → ℝ}
    (hn : ∀ᶠ k in f, 0 < n k) (hd : Tendsto (fun k => d k / n k) f (𝓝 l)) :
    Tendsto (fun k => Us (d k) F (n k) (s * d k) / n k) f (𝓝 (Jp F l s p)) := by
  choose! q hq hqm using fun (a : ℝ) (ha : 0 < a) => jp_max hc hm ha hs
  set V : ℝ → ℝ := fun a => Jp F a s (q a) with hV
  have conv : ConvexOn ℝ (Ioi 0) V := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : 0 < a • x + b • y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
    set r := q (a • x + b • y) with hr
    have h1 : Jp F x s r ≤ V x := hqm x hx (hq _ hz)
    have h2 : Jp F y s r ≤ V y := hqm y hy (hq _ hz)
    have h3 : V (a • x + b • y) = a * Jp F x s r + b * Jp F y s r := by
      change Jp F (a • x + b • y) s r = _
      unfold Jp; simp only [smul_eq_mul]
      linear_combination (-(F r)) * hab
    rw [h3]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have cV : ContinuousAt V l := (conv.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds hl)
  have eV : V l = Jp F l s p := le_antisymm (h (hq l hl)) (hqm l hl hp)
  rw [← eV]
  refine (cV.tendsto.comp hd).congr' ?_
  filter_upwards [hn, hd.eventually (Ioi_mem_nhds hl)] with k hk hk'
  rw [jp_sup hc hm (hq _ hk') (hqm _ hk') hk rfl, mul_div_cancel_left₀ _ hk.ne']; rfl
end

/-- **Proposition 8, relative entropy.** For a channel of finite entropy, the relative entropy of `n` observed rows and the side
observation of strength `s` from the null law, divided by `n`, tends to the maximum of
`Ψ(q) + (u²/2)(q + log(1 - q) + s q)` over `0 ≤ q < 1`, when `d / n → u²`. -/
theorem entropy_limit (ch : Chan π h) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (hmax : IsMaxOn (Jp (Psi π h) (u ^ 2) s) (Ico 0 1) p) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2))) :
    Tendsto (fun k => (klDiv (obsLaw π h (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) s) (nullLaw π (EuclideanSpace ℝ (Fin (d k))) (n k))).toReal / n k)
      atTop (𝓝 (Jp (Psi π h) (u ^ 2) s p)) := by
  have u2 : 0 < u ^ 2 := by positivity
  have n0 : ∀ᶠ k in atTop, (0:ℝ) < n k := (hn.eventually_gt_atTop 0).mono fun k hk => Nat.cast_pos.mpr hk
  have hlow : ∀ᶠ k in atTop, u ^ 2 / 2 * n k ≤ d k := by
    filter_upwards [n0, hd.eventually (Ioi_mem_nhds (half_lt_self u2))] with k hk h1
    exact ((lt_div_iff₀ hk).mp h1).le
  have hup : ∀ᶠ k in atTop, (d k : ℝ) ≤ 2 * u ^ 2 * n k := by
    filter_upwards [n0, hd.eventually (Iio_mem_nhds (by linarith : u ^ 2 < 2 * u ^ 2))] with k hk h1
    exact ((div_lt_iff₀ hk).mp h1).le
  have dinf : Tendsto d atTop atTop := by
    have h1 : Tendsto (fun k => u ^ 2 / 2 * (n k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by positivity)
    exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hlow h1)
  have h1 := jp_lim ch.psi_cont ch.psi_mono u2 hs hp hmax n0 hd
  refine h1.congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D, hD⟩ := entropy ch (α := 2 / u ^ 2) (S₀ := s) (ε := ε / (4 * u ^ 2)) (by positivity) hs (by positivity)
  filter_upwards [n0, hlow, hup, dinf.eventually_ge_atTop (max D 1)] with k hk h2 h3 h4
  have d1 : 1 ≤ d k := (le_max_right _ _).trans h4
  have : Nonempty (Fin (d k)) := ⟨⟨0, d1⟩⟩
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d k))) = d k := by simp
  have h5 := hD (EuclideanSpace ℝ (Fin (d k))) (sphU _) sphU_sph sphU_rot (by rw [hf]; exact (le_max_left _ _).trans h4) (n k)
    (sst (EuclideanSpace ℝ (Fin (d k))) s)
    (by rw [hf, div_mul_eq_mul_div, le_div_iff₀ u2]; linarith) (by rw [sst_coe hs])
  rw [sst_coe hs, hf] at h5
  have h0 : 0 ≤ At ch (sphU (EuclideanSpace ℝ (Fin (d k)))) (n k) (sst (EuclideanSpace ℝ (Fin (d k))) s) := Ex.inf_nn _ _
  rw [obs_kl ch sphU_sph (n k) hs, ENNReal.toReal_ofReal h0, Real.dist_eq, Real.dist_eq, sub_zero, abs_abs, ← sub_div, abs_div,
    abs_of_pos hk, div_lt_iff₀ hk, abs_sub_comm]
  refine h5.trans_lt ?_
  have h6 : ε / (4 * u ^ 2) * d k ≤ ε / (4 * u ^ 2) * (2 * u ^ 2 * n k) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : ε / (4 * u ^ 2) * (2 * u ^ 2 * n k) = ε / 2 * n k := by field_simp; ring
  nlinarith [mul_pos hε hk]

end Full
