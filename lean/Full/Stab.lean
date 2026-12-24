import Full.Fin7
/-! Stability of the scalar maximizer and of the mean overlap when the entropy function changes a little. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1))
include hc hm

/-- Values away from the maximizer are uniformly smaller. -/
theorem Uni.gap {l p : ℝ} (hl : 0 < l) (h : Uni F l p) {ε : ℝ} (hε : 0 < ε) : ∃ g > 0, ∀ q ∈ Ico (0:ℝ) 1, ε ≤ |q - p| → Jp F l 0 q + g ≤ Jp F l 0 p := by
  set K := 2 / l * (F 1 - F 0 + 1) + 1 with hK
  have h01 := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  set θ := 1 - Real.exp (-K) with hθ
  have t1 : θ < 1 := by linarith [Real.exp_pos (-K)]
  have far : ∀ q ∈ Ico (0:ℝ) 1, θ < q → Jp F l 0 q + 1 ≤ Jp F l 0 p := by
    intro q hq hq'
    have a1 : Jp F l 0 0 ≤ Jp F l 0 p := h.max ⟨le_rfl, zero_lt_one⟩
    have a2 : Jp F l 0 0 = F 0 := by simp [Jp]
    have a3 := hm ⟨hq.1, hq.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq.2.le
    have a4 : Real.log (1 - q) ≤ -K := by
      have : 1 - q ≤ Real.exp (-K) := by rw [hθ] at hq'; linarith
      calc Real.log (1 - q) ≤ Real.log (Real.exp (-K)) := Real.log_le_log (by linarith [hq.2]) this
        _ = -K := Real.log_exp _
    have a5 : l / 2 * (q + Real.log (1 - q)) ≤ l / 2 * (1 - K) := mul_le_mul_of_nonneg_left (by linarith [hq.2]) (by positivity)
    have a6 : l / 2 * (1 - K) = -(F 1 - F 0 + 1) := by rw [hK]; field_simp; ring
    have a7 : Jp F l 0 q = F q + l / 2 * (q + Real.log (1 - q)) := by unfold Jp; ring
    rw [a7]; linarith
  set Z : Set ℝ := {q | q ∈ Icc 0 θ ∧ ε ≤ |q - p|} with hZ
  have cZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_le (f := fun _ : ℝ => ε) (g := fun q : ℝ => |q - p|) continuous_const (by fun_prop))
  have cJ : ContinuousOn (Jp F l 0) Z := (jp_cont hc hm l 0).mono fun q hq => ⟨hq.1.1, hq.1.2.trans_lt t1⟩
  have gap : ∃ g > 0, ∀ q ∈ Z, Jp F l 0 q + g ≤ Jp F l 0 p := by
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun q hq => by rw [h0] at hq; exact hq.elim⟩
    · obtain ⟨r, hr, hr'⟩ := cZ.exists_isMaxOn h0 cJ
      have hr1 : r ≠ p := fun e => by
        have := hr.2; rw [e, sub_self, abs_zero] at this; linarith
      exact ⟨Jp F l 0 p - Jp F l 0 r, sub_pos.mpr (h.lt r ⟨hr.1.1, hr.1.2.trans_lt t1⟩ hr1), fun q hq => by
        have : Jp F l 0 q ≤ Jp F l 0 r := hr' hq
        linarith⟩
  obtain ⟨g, g0, hg⟩ := gap
  refine ⟨min g 1, lt_min g0 one_pos, fun q hq hq' => ?_⟩
  rcases le_or_gt q θ with h1 | h1
  · linarith [hg q ⟨⟨hq.1, h1⟩, hq'⟩, min_le_left g 1]
  · linarith [far q hq h1, min_le_right g 1]

/-- **Stability of the maximizer.** -/
theorem Uni.stab {l p : ℝ} (hl : 0 < l) (h : Uni F l p) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ F' : ℝ → ℝ, (∀ q ∈ Icc (0:ℝ) 1, |F' q - F q| ≤ η) →
    ∀ q ∈ Ico (0:ℝ) 1, IsMaxOn (Jp F' l 0) (Ico 0 1) q → |q - p| < ε := by
  obtain ⟨g, g0, hg⟩ := Uni.gap hc hm hl h hε
  refine ⟨g / 3, by positivity, fun F' hF q hq hq' => ?_⟩
  by_contra hcon
  have a1 := hg q hq (not_lt.mp hcon)
  have a2 : Jp F' l 0 p ≤ Jp F' l 0 q := hq' h.mem
  have a3 := (abs_le.mp (hF q ⟨hq.1, hq.2.le⟩)).2
  have a4 := (abs_le.mp (hF p ⟨h.mem.1, h.mem.2.le⟩)).1
  unfold Jp at a1 a2
  linarith
end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {l p : ℝ}

theorem sst_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s s' : ℝ} (h0 : 0 ≤ s) (hs : s ≤ s') : ∃ t : ℝ≥0, sst E s' = sst E s + t :=
  ⟨sst E (s' - s), by rw [sst_add h0 (sub_nonneg.mpr hs), add_sub_cancel]⟩

/-- **The mean overlap for nearby channels.** The tolerance for the channel does not depend on the strength of the side observation. -/
theorem qt_near2 (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
    ∀ (S' : Type) [MeasurableSpace S'] (π' : Measure S') (h' : S' → ℝ → ℝ) (ch' : Chan π' h'), (∀ q ∈ Icc (0:ℝ) 1, |Psi π' h' q - Psi π h q| ≤ η) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l, |qt ch' (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) - p| ≤ ε := by
  obtain ⟨s1, ⟨η1, h1, H1⟩, s10⟩ := ((qt_near ch hl hu hε).and self_mem_nhdsWithin).exists
  have s10 : 0 < s1 := s10
  obtain ⟨η2, h2, H2⟩ := Uni.stab ch.psi_cont ch.psi_mono hl hu (half_pos hε)
  refine ⟨min η1 η2, lt_min h1 h2, fun S' _ π' h' ch' hn => ?_⟩
  have G1 := H1 S' π' h' ch' fun q hq => (hn q hq).trans (min_le_left _ _)
  obtain ⟨q', hq', mq, eq⟩ := jm_ex ch'.psi_cont ch'.psi_mono hl le_rfl
  have G2 := (abs_lt.mp (H2 (Psi π' h') (fun q hq => (hn q hq).trans (min_le_right _ _)) q' hq' mq)).1
  filter_upwards [Ioo_mem_nhdsGT s10] with s hs
  have s0 := hs.1
  have sl : 0 < s * l := by positivity
  have e0 : 0 < s * l * ε / 24 := by positivity
  have L (r : ℝ) (hr : 0 ≤ r) := Metric.tendsto_nhds.mp (At_lim ch' hl hr) (s * l * ε / 24) e0
  have lr : ∀ᶠ k in Rg l, |(k.1:ℝ) / k.2 - l| < l * ε / 8 := by
    have := Metric.tendsto_nhds.mp (Rg.ratio (l := l)) (l * ε / 8) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [G1, L 0 le_rfl, L s s0.le, lr, Rg.pos, (Rg.dim hl).eventually_ge_atTop 1] with k g1 k0 k1 k3 hk k4
  have d1 : 1 ≤ k.1 := by exact_mod_cast k4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hf := ed_dim k.1
  set E := Ed k.1
  set A : ℝ → ℝ := fun r => At ch' (sphU E) k.2 (sst E r) / k.2 with hA
  rw [Real.dist_eq] at k0 k1
  set q := qt ch' (sphU E) k.2 (sst E s) with hq
  have q0 : 0 ≤ q := qt_nn ch' sphU_sph _ _
  have q1 : q ≤ 1 := qt_le ch' sphU_sph _ _
  have up : q ≤ p + ε := by
    obtain ⟨t, ht⟩ := sst_mono (E := E) s0.le hs.2.le
    have := qt_mono ch' (sphU_sph (E := E)) k.2 (sst E s) t
    rw [← ht] at this
    linarith [(abs_le.mp g1).2]
  set ρ := (k.1:ℝ) / k.2 with hρ
  have hsd : ((sst E s : ℝ≥0) : ℝ) / k.2 = s * ρ := by rw [sst_coe s0.le, hf]; ring
  have lo : A s - A 0 ≤ s * ρ * q / 2 := by
    have := At_le ch' (sphU_sph (E := E)) k.2 (sst E 0) (sst E s)
    rw [sst_add le_rfl s0.le, zero_add] at this
    have h2 := div_le_div_of_nonneg_right this hk.le
    rw [add_div] at h2
    have e : ((sst E s : ℝ≥0) : ℝ) * q / 2 / k.2 = s * ρ * q / 2 := by rw [← hsd]; ring
    rw [e] at h2; simp only [hA]; linarith
  have k0' : |A 0 - Jm (Psi π' h') l 0| < s * l * ε / 24 := k0
  have k1' : |A s - Jm (Psi π' h') l s| < s * l * ε / 24 := k1
  rw [abs_lt] at k0' k1' k3
  have b1 : Jp (Psi π' h') l s q' ≤ Jm (Psi π' h') l s := jm_le hl.le s0.le hq' ch'.psi_mono
  have b2 : Jp (Psi π' h') l s q' = Jp (Psi π' h') l 0 q' + s * l / 2 * q' := by unfold Jp; ring
  have c1 : |s * (ρ - l) * q / 2| ≤ s * l * ε / 16 := by
    have : |ρ - l| * q ≤ l * ε / 8 * 1 := mul_le_mul (abs_lt.mpr k3).le q1 q0 (by positivity)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos s0, abs_of_nonneg q0, abs_two]
    nlinarith
  rw [abs_le] at c1
  have f3 : s * l / 2 * (p - ε / 2) ≤ s * l / 2 * q' := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have f2 : s * l / 2 * (p - ε) ≤ s * l / 2 * q := by nlinarith
  have f4 := le_of_mul_le_mul_left f2 (by positivity)
  rw [abs_le]; constructor <;> linarith

end Full
