import Full.LogLim
/-! The overlap of two posterior draws in the proportional limit, for a small side observation. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- Pairs of dimension and number of rows, with many rows and ratio near `l`. -/
def Rg (l : ℝ) : Filter (ℕ × ℕ) := comap (fun k : ℕ × ℕ => ((k.2 : ℝ), (k.1 : ℝ) / k.2)) (atTop ×ˢ 𝓝 l)

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

section
variable {l : ℝ}

theorem Rg.rows : Tendsto (fun k : ℕ × ℕ => (k.2 : ℝ)) (Rg l) atTop := tendsto_fst.comp tendsto_comap
theorem Rg.ratio : Tendsto (fun k : ℕ × ℕ => (k.1 : ℝ) / k.2) (Rg l) (𝓝 l) := tendsto_snd.comp tendsto_comap

theorem Rg.to {ι : Type*} {f : Filter ι} {d n : ι → ℕ} (hn : Tendsto n f atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) f (𝓝 l)) :
    Tendsto (fun k => (d k, n k)) f (Rg l) :=
  tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop.comp hn).prodMk hd)

theorem Rg.pos : ∀ᶠ k in Rg l, (0:ℝ) < k.2 := Rg.rows.eventually_gt_atTop 0

theorem Rg.low (hl : 0 < l) : ∀ᶠ k in Rg l, l / 2 * k.2 ≤ k.1 := by
  filter_upwards [Rg.pos, Rg.ratio.eventually (Ioi_mem_nhds (half_lt_self hl))] with k hk h1
  exact ((lt_div_iff₀ hk).mp h1).le

theorem Rg.up (hl : 0 < l) : ∀ᶠ k in Rg l, (k.1 : ℝ) ≤ 2 * l * k.2 := by
  filter_upwards [Rg.pos, Rg.ratio.eventually (Iio_mem_nhds (by linarith : l < 2 * l))] with k hk h1
  exact ((div_lt_iff₀ hk).mp h1).le

theorem Rg.dim (hl : 0 < l) : Tendsto (fun k : ℕ × ℕ => (k.1 : ℝ)) (Rg l) atTop :=
  tendsto_atTop_mono' _ (Rg.low hl) (Rg.rows.const_mul_atTop (by positivity))

theorem Rg.succ : Tendsto (fun k : ℕ × ℕ => (k.1, k.2 + 1)) (Rg l) (Rg l) := by
  refine tendsto_comap_iff.mpr (Tendsto.prodMk ?_ ?_)
  · simp only [Nat.cast_add, Nat.cast_one]; exact tendsto_atTop_add_const_right _ _ Rg.rows
  · have h1 : Tendsto (fun k : ℕ × ℕ => (k.2 : ℝ) / (k.2 + 1)) (Rg l) (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ × ℕ => ((k.2 : ℝ) + 1)⁻¹) (Rg l) (𝓝 0) := (tendsto_atTop_add_const_right _ 1 Rg.rows).inv_tendsto_atTop
      have h3 := h2.const_sub 1
      rw [sub_zero] at h3
      refine h3.congr fun k => ?_
      have : ((k.2 : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    have h4 := Rg.ratio (l := l).mul h1
    rw [mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [Rg.pos] with k hk
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp

end

section
variable {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1))

/-- The maximal value of the entropy objective. -/
def Jm (F : ℝ → ℝ) (l s : ℝ) : ℝ := Us l F 1 (s * l)

theorem jm_le {l s q : ℝ} (hl : 0 ≤ l) (hs : 0 ≤ s) (hq : q ∈ Ico (0:ℝ) 1) (hm : MonotoneOn F (Icc 0 1)) : Jp F l s q ≤ Jm F l s := by
  have := le_Us (d := l) (F := F) (n := 1) (t := s * l) hl hm zero_le_one (by positivity) hq
  refine le_trans (le_of_eq ?_) this
  unfold obj Jp; ring

/-- Uniqueness of the maximizer. -/
structure Uni (F : ℝ → ℝ) (l p : ℝ) : Prop where
  mem : p ∈ Ico (0:ℝ) 1
  lt : ∀ q ∈ Ico (0:ℝ) 1, q ≠ p → Jp F l 0 q < Jp F l 0 p

theorem Uni.max {l p : ℝ} (h : Uni F l p) : IsMaxOn (Jp F l 0) (Ico 0 1) p := fun q hq => by
  by_cases e : q = p
  · rw [e]; exact le_refl (Jp F l 0 p)
  · exact (h.lt q hq e).le

include hc hm

theorem jm_ex {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : ∃ q ∈ Ico (0:ℝ) 1, IsMaxOn (Jp F l s) (Ico 0 1) q ∧ Jm F l s = Jp F l s q := by
  obtain ⟨q, hq, h⟩ := jp_max hc hm hl hs
  refine ⟨q, hq, h, ?_⟩
  have := jp_sup hc hm hq h zero_lt_one (div_one l)
  rwa [one_mul] at this

/-- Maximizers for small side strength are close to the unique maximizer. -/
theorem Uni.near {l p : ℝ} (hl : 0 < l) (h : Uni F l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ q ∈ Ico (0:ℝ) 1, IsMaxOn (Jp F l s) (Ico 0 1) q → |q - p| < ε := by
  set K := 2 / l * (F 1 - F 0) + 2 with hK
  have h01 := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  set θ := 1 - Real.exp (-K) with hθ
  have t1 : θ < 1 := by linarith [Real.exp_pos (-K)]
  have in0 : ∀ s ∈ Ioo (0:ℝ) 1, ∀ q ∈ Ico (0:ℝ) 1, IsMaxOn (Jp F l s) (Ico 0 1) q → q ≤ θ := by
    intro s hs q hq hq'
    have a1 : Jp F l s 0 ≤ Jp F l s q := hq' ⟨le_rfl, zero_lt_one⟩
    have a2 : Jp F l s 0 = F 0 := by simp [Jp]
    rw [a2] at a1; unfold Jp at a1
    have a3 := hm ⟨hq.1, hq.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq.2.le
    have a4 : s * q ≤ 1 := mul_le_one₀ hs.2.le hq.1 hq.2.le
    have a5 : -K ≤ Real.log (1 - q) := by
      have : -(F 1 - F 0) ≤ l / 2 * (q + Real.log (1 - q) + s * q) := by linarith
      have b : -(2 / l * (F 1 - F 0)) ≤ q + Real.log (1 - q) + s * q := by
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / l)
        have e1 : 2 / l * (l / 2 * (q + Real.log (1 - q) + s * q)) = q + Real.log (1 - q) + s * q := by field_simp
        rw [e1] at this; linarith
      rw [hK]; linarith [hq.2]
    have a6 := Real.exp_le_exp.mpr a5
    rw [Real.exp_log (by linarith [hq.2])] at a6
    rw [hθ]; linarith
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
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (g / l) by positivity)] with s hs q hq hq'
  by_contra hcon
  rw [not_lt] at hcon
  have s1 : s < 1 := hs.2.trans_le (min_le_left _ _)
  have s2 : s * l < g := (lt_div_iff₀ hl).mp (hs.2.trans_le (min_le_right _ _))
  have b1 := hg q ⟨⟨hq.1, in0 s ⟨hs.1, s1⟩ q hq hq'⟩, hcon⟩
  have b2 : Jp F l s p ≤ Jp F l s q := hq' h.mem
  have b3 (q : ℝ) : Jp F l s q = Jp F l 0 q + l / 2 * (s * q) := by unfold Jp; ring
  rw [b3, b3] at b2
  have b4 : l / 2 * (s * q) ≤ s * l := by
    have := mul_le_mul_of_nonneg_left hq.2.le (mul_nonneg hs.1.le hl.le)
    nlinarith [mul_pos hs.1 hl]
  have b5 : 0 ≤ l / 2 * (s * p) := mul_nonneg (by positivity) (mul_nonneg hs.1.le h.mem.1)
  linarith

/-- Secants of the maximal value on both sides. -/
theorem Uni.sec {l p : ℝ} (hl : 0 < l) (h : Uni F l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    s * l / 2 * p ≤ Jm F l s - Jm F l 0 ∧ Jm F l (2 * s) - Jm F l s ≤ s * l / 2 * (p + ε) := by
  have t2 : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => 2 * s) (𝓝 0) (𝓝 (2 * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos two_pos (mem_Ioi.mp hs)
  filter_upwards [t2.eventually (Uni.near hc hm hl h hε), self_mem_nhdsWithin] with s hs s0
  have s0 : 0 < s := s0
  obtain ⟨q, hq, hq', e⟩ := jm_ex hc hm hl (by positivity : 0 ≤ 2 * s)
  obtain ⟨q0, hq0, hq0', e0⟩ := jm_ex hc hm hl le_rfl
  have b3 (s q : ℝ) : Jp F l s q = Jp F l 0 q + l / 2 * (s * q) := by unfold Jp; ring
  constructor
  · have h1 := jm_le hl.le s0.le h.mem hm
    have h2 : Jp F l 0 q0 ≤ Jp F l 0 p := h.max hq0
    rw [b3] at h1; rw [e0]; linarith
  · have h1 := jm_le hl.le s0.le hq hm
    have h2 := (abs_lt.mp (hs q hq hq')).2
    have h3 : s * l / 2 * q ≤ s * l / 2 * (p + ε) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [b3] at h1; rw [e, b3]; linarith

end

section
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {l p : ℝ}

theorem ed_dim (d : ℕ) : Module.finrank ℝ (Ed d) = d := finrank_euclideanSpace_fin

/-- Entropy after the rows in the proportional limit. -/
theorem At_lim (ch : Chan π h) (hl : 0 < l) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ × ℕ => At ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) / k.2) (Rg l) (𝓝 (Jm (Psi π h) l s)) := by
  obtain ⟨q, hq, hq', e⟩ := jm_ex ch.psi_cont ch.psi_mono hl hs
  rw [e]
  refine (jp_lim ch.psi_cont ch.psi_mono hl hs hq hq' Rg.pos Rg.ratio).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D, hD⟩ := entropy ch (α := 2 / l) (S₀ := s) (ε := ε / (4 * l)) (by positivity) hs (by positivity)
  filter_upwards [Rg.pos, Rg.low hl, Rg.up hl, (Rg.dim hl).eventually_ge_atTop (max (D:ℝ) 1)] with k hk h2 h3 h4
  have d1 : 1 ≤ k.1 := by exact_mod_cast (le_max_right _ _).trans h4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hf := ed_dim k.1
  have h5 := hD (Ed k.1) (sphU _) sphU_sph sphU_rot (by rw [hf]; exact_mod_cast (le_max_left _ _).trans h4) k.2 (sst (Ed k.1) s)
    (by rw [hf, div_mul_eq_mul_div, le_div_iff₀ hl]; linarith) (by rw [sst_coe hs])
  rw [sst_coe hs, hf] at h5
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_abs, ← sub_div, abs_div, abs_of_pos hk, div_lt_iff₀ hk, abs_sub_comm]
  refine h5.trans_lt ?_
  have h6 : ε / (4 * l) * k.1 ≤ ε / (4 * l) * (2 * l * k.2) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : ε / (4 * l) * (2 * l * k.2) = ε / 2 * k.2 := by field_simp; ring
  nlinarith [mul_pos hε hk]

theorem sst_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : sst E s + sst E r = sst E (s + r) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, sst_coe hs, sst_coe hr, sst_coe (add_nonneg hs hr)]; ring

theorem sst_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] : sst E 0 = 0 := by simp [sst]

/-- **The mean overlap** for a small side observation, for all channels with nearly the same scalar entropy function. -/
theorem qt_near (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ η > 0,
    ∀ (S' : Type) [MeasurableSpace S'] (π' : Measure S') (h' : S' → ℝ → ℝ) (ch' : Chan π' h'), (∀ q ∈ Icc (0:ℝ) 1, |Psi π' h' q - Psi π h q| ≤ η) →
      ∀ᶠ k in Rg l, |qt ch' (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) - p| ≤ ε := by
  filter_upwards [Uni.sec ch.psi_cont ch.psi_mono hl hu (half_pos hε), self_mem_nhdsWithin] with s hs s0
  have s0 : 0 < s := s0
  set η := s * l * ε / 24 with hη
  have η0 : 0 < η := by positivity
  refine ⟨η, η0, fun S' _ π' h' ch' hn => ?_⟩
  have nr {r : ℝ} (hr : 0 ≤ r) : |Jm (Psi π' h') l r - Jm (Psi π h) l r| ≤ η := by
    have a1 := Us_near (F := Psi π' h') (F' := Psi π h) hl.le ch.psi_mono zero_le_one (by positivity : 0 ≤ r * l) fun q hq => hn q hq
    have a2 := Us_near (F := Psi π h) (F' := Psi π' h') hl.le ch'.psi_mono zero_le_one (by positivity : 0 ≤ r * l) fun q hq => (abs_sub_comm _ _).trans_le (hn q hq)
    rw [one_mul] at a1 a2
    unfold Jm; rw [abs_le]; constructor <;> linarith
  have L (r : ℝ) (hr : 0 ≤ r) := Metric.tendsto_nhds.mp (At_lim ch' hl hr) η η0
  have lr : ∀ᶠ k in Rg l, |(k.1:ℝ) / k.2 - l| < l * ε / 8 := by
    have := Metric.tendsto_nhds.mp (Rg.ratio (l := l)) (l * ε / 8) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [L 0 le_rfl, L s s0.le, L (2 * s) (by positivity), lr, Rg.pos, (Rg.dim hl).eventually_ge_atTop 1] with k k0 k1 k2 k3 hk k4
  have d1 : 1 ≤ k.1 := by exact_mod_cast k4
  have : Nonempty (Fin k.1) := ⟨⟨0, d1⟩⟩
  have hf := ed_dim k.1
  set E := Ed k.1
  set A : ℝ → ℝ := fun r => At ch' (sphU E) k.2 (sst E r) / k.2 with hA
  rw [Real.dist_eq] at k0 k1 k2
  set q := qt ch' (sphU E) k.2 (sst E s) with hq
  have q0 : 0 ≤ q := qt_nn ch' sphU_sph _ _
  have q1 : q ≤ 1 := qt_le ch' sphU_sph _ _
  set ρ := (k.1:ℝ) / k.2 with hρ
  have hsd : ((sst E s : ℝ≥0) : ℝ) / k.2 = s * ρ := by rw [sst_coe s0.le, hf]; ring
  have up : s * ρ * q / 2 ≤ A (2 * s) - A s := by
    have := At_ge ch' (sphU_sph (E := E)) k.2 (sst E s) (sst E s)
    rw [sst_add s0.le s0.le, ← two_mul] at this
    have h2 := div_le_div_of_nonneg_right this hk.le
    rw [add_div] at h2
    have e : ((sst E s : ℝ≥0) : ℝ) * q / 2 / k.2 = s * ρ * q / 2 := by rw [← hsd]; ring
    rw [e] at h2; simp only [hA]; linarith
  have lo : A s - A 0 ≤ s * ρ * q / 2 := by
    have := At_le ch' (sphU_sph (E := E)) k.2 (sst E 0) (sst E s)
    rw [sst_add le_rfl s0.le, zero_add] at this
    have h2 := div_le_div_of_nonneg_right this hk.le
    rw [add_div] at h2
    have e : ((sst E s : ℝ≥0) : ℝ) * q / 2 / k.2 = s * ρ * q / 2 := by rw [← hsd]; ring
    rw [e] at h2; simp only [hA]; linarith
  have n0 := nr (le_refl 0)
  have n1 := nr s0.le
  have n2 := nr (by positivity : 0 ≤ 2 * s)
  have k0' : |A 0 - Jm (Psi π' h') l 0| < η := k0
  have k1' : |A s - Jm (Psi π' h') l s| < η := k1
  have k2' : |A (2 * s) - Jm (Psi π' h') l (2 * s)| < η := k2
  rw [abs_lt] at k0' k1' k2' k3
  rw [abs_le] at n0 n1 n2
  have c1 : |s * (ρ - l) * q / 2| ≤ s * l * ε / 16 := by
    have : |ρ - l| * q ≤ l * ε / 8 * 1 := mul_le_mul (abs_lt.mpr k3).le q1 q0 (by positivity)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos s0, abs_of_nonneg q0, abs_two]
    nlinarith
  rw [abs_le] at c1
  have hsl : 0 < s * l := by positivity
  have e4 : 4 * η = s * l * ε / 6 := by rw [hη]; ring
  have f1 : s * l / 2 * q ≤ s * l / 2 * (p + ε) := by nlinarith [hs.2]
  have f2 : s * l / 2 * (p - ε) ≤ s * l / 2 * q := by nlinarith [hs.1]
  rw [abs_le]
  constructor
  · linarith [le_of_mul_le_mul_left f2 (by positivity)]
  · linarith [le_of_mul_le_mul_left f1 (by positivity)]

end

end Full
