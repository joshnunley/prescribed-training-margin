import Full.Rb1
/-! **Slack of the reference matrix**: the two Gaussian vectors. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Cost
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure (ℝ × ℝ)} {κ t r : ℝ}

/-- An event that holds for almost every entry holds for all entries of a list. -/
theorem all_ae {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ] {p : T → Prop} (hp : ∀ᵐ x ∂μ, p x) (n : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, p (x i) :=
  ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hp

theorem Sm.of_ae {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ∀ k, Set (Ω k)} (h : ∀ k, ∀ᵐ x ∂(μ k), x ∉ A k) : Sm F μ A := by
  have (k : ι) : μ k (A k) = 0 := by have := h k; rw [ae_iff] at this; simpa using this
  simp only [Sm, this]; exact tendsto_const_nhds

namespace Sc
variable (h : Sc ν)
include h

/-- **Slack for the two Gaussian vectors.** -/
theorem slackG (hr : 0 < r) (hD : Dk ν κ t < ENNReal.ofReal r) (hb : κ * √(1 + t ^ 2) * (∫ q, q.2 ∂ν) < t * ∫ q, q.2 * q.1 ∂ν) :
    ∃ η > 0, ∃ ε > 0, Sm (Rg r) (fun k : ℕ × ℕ => (Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1)))
      fun k => {q | ∃ ρ, ‖q.2‖ - ε * √(k.2:ℝ) ≤ ρ ∧ ρ ≤ ‖q.2‖ ∧ 0 ≤ ρ ∧ ∃ y ∈ Sv k.2, gvl (fun i => (q.1 i).1.2) (fun i => (q.1 i).2) (fun i => κ * √(1 + t ^ 2) - t * (q.1 i).1.1) ρ y < η * √(k.2:ℝ)} := by
  have := h.p2; have := h.prob
  obtain ⟨D0, d0, hD0⟩ := cost_lt.mp hD
  -- a measurable version of the displacement
  obtain ⟨D, mD, eD⟩ := d0.square.aestronglyMeasurable
  have mD := mD.measurable
  have D2 : MemLp D 2 (ν.prod g1) := d0.square.ae_eq eD
  have Dl : ∀ᵐ ω ∂(ν.prod g1), κ * √(1 + t ^ 2) - t * ω.1.1 - ω.2 ≤ D ω := by filter_upwards [d0.lower, eD] with ω a b; rw [← b]; exact a
  have Do : ∫ ω, Fo ω * D ω ∂(ν.prod g1) = 0 := by rw [← d0.orth]; exact integral_congr_ae (by filter_upwards [eD] with ω a; rw [a])
  have Dv : ∫ ω, D ω ^ 2 ∂(ν.prod g1) < r := by
    rw [ENNReal.ofReal_lt_ofReal_iff hr] at hD0
    refine lt_of_eq_of_lt (integral_congr_ae ?_) hD0
    filter_upwards [eD] with ω a; rw [a]
  set v := ∫ ω, D ω ^ 2 ∂(ν.prod g1)
  have v0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  set α := (√r - √v) / 4 with hα
  have α0 : 0 < α := by have := Real.sqrt_lt_sqrt v0 Dv; simp only [hα]; linarith
  -- the hurdle without noise
  have bm : MemLp (fun ω : (ℝ × ℝ) × ℝ => κ * √(1 + t ^ 2) - t * ω.1.1) 2 (ν.prod g1) := (memLp_const _).sub (h.zml.const_mul t)
  have Fb : ∫ ω, Fo ω * (κ * √(1 + t ^ 2) - t * ω.1.1) ∂(ν.prod g1) < 0 := by
    have a := h.fh κ t
    have e (ω : (ℝ × ℝ) × ℝ) : Fo ω * hur κ t ω = Fo ω * (κ * √(1 + t ^ 2) - t * ω.1.1) - Fo ω * ω.2 := by unfold hur; ring
    simp only [e] at a
    rw [integral_sub (ml_mul h.fml bm) (ml_mul h.fml h.nml), h.f_n, sub_zero] at a
    rw [a]; linarith
  set m := ∫ ω, Fo ω * (κ * √(1 + t ^ 2) - t * ω.1.1) ∂(ν.prod g1)
  set Eb := ∫ ω : (ℝ × ℝ) × ℝ, (κ * √(1 + t ^ 2) - t * ω.1.1) ^ 2 ∂(ν.prod g1)
  have Eb0 : 0 ≤ Eb := integral_nonneg fun _ => sq_nonneg _
  have a0 := h.f2_pos
  have e4 : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.2 ^ 2 ∂(ν.prod g1) = ∫ q, q.2 ^ 2 ∂ν := h.f_sq
  set a := ∫ q, q.2 ^ 2 ∂ν
  have q0 := Real.sqrt_pos.mpr a0
  set k0 := -m / √a / 2 with hk0
  have k00 : 0 < k0 := by have : 0 < -m := by linarith
                          positivity
  set L := √2 + (√r + 1) + √(Eb + 1) with hL
  have L0 : 0 < L := by positivity
  set r0 := k0 / (4 * L) with hr0
  have r00 : 0 < r0 := by positivity
  -- closeness of the averages
  obtain ⟨δ1, δ10, H1⟩ := Metric.eventually_nhds_iff.mp ((show ContinuousAt (fun p : ℝ × ℝ => -p.1 / √p.2) (m, a) from (continuousAt_fst.neg).div continuousAt_snd.sqrt q0.ne').eventually (lt_mem_nhds (show k0 < -m / √a by
    have : k0 * 2 = -m / √a := by rw [hk0]; ring
    linarith)))
  obtain ⟨δ2, δ20, H2⟩ := Metric.eventually_nhds_iff.mp ((show ContinuousAt (fun p : ℝ × ℝ × ℝ => (|p.1| + |p.2.1|) / √p.2.2) (0, 0, a) from
    ((by fun_prop : ContinuousAt (fun p : ℝ × ℝ × ℝ => |p.1| + |p.2.1|) (0, 0, a))).div (by fun_prop : ContinuousAt (fun p : ℝ × ℝ × ℝ => √p.2.2) (0, 0, a)) q0.ne').eventually
      (gt_mem_nhds (show (|(0:ℝ)| + |(0:ℝ)|) / √a < α * r0 / 2 by simp only [abs_zero, add_zero, zero_div]; positivity)))
  set δ := min (min δ1 δ2 / 2) 1 with hδ
  have δ0 : 0 < δ := by positivity
  have δ3 : δ < δ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left δ1 δ2])
  have δ4 : δ < δ2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right δ1 δ2])
  have L1 := lln (μ := ν.prod g1) (φ := fun ω => D ω ^ 2) (by fun_prop) (ml_sq D2) (show 0 < α ^ 2 by positivity)
  have L2 := lln (μ := ν.prod g1) (φ := fun ω => ω.1.2 * D ω) (by fun_prop) (ml_mul h.fml D2) δ0
  have L3 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) (by fun_prop) (ml_mul h.fml h.nml) δ0
  have L4 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) (by fun_prop) (ml_sq h.fml) δ0
  have L5 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => (κ * √(1 + t ^ 2) - t * ω.1.1) ^ 2) (by fun_prop) (ml_sq bm) one_pos
  have L6 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) (by fun_prop) (ml_sq h.nml) one_pos
  have L7 := lln (μ := ν.prod g1) (φ := fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * (κ * √(1 + t ^ 2) - t * ω.1.1)) (by fun_prop) (ml_mul h.fml bm) δ0
  have e2 : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.2 * D ω ∂(ν.prod g1) = 0 := Do
  have e3 : ∫ ω : (ℝ × ℝ) × ℝ, ω.1.2 * ω.2 ∂(ν.prod g1) = 0 := h.f_n
  have e6 : ∫ ω : (ℝ × ℝ) × ℝ, ω.2 ^ 2 ∂(ν.prod g1) = 1 := by
    have := integral_map (μ := ν.prod g1) h.snd_mp.measurable.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [h.snd_mp.map_eq, g1_sq] at this; exact this.symm
  simp only [e2, sub_zero] at L2
  simp only [e3, sub_zero] at L3
  simp only [e4] at L4
  simp only [e6] at L6
  have E8 := Sm.of_ae (F := Rg r) (μ := fun k : ℕ × ℕ => Measure.pi fun _ : Fin k.2 => ν.prod g1) (A := fun k => {x | ¬ ∀ i, 0 < (x i).1.2 ∧ κ * √(1 + t ^ 2) - t * (x i).1.1 - (x i).2 ≤ D (x i)})
    fun k => (all_ae (h.fpos.and Dl) k.2).mono fun x hx => not_not.mpr hx
  have mpx (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1))).map Prod.fst = Measure.pi fun _ : Fin k.2 => ν.prod g1 := (measurePreserving_fst (μ := Measure.pi fun _ : Fin k.2 => ν.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have mpy (k : ℕ × ℕ) : ((Measure.pi fun _ : Fin k.2 => ν.prod g1).prod (stdGaussian (Ed k.1))).map Prod.snd = stdGaussian (Ed k.1) := (measurePreserving_snd (μ := Measure.pi fun _ : Fin k.2 => ν.prod g1) (ν := stdGaussian (Ed k.1))).map_eq
  have F1 := (Sm.comp L1 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F2 := (Sm.comp L2 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F3 := (Sm.comp L3 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F4 := (Sm.comp L4 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F5 := (Sm.comp L5 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F6 := (Sm.comp L6 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F7 := (Sm.comp L7 (Rg.snd (r := r))).map (fun k => measurable_fst) mpx
  have F8 := E8.map (fun k => measurable_fst) mpx
  have F9 := (nmh hr (lt_min α0 one_pos)).map (fun k => measurable_snd) mpy
  refine ⟨min (α * r0 / 2) (k0 / 2), by positivity, α, α0, ?_⟩
  refine (((((((F1.union F2).union F3).union F4).union F5).union F6).union F7).union F8 |>.union F9).mono ?_
  filter_upwards [Rg.pos (l := r)] with k kp x hx
  by_contra hn
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩ := hn
  have n1 : |avr (fun ω => D ω ^ 2) x.1 - v| ≤ α ^ 2 := not_lt.mp n1
  have n2 : |avr (fun ω => ω.1.2 * D ω) x.1| ≤ δ := not_lt.mp n2
  have n3 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x.1| ≤ δ := not_lt.mp n3
  have n4 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x.1 - a| ≤ δ := not_lt.mp n4
  have n5 : |avr (fun ω : (ℝ × ℝ) × ℝ => (κ * √(1 + t ^ 2) - t * ω.1.1) ^ 2) x.1 - Eb| ≤ 1 := not_lt.mp n5
  have n6 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.2 ^ 2) x.1 - 1| ≤ 1 := not_lt.mp n6
  have n7 : |avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * (κ * √(1 + t ^ 2) - t * ω.1.1)) x.1 - m| ≤ δ := not_lt.mp n7
  have n8 : ∀ i, 0 < (x.1 i).1.2 ∧ κ * √(1 + t ^ 2) - t * (x.1 i).1.1 - (x.1 i).2 ≤ D (x.1 i) := not_not.mp n8
  have n9 : |‖x.2‖ / √(k.2:ℝ) - √r| ≤ min α 1 := not_lt.mp n9
  obtain ⟨ρ, ρ1, ρ2, ρ0, y, hy, hlt⟩ := hx
  have sn := Real.sqrt_pos.mpr kp
  have n91 := (abs_le.mp (n9.trans (min_le_left _ _))).1
  have n92 := (abs_le.mp (n9.trans (min_le_right _ _))).2
  refine absurd hlt (not_lt.mpr (gvl_low (α := α) (k := k0) (L := L) (r := r0) (D := fun i => D (x.1 i)) (by exact_mod_cast kp) (fun i => (n8 i).1) (fun i => (n8 i).2) ρ0 α0.le L0.le r00.le ?_ ?_ ?_ ?_ ?_ hy))
  · have b1 : √((∑ i, D (x.1 i) ^ 2) / k.2) ≤ √v + α := by
      refine (Real.sqrt_le_sqrt (show _ ≤ v + α ^ 2 by have := (abs_le.mp n1).2; unfold avr at this; linarith)).trans ?_
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have := Real.sq_sqrt v0
      nlinarith [mul_nonneg (Real.sqrt_nonneg v) α0.le]
    have b2 : ‖x.2‖ / √(k.2:ℝ) - α ≤ ρ / √(k.2:ℝ) := by
      rw [le_div_iff₀ sn, sub_mul, div_mul_cancel₀ _ sn.ne']; exact ρ1
    have b3 : 4 * α = √r - √v := by rw [hα]; ring
    linarith
  · have := H1 (y := (avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * (κ * √(1 + t ^ 2) - t * ω.1.1)) x.1, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x.1)) (max_lt (n7.trans_lt δ3) (n4.trans_lt δ3))
    exact this.le
  · refine add_le_add (add_le_add (Real.sqrt_le_sqrt ?_) ?_) (Real.sqrt_le_sqrt ?_)
    · have := (abs_le.mp n6).2; unfold avr at this; linarith
    · exact (div_le_div_of_nonneg_right ρ2 sn.le).trans (by linarith)
    · have := (abs_le.mp n5).2; unfold avr at this; linarith
  · have := H2 (y := (avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 * ω.2) x.1, avr (fun ω => ω.1.2 * D ω) x.1, avr (fun ω : (ℝ × ℝ) × ℝ => ω.1.2 ^ 2) x.1))
      (max_lt (by rw [Real.dist_eq, sub_zero]; exact n3.trans_lt δ4) (max_lt (by rw [Real.dist_eq, sub_zero]; exact n2.trans_lt δ4) (n4.trans_lt δ4)))
    exact this.le
  · rw [hr0]; refine le_of_eq ?_; field_simp; norm_num
end Sc
end Full
