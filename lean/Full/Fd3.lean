import Full.Fd2
/-! **The estimate of the fast rule** has nearly the best alignment and is close to the fitted direction of the whole sample. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

theorem Sm.ex_le {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {A : ℕ → ∀ k, Set (Ω k)} (i : ℕ) (hA : ∀ j ≤ i, Sm F μ (A j)) : Sm F μ fun k => {ω | ∃ j ≤ i, ω ∈ A j k} := by
  induction i with
  | zero => exact (hA 0 le_rfl).mono (Eventually.of_forall fun k ω ⟨j, hj, h⟩ => by rwa [Nat.le_zero.mp hj] at h)
  | succ i ih =>
    refine ((ih fun j hj => hA j (hj.trans (Nat.le_succ i))).union (hA (i + 1) le_rfl)).mono (Eventually.of_forall fun k ω ⟨j, hj, h⟩ => ?_)
    rcases hj.lt_or_eq with h' | h'
    · exact Or.inl ⟨j, Nat.lt_succ_iff.mp h', h⟩
    · subst h'; exact Or.inr h

theorem lgn_lim : Tendsto lgn atTop atTop := tendsto_nat_ceil_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The alignment of an iterate, for the uniform direction. -/
theorem wtr_al (C : Cls f) [IsProbabilityMeasure (mlw f)] {P : ℝ} (E : Esy (mlw f) r P) (i : ℕ) (hP : ∀ m < i, azz (mlw f) r (m + 1) < P) (hδ : 0 < δ) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | δ ≤ |⟪wtr k.1 k.2 (i + 1) (rws z.2), z.1⟫ - azz (mlw f) r (i + 1)|} := by
  let V (k : ℕ × ℕ) : Set (Ed k.1 × (Fin k.2 → Ed k.1)) := {q | δ ≤ |⟪wtr k.1 k.2 (i + 1) q.2, q.1⟫ - azz (mlw f) r (i + 1)|}
  have mV (k : ℕ × ℕ) : MeasurableSet (V k) := by
    have m1 : Measurable fun q : Ed k.1 × (Fin k.2 → Ed k.1) => wtr k.1 k.2 (i + 1) q.2 := (wtr_meas _ _ _).comp measurable_snd
    exact measurableSet_le measurable_const ((m1.inner measurable_fst).sub_const _).abs
  exact jm_fix C mV E.r0 fun v hv => learn_align E C.dns hv i hP δ hδ

namespace Cls
variable (C : Cls f)
include C

/-- **The estimate has nearly the best alignment.** -/
theorem esv_good (H : Mx dU (U1 f) r p) (E : Esy (mlw f) r √p) (hδ : 0 < δ) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖esv k.1 k.2 (rws z.2)‖ = 1 ∧ √p - δ ≤ ⟪z.1, esv k.1 k.2 (rws z.2)⟫)} := by
  have pm := C.mlw_prob
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 : √p < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using H.uni.mem.2)
  set δ0 := min δ (√p / 2) with hδ0
  have d0 : 0 < δ0 := lt_min hδ (by positivity)
  have d1 : δ0 ≤ √p / 2 := min_le_right _ _
  have d2 : δ0 ≤ δ := min_le_left _ _
  have gp := C.risk_lt (c1 := √p - δ0) (c2 := √p - δ0 / 2) (by linarith) (by linarith) (by linarith)
  set g := (risk f (√p - δ0) - risk f (√p - δ0 / 2)) / 2 with hg
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨i, hi, hi2⟩ := E.lim sp s1 (show 0 < δ0 / 4 by positivity)
  have K := E.run i hi
  have a0 (j : ℕ) (hj : j ≤ i) : 0 < azz (mlw f) r (j + 1) := (K.W j hj).a0
  have ev (j : ℕ) (hj : j ≤ i) := wtr_al C E j (fun m hm => hi m (hm.trans_le hj)) (show 0 < min (azz (mlw f) r (j + 1) / 2) (δ0 / 4) from lt_min (half_pos (a0 j hj)) (by positivity))
  have ev2 := smp_cut C H.r0 (Sm.ex_le i ev)
  have V : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ∃ l ≤ lgn k.2, ‖cfd k.1 k.2 l (rws z.2)‖ = 1 ∧ Nat.sqrt k.2 * g ≤ |rcv k.1 k.2 l (rws z.2) - Nat.sqrt k.2 * risk f ⟪cfd k.1 k.2 l (rws z.2), z.1⟫|} := by
    refine Sm.of_le fun η hη => ?_
    filter_upwards [(Rg.snd (r := r)).eventually ((vbd_lim g0).eventually (gt_mem_nhds hη)), Rg.pos (l := r), H.nontriv] with q h2 h3 _
    exact (val_lst C (Nat.cast_pos.mp h3) g0.le).trans (ENNReal.ofReal_le_ofReal h2.le)
  have N : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ ‖z.1‖ = 1} := Sm.of_ev (H.nontriv.mono fun k _ => ae_iff.mp (smp_nm H.m.chan))
  refine ((ev2.union V).union N).mono ?_
  filter_upwards [Rg.pos (l := r), (lgn_lim.comp (Rg.snd (r := r))).eventually_ge_atTop (i + 1)] with k hk hl z hz
  by_contra hc
  simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not, not_exists, not_and, not_le] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  set X := rws z.2
  have e1 (j : ℕ) (hj : j ≤ i) : |⟪wtr k.1 (k.2 - Nat.sqrt k.2) (j + 1) (fst (Nat.sub_le _ _) X), z.1⟫ - azz (mlw f) r (j + 1)| < min (azz (mlw f) r (j + 1) / 2) (δ0 / 4) := c1 j hj
  have nz (j : ℕ) (hj : j ≤ i) : wtr k.1 (k.2 - Nat.sqrt k.2) (j + 1) (fst (Nat.sub_le _ _) X) ≠ 0 := fun h => by
    have a1 := (e1 j hj).trans_le (min_le_left _ _)
    rw [h, inner_zero_left, zero_sub, abs_neg, abs_of_pos (a0 j hj)] at a1
    linarith [a0 j hj]
  have ec : cfd k.1 k.2 (i + 1) X = wtr k.1 (k.2 - Nat.sqrt k.2) (i + 1) (fst (Nat.sub_le _ _) X) := by
    rw [cfd, if_pos]
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.mp hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' j1
    exact nz j' (by omega)
  have a2 := (abs_lt.mp ((e1 i le_rfl).trans_le (min_le_right _ _))).1
  have a3 : √p - δ0 / 2 ≤ ⟪z.1, cfd k.1 k.2 (i + 1) X⟫ := by rw [ec, real_inner_comm]; linarith
  obtain ⟨b1, b2⟩ := win_gd C (g := g) (c1 := √p - δ0) (c2 := √p - δ0 / 2) (by linarith) (by rw [hg]; linarith) c3 (Nat.cast_pos.mp hk) hl a3 (by linarith) c2
  exact hz ⟨b1, by linarith⟩

/-- **A rule with nearly the best alignment is close to the fitted direction.** -/
theorem near_good (H : Mx dU (U1 f) r p) {e : ∀ k : ℕ × ℕ, (Fin k.2 → Ed k.1) → Ed k.1} (me : ∀ k, Measurable (e k))
    (he : ∀ δ > 0, Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖e k (rws z.2)‖ = 1 ∧ √p - δ ≤ ⟪z.1, e k (rws z.2)⟫)}) (hδ : 0 < δ) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖e k (rws z.2)‖ = 1 ∧ ‖fitDir (U1 f) k.1 k.2 z.2‖ = 1 ∧ ‖e k (rws z.2) - fitDir (U1 f) k.1 k.2 z.2‖ ≤ δ)} := by
  have sp := Real.sqrt_pos.mpr H.p0
  set a := δ ^ 2 * √p / 4 with ha
  have a0 : 0 < a := by positivity
  have E2 := C.pred0 H (fun k x => e k (rws x)) (fun _ => (me _).comp rws_meas) a0
  have E3 := C.fit_near H a0
  refine (((he a a0).union E2).union E3).mono (Eventually.of_forall fun k z hz => ?_)
  by_contra hc
  obtain ⟨hc, c3⟩ := not_or.mp hc
  obtain ⟨c1, c2⟩ := not_or.mp hc
  obtain ⟨b1, b2⟩ := not_not.mp c1
  obtain ⟨b4, -⟩ := not_not.mp c3
  have b3 := not_lt.mp fun h => c2 ⟨b1, h⟩
  refine hz ⟨b1, b4, ?_⟩
  have b3 := (abs_le.mp b3).2
  rw [real_inner_comm] at b2
  have b5 : √p * (1 - ⟪e k (rws z.2), fitDir (U1 f) k.1 k.2 z.2⟫) ≤ √p * (δ ^ 2 / 2) := by
    rw [ha] at b2 b3; linarith
  have b6 := le_of_mul_le_mul_left b5 sp
  refine le_of_sq_le_sq ?_ hδ.le
  rw [norm_sub_sq_real, b1, b4]; linarith

/-- **The estimate of the fast rule is close to the fitted direction** of the whole sample. -/
theorem esv_near (H : Mx dU (U1 f) r p) (E : Esy (mlw f) r √p) (hδ : 0 < δ) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖esv k.1 k.2 (rws z.2)‖ = 1 ∧ ‖fitDir (U1 f) k.1 k.2 z.2‖ = 1 ∧ ‖esv k.1 k.2 (rws z.2) - fitDir (U1 f) k.1 k.2 z.2‖ ≤ δ)} :=
  C.near_good H (e := fun k => esv k.1 k.2) (fun _ => esv_meas _ _) (fun _ hδ => C.esv_good H E hδ) hδ
end Cls
end Full
