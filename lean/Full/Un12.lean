import Full.Un11
/-! **The winner of the validation** has nearly the best alignment and is close to the fitted direction. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}
namespace Cls
variable (C : Cls f)
include C

/-- Deterministic part: a good candidate and accurate error counts give a good winner. -/
theorem win_good {c1 c2 g : ℝ} (h12 : c1 < c2) (hg : risk f c2 + 2 * g ≤ risk f c1) {x : Fin n → Ed d} {v : Ed d} (hv : ‖v‖ = 1) (hn : 0 < n) {l : ℕ} (hl : l ≤ (n + 1) ^ 2)
    (hc : c2 ≤ ⟪v, cdl d n l x⟫) (c20 : 0 < c2) (hV : ∀ l ≤ (n + 1) ^ 2, ‖cdl d n l x‖ = 1 → |vsc d n l x - Nat.sqrt n * risk f ⟪cdl d n l x, v⟫| < Nat.sqrt n * g) :
    ‖est d n x‖ = 1 ∧ c1 ≤ ⟪v, est d n x⟫ := by
  have hs : (0:ℝ) < Nat.sqrt n := by exact_mod_cast Nat.sqrt_pos.mpr hn
  obtain ⟨w1, w2⟩ := win_spec d n x
  have := C.mlw_prob
  have r1 : risk f c1 ≤ 1 := measureReal_le_one
  have u : ‖cdl d n l x‖ = 1 := (dr_or _).resolve_right fun h => by
    have h : cdl d n l x = 0 := h
    rw [h, inner_zero_right] at hc; linarith
  have b := abs_real_inner_le_norm v (cdl d n l x)
  rw [hv, u, one_mul] at b
  have r2 : risk f ⟪cdl d n l x, v⟫ ≤ risk f c2 := by
    rw [real_inner_comm]
    rcases hc.eq_or_lt with e | e
    · rw [← e]
    · exact (C.risk_lt (by linarith) e (abs_le.mp b).2).le
  have a1 := (abs_lt.mp (hV l hl u)).2
  have a2 := w2 l hl
  have a3 : vsc d n (win d n x) x < Nat.sqrt n * (risk f c2 + g) := by nlinarith
  have ne : ‖est d n x‖ = 1 := (est_or d n x).resolve_right fun h => by
    rw [vsc_zero h] at a3
    have : (Nat.sqrt n : ℝ) * (risk f c2 + g) ≤ Nat.sqrt n * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      have a4 := (abs_nonneg _).trans_lt (hV l hl u)
      have : 0 < g := by nlinarith
      linarith
    linarith
  refine ⟨ne, ?_⟩
  by_contra! hh
  have b2 := abs_real_inner_le_norm v (est d n x)
  rw [hv, ne, one_mul] at b2
  have r3 : risk f c1 < risk f ⟪est d n x, v⟫ := by
    rw [real_inner_comm]; exact C.risk_lt (abs_le.mp b2).1 hh (h12.le.trans (hc.trans (abs_le.mp b).2))
  have a5 := (abs_lt.mp (hV _ w1 ne)).1
  have a5 : -(Nat.sqrt n * g) < vsc d n (win d n x) x - Nat.sqrt n * risk f ⟪est d n x, v⟫ := a5
  nlinarith

/-- **The winner has nearly the best alignment.** -/
theorem est_good (H : Mx dU (U1 f) r p) (hδ : 0 < δ) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖est k.1 k.2 (rws z.2)‖ = 1 ∧ √p - δ ≤ ⟪z.1, est k.1 k.2 (rws z.2)⟫)} := by
  have sp := Real.sqrt_pos.mpr H.p0
  have s1 := Real.sqrt_le_one.mpr H.uni.mem.2.le
  set δ0 := min δ (√p / 2) with hδ0
  have d0 : 0 < δ0 := lt_min hδ (by positivity)
  have d1 : δ0 ≤ √p / 2 := min_le_right _ _
  have gp := C.risk_lt (c1 := √p - δ0) (c2 := √p - δ0 / 2) (by linarith) (by linarith) (by linarith)
  set g := (risk f (√p - δ0) - risk f (√p - δ0 / 2)) / 2 with hg
  have g0 : 0 < g := by rw [hg]; linarith
  refine Sm.of_le fun η hη => ?_
  obtain ⟨k, ε, ε0, ε1, hk⟩ := C.cand_hp H (half_pos d0) (half_pos hη)
  have rows : Tendsto (fun q : ℕ × ℕ => q.2) (Rg r) atTop := tendsto_natCast_atTop_iff.mp Rg.rows
  filter_upwards [hk, rows.eventually ((vbd_lim g0).eventually (gt_mem_nhds (half_pos hη))), rows.eventually_ge_atTop (max k 1), Rg.rows.eventually_ge_atTop (1 / ε ^ 2), H.nontriv] with q h1 h2 h3 h4 _
  have hn : 0 < q.2 := (le_max_right _ _).trans h3
  obtain ⟨m, hm, m1, h5⟩ := h1
  have sq : (Nat.sqrt q.2 : ℝ) ≤ ε * q.2 := by
    have a1 : (Nat.sqrt q.2 : ℝ) ^ 2 ≤ q.2 := by exact_mod_cast Nat.sqrt_le' q.2
    have a2 : 1 ≤ ε ^ 2 * q.2 := by rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have a3 : (0:ℝ) ≤ q.2 := Nat.cast_nonneg _
    refine le_of_sq_le_sq (a1.trans ?_) (by positivity)
    nlinarith
  have hm' : m ≤ q.2 - Nat.sqrt q.2 := by
    have : (m : ℝ) + Nat.sqrt q.2 ≤ q.2 := by linarith
    have : m + Nat.sqrt q.2 ≤ q.2 := by exact_mod_cast this
    omega
  have hl : Nat.pair k m ≤ (q.2 + 1) ^ 2 := (Nat.pair_lt_max_add_one_sq k m).le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ (max_le ((le_max_left _ _).trans h3) hm)) 2)
  have := smp_prob H.m.chan q.1 q.2
  have nm := ae_iff.mp (smp_nm (d := q.1) (n := q.2) H.m.chan)
  have V := val_all C (d := q.1) hn g0.le
  refine (measure_mono (t := ({z | ⟪z.1, cnd (sphU (Ed q.1)) (sfu k) (fst hm (rws z.2))⟫ < √p - δ0 / 2} ∪
    {z | ∃ l ≤ (q.2 + 1) ^ 2, ‖cdl q.1 q.2 l (rws z.2)‖ = 1 ∧ Nat.sqrt q.2 * g ≤ |vsc q.1 q.2 l (rws z.2) - Nat.sqrt q.2 * risk f ⟪cdl q.1 q.2 l (rws z.2), z.1⟫|}) ∪ {z | ¬ ‖z.1‖ = 1}) fun z hz => ?_).trans ?_
  · by_contra hc
    simp only [mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt, not_exists, not_and, not_le] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    rw [← cdl_pair k hm hm'] at c1
    obtain ⟨b1, b2⟩ := C.win_good (g := g) (c1 := √p - δ0) (c2 := √p - δ0 / 2) (by linarith) (by rw [hg]; linarith) c3 hn hl c1 (by linarith) c2
    exact hz ⟨b1, by have : δ0 ≤ δ := min_le_left _ _
                     linarith⟩
  · refine (measure_union_le _ _).trans ?_
    rw [nm, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add h5 (V.trans (ENNReal.ofReal_le_ofReal h2.le))).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **The winner is close to the fitted direction.** -/
theorem est_near (H : Mx dU (U1 f) r p) (hδ : 0 < δ) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | ¬ (‖est k.1 k.2 (rws z.2)‖ = 1 ∧ ‖fitDir (U1 f) k.1 k.2 z.2‖ = 1 ∧ ‖est k.1 k.2 (rws z.2) - fitDir (U1 f) k.1 k.2 z.2‖ ≤ δ)} := by
  have sp := Real.sqrt_pos.mpr H.p0
  set a := δ ^ 2 * √p / 4 with ha
  have a0 : 0 < a := by positivity
  have E1 := C.est_good H a0
  have E2 := C.pred0 H (fun k x => est k.1 k.2 (rws x)) (fun k => (est_meas _ _).comp rws_meas) a0
  have E3 := C.fit_near H a0
  refine ((E1.union E2).union E3).mono (Eventually.of_forall fun k z hz => ?_)
  by_contra hc
  obtain ⟨hc, c3⟩ := not_or.mp hc
  obtain ⟨c1, c2⟩ := not_or.mp hc
  obtain ⟨b1, b2⟩ := not_not.mp c1
  obtain ⟨b4, -⟩ := not_not.mp c3
  have b3 := not_lt.mp fun h => c2 ⟨b1, h⟩
  refine hz ⟨b1, b4, ?_⟩
  have b3 := (abs_le.mp b3).2
  rw [real_inner_comm] at b2
  have b5 : √p * (1 - ⟪est k.1 k.2 (rws z.2), fitDir (U1 f) k.1 k.2 z.2⟫) ≤ √p * (δ ^ 2 / 2) := by
    rw [ha] at b2 b3; linarith
  have b6 := le_of_mul_le_mul_left b5 sp
  refine le_of_sq_le_sq ?_ hδ.le
  rw [norm_sub_sq_real, b1, b4]; linarith
end Cls
end Full
