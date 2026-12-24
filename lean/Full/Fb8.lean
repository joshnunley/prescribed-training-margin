import Full.Fb7
/-! **Alignments of the iteration on the data** for a consistent score rule, and the limit of the scalar recursion. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r P : ℝ} {i m : ℕ}

theorem Kr.slm (K : Kr ν r i) (H : Esy ν r P) : Slm ν r (Phz ν r) (Qzz ν r) (azz ν r) (lzz ν r) (Dzz ν r) (gzz ν r) (i + 1) where
  r0 := H.r0
  G2 := H.L2.comp_measurePreserving measurePreserving_fst
  X2 := xi_ml2
  mΦ j hj := (K.G j (Nat.lt_succ_iff.mp hj)).mΦ
  LΦ j hj := (K.G j (Nat.lt_succ_iff.mp hj)).LΦ
  mQ j hj := (K.G j (Nat.lt_succ_iff.mp hj)).mQ
  LQ j hj := (K.G j (Nat.lt_succ_iff.mp hj)).LQ
  on j hj m hm := by
    rcases lt_trichotomy j m with h | h | h
    · rw [if_neg h.ne, ← (K.G m (Nat.lt_succ_iff.mp hm)).on j h]; exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    · subst h; rw [if_pos rfl]; exact (K.G j (Nat.lt_succ_iff.mp hj)).nq
    · rw [if_neg h.ne']; exact (K.G j (Nat.lt_succ_iff.mp hj)).on m h
  ex j hj := (K.G j (Nat.lt_succ_iff.mp hj)).ex
  cp j hj := (K.G j (Nat.lt_succ_iff.mp hj)).cp
  qx j hj k hk := src_zero (K.G j (Nat.lt_succ_iff.mp hj)).mQ (K.G j (Nat.lt_succ_iff.mp hj)).LQ ((K.G j (Nat.lt_succ_iff.mp hj)).uQ k hk)
  st j hj k hk := by
    cases j with
    | zero => omega
    | succ j =>
      have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => azz ν r (j + 1) * x) (by fun_prop)
      rw [Phz_succ, lzz_succ]
      exact (src_stein H.L2 (K.W j (by omega)).q0 hk).trans (mul_comm _ _)
  Dp j hj := K.D0 j (Nat.lt_succ_iff.mp hj)
  De j hj := by rw [K.D2 j (Nat.lt_succ_iff.mp hj), (K.G j (Nat.lt_succ_iff.mp hj)).pr]
  a0 := azz_zero
  as j _ := azz_succ j
  gs j _ k hk := gzz_succ hk

/-- A score rule that is consistent for every alignment. -/
def Scons (ν : Measure ℝ) (r : ℝ) (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) : Prop :=
  ∀ c, 0 < c → c < 1 → ∀ B : Src → ℝ, Measurable B → (∀ F : ℝ → ℝ, Measurable F → (Integrable (fun x => F (B x)) (rwm ν) ↔ Integrable (fun p => F (Bsc c (1 - c ^ 2) p)) (ν.prod g1)) ∧
    ∫ x, F (B x) ∂(rwm ν) = ∫ p, F (Bsc c (1 - c ^ 2) p) ∂(ν.prod g1)) → Srl ν r S (phs ν c) (phd ν c) B (1 - c ^ 2)

/-- **The alignment of iterate `i + 1`** converges to the scalar recursion. -/
theorem Esy.align {f : ℝ → ℝ} [IsProbabilityMeasure (mlw f)] (H : Esy (mlw f) r P) (D : Dns f) {S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ} (mS : ∀ k, Measurable (S k)) (hS : Scons (mlw f) r S)
    {v : ∀ k : ℕ × ℕ, Ed k.1} (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (i : ℕ) (hP : ∀ m < i, azz (mlw f) r (m + 1) < P) :
    TP (Rg r) (fun k : ℕ × ℕ => Measure.pi fun _ : Fin k.2 => rlw f (v k)) (fun k X => ⟪(mpi (S k) ((k.1:ℝ) / k.2) X (i + 1)).1, v k⟫) (azz (mlw f) r (i + 1)) := by
  have K := H.run i hP
  refine (K.slm H).data D rfl hv mS Phz_zero lzz_zero (fun j hj => ⟨phs (mlw f) (azz (mlw f) r (j + 1)), phd (mlw f) (azz (mlw f) r (j + 1)), ?_, Phz_succ j, lzz_succ j⟩) (Nat.lt_succ_self i)
  have W := K.W j (by omega)
  have e : r * (∫ x, Phz (mlw f) r j x * Phz (mlw f) r j x ∂(rwm (mlw f))) / Dzz (mlw f) r j ^ 2 = 1 - azz (mlw f) r (j + 1) ^ 2 := by
    have d2 := K.D2 j (by omega)
    have d0 := K.D0 j (by omega)
    rw [azz_succ, div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (pow_pos d0 2).ne', d2]; ring
  rw [e]
  exact hS _ W.a0 W.a1 _ (Bfi_meas _ _ _) fun F mF => Bfi_int W.gg (F := fun p => F p.2) (by fun_prop)

/-- The score depends continuously on the alignment. -/
theorem phs_cont {c x : ℝ} (c0 : 0 < c) (c1 : c < 1) : ContinuousAt (fun p : ℝ × ℝ => phs ν p.1 p.2) (c, x) := by
  have q0 : 0 < 1 - c ^ 2 := by nlinarith
  have hq : ContinuousAt (fun p : ℝ × ℝ => 1 - p.1 ^ 2) (c, x) := by fun_prop
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, x), (1 - c ^ 2) / 2 < 1 - p.1 ^ 2 := hq.eventually (lt_mem_nhds (by linarith : (1 - c ^ 2) / 2 < 1 - c ^ 2))
  have m (p : ℝ × ℝ) : AEMeasurable (fun x => p.1 * x) ν := by fun_prop
  have e0 (p : ℝ × ℝ) : zm0 (ν.map fun x => p.1 * x) (1 - p.1 ^ 2) p.2 = ∫ y, gex (1 - p.1 ^ 2) (p.2 - p.1 * y) ∂ν := integral_map (m p) (by have := gex_cont (1 - p.1 ^ 2); fun_prop)
  have e1 (p : ℝ × ℝ) : zm1 (ν.map fun x => p.1 * x) (1 - p.1 ^ 2) p.2 = ∫ y, -((p.2 - p.1 * y) / (1 - p.1 ^ 2)) * gex (1 - p.1 ^ 2) (p.2 - p.1 * y) ∂ν := integral_map (m p) (by have := gex_cont (1 - p.1 ^ 2); fun_prop)
  have ge (y : ℝ) : ContinuousAt (fun p : ℝ × ℝ => gex (1 - p.1 ^ 2) (p.2 - p.1 * y)) (c, x) := by
    unfold gex
    refine Real.continuous_exp.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using q0.ne'))
  have k0 : ContinuousAt (fun p : ℝ × ℝ => ∫ y, gex (1 - p.1 ^ 2) (p.2 - p.1 * y) ∂ν) (c, x) := by
    refine continuousAt_of_dominated (bound := fun _ => 1) (Eventually.of_forall fun p => by have := gex_cont (1 - p.1 ^ 2); fun_prop) (ev.mono fun p hp => Eventually.of_forall fun y => ?_) (integrable_const _) (Eventually.of_forall ge)
    rw [Real.norm_of_nonneg (gex_pos _ _).le]; exact gex_le (by linarith) _
  have k1 : ContinuousAt (fun p : ℝ × ℝ => ∫ y, -((p.2 - p.1 * y) / (1 - p.1 ^ 2)) * gex (1 - p.1 ^ 2) (p.2 - p.1 * y) ∂ν) (c, x) := by
    refine continuousAt_of_dominated (bound := fun _ => 1 + 2 / ((1 - c ^ 2) / 2)) (Eventually.of_forall fun p => by have := gex_cont (1 - p.1 ^ 2); fun_prop) (ev.mono fun p hp => Eventually.of_forall fun y => ?_) (integrable_const _)
      (Eventually.of_forall fun y => (ContinuousAt.div (by fun_prop) hq (by simpa using q0.ne')).neg.mul (ge y))
    refine (gex_b1 (by linarith) _).trans (add_le_add_right ?_ 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hp.le
  have z : ∫ y, gex (1 - c ^ 2) (x - c * y) ∂ν ≠ 0 := by
    have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
    have h := zm0_pos (M := ν.map fun x => c * x) q0 x
    rw [e0 (c, x)] at h; exact h.ne'
  have h := continuousAt_snd.add (k1.div k0 z) (f := fun p : ℝ × ℝ => p.2)
  refine h.congr (Eventually.of_forall fun p => ?_)
  change _ = msc _ _ _
  rw [msc, e0, e1]; rfl

theorem Ihc_lint {c : ℝ} (hν : MemLp (fun x : ℝ => x) 2 ν) (c0 : 0 < c) (c1 : c < 1) : ∫⁻ p, ENNReal.ofReal (phs ν c (Bsc c (1 - c ^ 2) p) ^ 2) ∂(ν.prod g1) = ENNReal.ofReal (Ihc ν c) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have q0 : 0 < 1 - c ^ 2 := by nlinarith
  have h : MemLp (fun p => phs ν c (Bsc c (1 - c ^ 2) p)) 2 (ν.prod g1) := msc_L2 q0 (Bsc_meas hν _ _) (Bsc_L2 hν _ _)
  exact (ofReal_integral_eq_lintegral_ofReal h.integrable_sq (Eventually.of_forall fun p => sq_nonneg _)).symm

/-- The second moment is lower semicontinuous. -/
theorem Ihc_low {c : ℕ → ℝ} {L b : ℝ} (hν : MemLp (fun x : ℝ => x) 2 ν) (h0 : ∀ n, 0 < c n ∧ c n < 1) (L0 : 0 < L) (L1 : L < 1) (hc : Tendsto c atTop (𝓝 L)) (hb : Tendsto (fun n => Ihc ν (c n)) atTop (𝓝 b)) : Ihc ν L ≤ b := by
  have b0 : 0 ≤ b := ge_of_tendsto' hb fun n => integral_nonneg fun p => sq_nonneg _
  have m (c : ℝ) (c0 : 0 < c) (c1 : c < 1) : Measurable fun p => ENNReal.ofReal (phs ν c (Bsc c (1 - c ^ 2) p) ^ 2) := by
    have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
    have cp : Measurable (phs ν c) := (msc_cont (by nlinarith)).measurable
    have := Bsc_meas hν c (1 - c ^ 2)
    fun_prop
  have F := lintegral_liminf_le (μ := ν.prod g1) (u := atTop) fun n => m (c n) (h0 n).1 (h0 n).2
  have e (p : ℝ × ℝ) : liminf (fun n => ENNReal.ofReal (phs ν (c n) (Bsc (c n) (1 - c n ^ 2) p) ^ 2)) atTop = ENNReal.ofReal (phs ν L (Bsc L (1 - L ^ 2) p) ^ 2) := by
    have t1 : Tendsto (fun n => Bsc (c n) (1 - c n ^ 2) p) atTop (𝓝 (Bsc L (1 - L ^ 2) p)) := by
      have : Continuous fun c : ℝ => Bsc c (1 - c ^ 2) p := by unfold Bsc; fun_prop
      exact (this.tendsto L).comp hc
    exact ((ENNReal.tendsto_ofReal (((phs_cont (ν := ν) L0 L1).tendsto.comp (hc.prodMk_nhds t1)).pow 2))).liminf_eq
  simp only [e, Ihc_lint hν L0 L1, fun n => Ihc_lint hν (h0 n).1 (h0 n).2] at F
  rw [(ENNReal.tendsto_ofReal hb).liminf_eq] at F
  exact (ENNReal.ofReal_le_ofReal_iff b0).mp F

/-- **The recursion comes close to the fixed point.** -/
theorem Esy.lim (H : Esy ν r P) (P0 : 0 < P) (P1 : P < 1) {ε : ℝ} (hε : 0 < ε) : ∃ i, (∀ m < i, azz ν r (m + 1) < P) ∧ P - ε < azz ν r (i + 1) := by
  classical
  by_cases h : ∃ i, P - ε < azz ν r (i + 1)
  · refine ⟨Nat.find h, fun m hm => ?_, Nat.find_spec h⟩
    have := Nat.find_min h hm
    linarith
  · exfalso
    push Not at h
    have lt (m : ℕ) : azz ν r (m + 1) < P := by linarith [h m]
    have K (i : ℕ) := H.run i fun m _ => lt m
    have a0 (i : ℕ) := ((K i).W i le_rfl).a0
    have rc (i : ℕ) := asq H.r0 H.m0 H.L2 ((K (i + 1)).G (i + 1) le_rfl) ((K i).W i le_rfl)
    have mono : Monotone fun i => azz ν r (i + 1) := monotone_nat_of_le_succ fun i => (lt_of_pow_lt_pow_left₀ 2 (a0 (i + 1)).le (by rw [(rc i).1]; exact H.es _ (a0 i) (lt i))).le
    have bd : BddAbove (range fun i => azz ν r (i + 1)) := ⟨P - ε, by rintro _ ⟨i, rfl⟩; exact h i⟩
    have T := tendsto_atTop_ciSup mono bd
    set L := ⨆ i, azz ν r (i + 1) with hL
    have L0 : 0 < L := lt_of_lt_of_le (a0 0) (le_ciSup bd 0)
    have LP : L < P := lt_of_le_of_lt (ciSup_le h) (by linarith)
    have L1 := LP.trans P1
    have T2 : Tendsto (fun i => azz ν r (i + 2)) atTop (𝓝 L) := T.comp (tendsto_add_atTop_nat 1)
    have q0 : 0 < 1 - L ^ 2 := by nlinarith
    have eI (i : ℕ) : Ihc ν (azz ν r (i + 1)) = azz ν r (i + 1) ^ 2 * (r * azz ν r (i + 2) ^ 2 / (1 - azz ν r (i + 2) ^ 2)) := by
      obtain ⟨h1, h2⟩ := rc i
      have := a0 i
      have r0 := H.r0
      rw [h1]
      set I := Ihc ν (azz ν r (i + 1))
      have e : 1 - I / azz ν r (i + 1) ^ 2 / (I / azz ν r (i + 1) ^ 2 + r) = r / (I / azz ν r (i + 1) ^ 2 + r) := by field_simp; ring
      rw [e]; field_simp
    have T3 : Tendsto (fun i => Ihc ν (azz ν r (i + 1))) atTop (𝓝 (L ^ 2 * (r * L ^ 2 / (1 - L ^ 2)))) := by
      simp only [eI]
      exact (T.pow 2).mul (((T2.pow 2).const_mul r).div (tendsto_const_nhds.sub (T2.pow 2)) q0.ne')
    have I1 := Ihc_low H.L2 (fun n => ⟨a0 n, (lt n).trans P1⟩) L0 L1 T T3
    have es := H.es L L0 LP
    have I2 : Ihc ν L / L ^ 2 ≤ r * L ^ 2 / (1 - L ^ 2) := by rw [div_le_iff₀ (by positivity)]; linarith
    have I3 : 0 ≤ Ihc ν L / L ^ 2 := div_nonneg (integral_nonneg fun p => sq_nonneg _) (sq_nonneg _)
    rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos I3 H.r0)] at es
    rw [le_div_iff₀ q0] at I2
    nlinarith
end Full
