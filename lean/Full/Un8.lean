import Full.Un7
/-! **The candidate is good with high probability**, on the whole sample. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

theorem dr_or (x : Ed d) : ‖dr x‖ = 1 ∨ dr x = 0 := by
  by_cases h : x = 0
  · right; rw [h, dr, smul_zero]
  · exact Or.inl (dr_norm h)

theorem sphU_fin (d : ℕ) : SFinite (sphU (Ed d)) := by unfold sphU; infer_instance

/-- The candidate as a function of `n` rows. -/
theorem cand_meas (k : ℕ) (hm : m ≤ n) : Measurable fun x : Fin n → Unit × Ed d => cnd (sphU (Ed d)) (sfu k) (fst hm (rws x)) := by
  have := sphU_fin d
  exact (cnd_meas (sfu_bdd k).meas _).comp ((fst_meas _).comp rws_meas)

/-- A mean over `m` rows computed on `n` rows. -/
theorem mean_fst [Nontrivial (Ed d)] (D : Dns f) (ch : Chan dU (U1 f)) (hm : m ≤ n) {c : (Fin m → Ed d) → Ed d} (mc : Measurable c) :
    ∫ z, ⟪z.1, c z.2⟫ ∂(jm D d m) = ∫ z, ⟪z.1, c (fst hm (rws z.2))⟫ ∂(smp dU (U1 f) d n) := by
  have T := (smp_jl D ch (d := d) m).comp (smp_fst ch (d := d) hm)
  have mG : Measurable fun z : Ed d × (Fin m → Ed d) => ⟪z.1, c z.2⟫ := measurable_fst.inner (mc.comp measurable_snd)
  have e1 := integral_map (μ := smp dU (U1 f) d n) T.measurable.aemeasurable (f := fun z : Ed d × (Fin m → Ed d) => ⟪z.1, c z.2⟫) mG.aestronglyMeasurable
  rw [T.map_eq] at e1
  exact e1

/-- **A good candidate with high probability.** -/
theorem Cls.cand_hp (C : Cls f) (H : Mx dU (U1 f) r p) (hδ : 0 < δ) (hη : 0 < η) : ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ ∀ᶠ q in Rg r, ∃ (m : ℕ) (hm : m ≤ q.2), (m : ℝ) ≤ (1 - ε) * q.2 ∧
    smp dU (U1 f) q.1 q.2 {z | ⟪z.1, cnd (sphU (Ed q.1)) (sfu k) (fst hm (rws z.2))⟫ < √p - δ} ≤ ENNReal.ofReal η := by
  obtain ⟨δ1, d0, h⟩ := C.mean_hp H hδ hη
  obtain ⟨k, ε, ε0, ε1, hk⟩ := C.cand_smp H d0
  refine ⟨k, ε, ε0, ε1, ?_⟩
  filter_upwards [h, hk, H.nontriv] with q h1 h2 _
  obtain ⟨m, m1, m2⟩ := h2
  have hm : m ≤ q.2 := by
    have : (m : ℝ) ≤ q.2 := m1.trans (by have : (0:ℝ) ≤ q.2 := Nat.cast_nonneg _; nlinarith)
    exact_mod_cast this
  refine ⟨m, hm, m1, h1 (fun x => cnd (sphU (Ed q.1)) (sfu k) (fst hm (rws x))) (cand_meas k hm) (fun x => dr_or _) ?_⟩
  exact m2.trans (mean_fst C.dns H.m.chan hm (by have := sphU_fin q.1; exact cnd_meas (sfu_bdd k).meas _)).le
end Full
