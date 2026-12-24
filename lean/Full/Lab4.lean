import Full.Lab3
/-! **Theorem 2 for labelled samples**: infeasible margins, the largest margin, the unrestricted optimum and the cost of a margin. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {p r ε κ κ' c t η : ℝ} {d n : ℕ}

theorem rws_cont : Continuous (rws : (Fin n → Unit × Ed d) → _) := by unfold rws; fun_prop

namespace Cls
variable (C : Cls f)
include C

/-- Events of the signed rows. -/
theorem row_ev (H : Mx dU (U1 f) r p) {A : ∀ k : ℕ × ℕ, Set (Fin k.2 → Unit × Ed k.1)} (hA : Sm (Rg r) (fun k : ℕ × ℕ => dta dU (U1 f) k.1 k.2) A) (mA : ∀ k, MeasurableSet (A k)) (iA : ∀ k O x, rts O x ∈ A k ↔ x ∈ A k)
    {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | uns z ∈ A (d k, n k)}) atTop (𝓝 0) := by
  have hg := Rg.seq hn hd
  refine Tendsto.congr' ((hg.eventually H.nontriv).mono fun k hk => ?_) (Sm.comp hA hg)
  have e := C.fix_lab (A := {q : Ed (d k) × (Fin (n k) → Unit × Ed (d k)) | q.2 ∈ A (d k, n k)}) (measurable_snd (mA (d k, n k))) (fun O _ x => iA (d k, n k) O x) (hv k)
  exact (Measure.map_apply measurable_snd (mA (d k, n k))).trans e.symm

theorem no_unit (H : Mx dU (U1 f) r p) (hf : ∀ c ∈ Icc (-1:ℝ) 1, forb (zfl dU (U1 f) p) r κ c) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn κ w z}) atTop (𝓝 0) := by
  have E := C.row_ev H (H.all_dir (C.sc H.p0 H.uni.mem.2) hf) (fun k => ?_) (fun k O x => ?_) hn hd v hv
  · refine E.congr fun k => congrArg _ ?_
    ext z
    exact exists_congr fun w => (mt_uns w z).symm
  · have a := (ex_closed (d := k.1) (n := k.2) κ (K := univ) isClosed_univ).preimage (f := fun x : Fin k.2 → Unit × Ed k.1 => (rws x, (0 : Ed k.1))) (rws_cont.prodMk continuous_const)
    convert a.measurableSet using 1
    ext x
    exact exists_congr fun w => and_congr_right fun _ => (and_iff_left (mem_univ _)).symm
  · constructor
    · rintro ⟨w, a, b⟩
      refine ⟨O.symm w, by rw [O.symm.norm_map, a], fun i => ?_⟩
      have := b i
      rw [← O.symm.inner_map_map] at this
      exact this.trans_eq (by change ⟪O.symm (O (rws x i)), _⟫ = _; rw [O.symm_apply_apply])
    · rintro ⟨w, a, b⟩
      exact ⟨O w, by rw [O.norm_map, a], fun i => (b i).trans_eq (O.inner_map_map _ _).symm⟩

/-- **Theorem 2, infeasible margins.** Above `κ_*` no linear classifier meets the margin. -/
theorem infeasible (H : Mx dU (U1 f) r p) (hk : kst (zfl dU (U1 f) p) r < κ) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn κ w z}) atTop (𝓝 0) :=
  C.no_unit H (fun _ hc => (C.sc H.p0 H.uni.mem.2).forb_gt H.r0 hk hc) hn hd v hv

/-- **Theorem 2, no weak separator** when `inf_t D_0(t) > u²`. -/
theorem no_sep (H : Mx dU (U1 f) r p) (hk : ENNReal.ofReal r < ⨅ t : ℝ, Dk (zfl dU (U1 f) p) 0 t) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn 0 w z}) atTop (𝓝 0) :=
  C.no_unit H (fun _ hc => (C.sc H.p0 H.uni.mem.2).forb_zero H.r0 (fun t => hk.trans_le (iInf_le _ t)) hc) hn hd v hv

/-- **Theorem 2, the largest normalized margin tends to `κ_*`.** -/
theorem largest (H : Mx dU (U1 f) r p) (hk : 0 < kst (zfl dU (U1 f) p) r) (hε : 0 < ε) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r)) (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) :
    Tendsto (fun k => smd f (n k) (v k) {z | ε ≤ |mrg z - kst (zfl dU (U1 f) p) r|}) atTop (𝓝 0) := by
  set K := kst (zfl dU (U1 f) p) r
  have E1 := C.infeasible H (show K < K + ε / 2 by linarith) hn hd v hv
  set κ0 := max 0 (K - ε / 2)
  have k0 : 0 ≤ κ0 := le_max_left _ _
  have k1 : κ0 < K := max_lt hk (by linarith)
  obtain ⟨W, _, _, hW⟩ := C.att H k0 k1
  have E2 := hW n d hn hd v hv 1 one_pos
  have E := E1.add E2
  rw [add_zero] at E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(Rg.seq hn hd).eventually H.nontriv, hn.eventually_gt_atTop 0] with k hk0 hk1
  refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  have hz : ε ≤ |mrg z - K| := hz
  by_contra hc
  obtain ⟨c1, c2⟩ := not_or.mp hc
  obtain ⟨a, b, -⟩ := not_not.mp c2
  have l1 : κ0 ≤ mrg z := mrg_le hk1 ⟨a, fun i => (b i).le⟩
  have l2 : mrg z ≤ K + ε / 2 := by
    by_contra hh
    exact c1 (mrg_lt (not_le.mp hh))
  have : |mrg z - K| ≤ ε / 2 := abs_le.mpr ⟨by linarith [le_max_right 0 (K - ε / 2)], by linarith⟩
  linarith
end Cls
end Full
