import Full.Fe5
/-! **The fast rule attains the margin and the sharp error**, under the condition on the scalar iteration. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (Slack)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n : ℕ} {r p κ κ' c t δ η : ℝ}

/-- Events of the rows in the joint experiment. -/
theorem of_dta {A : ∀ k : ℕ × ℕ, Set (Fin k.2 → Unit × Ed k.1)} (h : Sm (Rg r) (fun k : ℕ × ℕ => dta dU (U1 f) k.1 k.2) A) : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k : ℕ × ℕ => {q : Ed k.1 × (Fin k.2 → Unit × Ed k.1) | q.2 ∈ A k} :=
  Sm.map (f := fun (k : ℕ × ℕ) (q : Ed k.1 × (Fin k.2 → Unit × Ed k.1)) => q.2) (ν := fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) (fun _ => measurable_snd) (fun _ => rfl) h

namespace Cls
variable (C : Cls f)
include C

/-- **Alignment of the fast rule with the fitted direction.** -/
theorem fas_dir (H : Mx dU (U1 f) r p) (E : Esy (mlw f) r √p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hδ : 0 < δ) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖fas κ k.1 k.2 (rws q.2)‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, fas κ k.1 k.2 (rws q.2)⟫) ∧
      |⟪fas κ k.1 k.2 (rws q.2), fitDir (U1 f) k.1 k.2 q.2⟫ - ellE (tst (zfl dU (U1 f) p) r κ)| ≤ δ)} := by
  have hν := C.sc H.p0 H.uni.mem.2
  set L := ellE (tst (zfl dU (U1 f) p) r κ) with hL
  have l0 : 0 < L := hν.l_pos hκ hk
  set a := min (δ / 4) (L / 4) with ha
  have a0 : 0 < a := lt_min (by positivity) (by positivity)
  have a1 : a ≤ δ / 4 := min_le_left _ _
  have a2 : a ≤ L / 4 := min_le_right _ _
  obtain ⟨κ', k1, t, _, k3, k4, k5⟩ := hν.reach H.r0 hκ hk (show L - a < L by linarith)
  obtain ⟨η, η0, S1⟩ := H.slk_all hν k4 k5
  have S2 := H.some_dir hν (κ := (κ + κ') / 2) (by linarith) k3 k4 k5
  have S3 := H.no_better hν hκ hk (show 0 < δ / 2 by positivity)
  have S4 := C.esv_near H E a0
  refine Sm.tight fun ε hε => ?_
  obtain ⟨B, B1, hB⟩ := smp_tl C H.r0 hε
  refine ⟨_, hB, ?_⟩
  refine ((((of_dta S1).union (of_dta S2)).union (of_dta S3)).union S4).mono ?_
  have q0 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [(Rg.snd (r := r)).eventually (fcl_ok (κ := κ) (c := η / √(1 + t ^ 2)) (η := a) B1 (by positivity) hκ a0), (Rg.snd (r := r)).eventually (dlt_lim.eventually (gt_mem_nhds (show 0 < (κ' - κ) / 2 by linarith))), Rg.pos (l := r)]
    with k h1 h2 k0 q hq
  by_contra hh
  obtain ⟨hh, h6⟩ := not_or.mp hh
  obtain ⟨hh, h5⟩ := not_or.mp hh
  obtain ⟨h3, h4⟩ := not_or.mp hh
  obtain ⟨b1, b2⟩ := not_not.mp h3
  obtain ⟨-, w, w1, w2, w3⟩ := not_not.mp h4
  obtain ⟨c1, -, c3⟩ := not_not.mp h6
  obtain ⟨hq, hb⟩ := hq
  have hb := not_not.mp hb
  set X := rws q.2
  set e := esv k.1 k.2 X
  set g := fitDir (U1 f) k.1 k.2 q.2
  have near (y : Ed k.1) (hy : ‖y‖ ≤ 1) : |⟪e, y⟫ - ⟪y, g⟫| ≤ a := by
    rw [real_inner_comm, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy).trans c3)
  have n1 : 0 < k.2 := Nat.cast_pos.mp k0
  have d1 := (abs_le.mp (near w w1.le)).1
  have sl := slk_sl (κ := κ + dlt k.2) b1 n1 (by linarith) b2
  obtain ⟨m1, m2, m3⟩ := h1 k.1 X e w c1.le hb sl w1.le (fun i => by linarith [w2 i]) (by linarith)
  have d2 := (abs_le.mp (near _ m1.le)).2
  refine hq ⟨m1, m2, abs_le.mpr ⟨?_, ?_⟩⟩
  · change -δ ≤ ⟪fcl κ X e, g⟫ - L
    linarith
  · by_contra! hh
    have hh : δ < ⟪fcl κ X e, g⟫ - L := hh
    exact h5 ⟨_, m1, fun i => (m2 i).le, by linarith⟩

/-- **The fast rule attains the margin and the sharp error.** -/
theorem fas_att (H : Mx dU (U1 f) r p) (E : Esy (mlw f) r √p) (hκ : 0 ≤ κ) (hk : κ < kst (zfl dU (U1 f) p) r) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖fas κ k.1 k.2 (rws q.2)‖ = 1 ∧ (∀ i, κ < ⟪rws q.2 i, fas κ k.1 k.2 (rws q.2)⟫) ∧ |risk f ⟪fas κ k.1 k.2 (rws q.2), q.1⟫ - bopt f p r κ| < η)} := by
  have mw (k : ℕ × ℕ) : Measurable fun x : Fin k.2 → Unit × Ed k.1 => fas κ k.1 k.2 (rws x) := (fas_meas κ k.1 k.2).comp rws_meas
  exact C.dir_err H (fun k x => fas κ k.1 k.2 (rws x)) mw (fun k x => ∀ i, κ < ⟪rws x i, fas κ k.1 k.2 (rws x)⟫) (fun δ hδ => C.fas_dir H E hκ hk hδ) hη

/-- **The first stage alone attains the optimal error without a margin.** -/
theorem esv_att (H : Mx dU (U1 f) r p) (E : Esy (mlw f) r √p) (hη : 0 < η) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {q | ¬ (‖esv k.1 k.2 (rws q.2)‖ = 1 ∧ True ∧ |risk f ⟪esv k.1 k.2 (rws q.2), q.1⟫ - risk f (√p * 1)| < η)} := by
  have mw (k : ℕ × ℕ) : Measurable fun x : Fin k.2 → Unit × Ed k.1 => esv k.1 k.2 (rws x) := (esv_meas k.1 k.2).comp rws_meas
  refine C.dir_err H (fun k x => esv k.1 k.2 (rws x)) mw (fun _ _ => True) (fun δ hδ => ?_) hη
  refine (C.esv_near H E hδ).mono (Eventually.of_forall fun k q hq hh => hq ?_)
  obtain ⟨c1, c2, c3⟩ := hh
  refine ⟨c1, trivial, ?_⟩
  set e := esv k.1 k.2 (rws q.2)
  set g := fitDir (U1 f) k.1 k.2 q.2
  have h : ⟪e, g⟫ - 1 = ⟪e - g, g⟫ := by rw [inner_sub_left, real_inner_self_eq_norm_sq, c2]; ring
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [c2, mul_one]; exact c3
end Cls
end Full
