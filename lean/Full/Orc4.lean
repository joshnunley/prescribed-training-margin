import Full.Orc3
import Full.Lab5
/-! **The oracle problem**: the largest alignment with the true direction at a given margin. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {κ c c0 r t : ℝ} {d n : ℕ}

/-- Rows `Y_i U_i` of a labelled sample. -/
def srw (z : Fin n → Ed d × Bool) (i : Fin n) : Ed d := sgy (z i).2 • (z i).1

theorem mgn_srw (κ : ℝ) (w : Ed d) (z : Fin n → Ed d × Bool) : Mgn κ w z ↔ ‖w‖ = 1 ∧ ∀ i, κ ≤ ⟪srw z i, w⟫ := by
  unfold Mgn srw; simp only [real_inner_smul_left]

/-- Existence of a unit vector with alignment in `K` that meets the margin is a closed condition on the rows. -/
theorem ex_cl (κ : ℝ) (e : Ed d) {K : Set ℝ} (hK : IsClosed K) : MeasurableSet {X : Fin n → Ed d | ∃ w : Ed d, ‖w‖ = 1 ∧ ⟪w, e⟫ ∈ K ∧ ∀ i, κ ≤ ⟪X i, w⟫} := by
  let Q : Set (Ed d) := {w | ‖w‖ = 1 ∧ ⟪w, e⟫ ∈ K}
  have cQ : IsCompact Q := by
    refine (isCompact_sphere (0 : Ed d) 1).of_isClosed_subset (IsClosed.inter (isClosed_eq continuous_norm continuous_const) (hK.preimage (by fun_prop : Continuous fun w : Ed d => ⟪w, e⟫))) fun w hw => ?_
    simpa using hw.1
  have := (cl_ex cQ (g := fun p : Ed d × (Fin n → Ed d) => dfn κ p.2 p.1) (by unfold dfn; fun_prop) 0).measurableSet
  convert this using 1
  ext X
  have e0 (w : Ed d) : dfn κ X w ≤ 0 ↔ ∀ i, κ ≤ ⟪X i, w⟫ := by
    unfold dfn
    rw [Real.sqrt_le_iff]
    constructor
    · rintro ⟨-, h⟩ i
      have h1 := (Finset.single_le_sum (f := fun i => max 0 (κ - ⟪X i, w⟫) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans h
      have h2 : max 0 (κ - ⟪X i, w⟫) = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using h1) (sq_nonneg _))
      linarith [max_eq_left_iff.mp h2]
    · intro h
      have (i : Fin n) : max 0 (κ - ⟪X i, w⟫) = 0 := max_eq_left (by linarith [h i])
      simp [this]
  constructor
  · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, (e0 w).mpr h3⟩
  · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, (e0 w).mp h3⟩

namespace Cls
variable (C : Cls f)
include C

theorem oml : Oml (mlw f) := by
  refine ⟨C.mlw_prob, (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_⟩
  rw [mlw, integrable_withDensity_iff_integrable_smul' C.meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine C.int2.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (C.nn _), mul_comm]

/-- The signed rows of the sample in terms of the scalars and the Gaussian matrix. -/
theorem srw_law (v : Ed d) : (smd f n v).map srw = (orl (mlw f) d n).map (orw v) := by
  have := C.mlw_prob
  have ms := sgy_meas
  have := C.obv_prob v
  have m1 : Measurable fun p : ℝ × Ed d => p.1 • v + (p.2 - ⟪p.2, v⟫ • v) := by fun_prop
  have m2 : Measurable fun z : Ed d × Bool => sgy z.2 • z.1 := by fun_prop
  have a := pi_two (n := n) (μ := mlw f) (κ := stdGaussian (Ed d)) m1
  have b := Measure.pi_map_pi (μ := fun _ : Fin n => obv f v) (f := fun _ => fun z : Ed d × Bool => sgy z.2 • z.1) fun _ => m2.aemeasurable
  have c : (obv f v).map (fun z : Ed d × Bool => sgy z.2 • z.1) = ((mlw f).prod (stdGaussian (Ed d))).map fun p : ℝ × Ed d => p.1 • v + (p.2 - ⟪p.2, v⟫ • v) := by
    rw [obv, Measure.map_map m2 (by fun_prop)]
    have e : (fun z : Ed d × Bool => sgy z.2 • z.1) ∘ (fun q : (ℝ × Ed d) × Bool => (sgy q.2 • (q.1.1 • v + (q.1.2 - ⟪q.1.2, v⟫ • v)), q.2)) = (fun p : ℝ × Ed d => p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) ∘ Prod.fst := by
      funext q; simp only [Function.comp, smul_smul, sgy_mul, one_smul]
    rw [e, ← Measure.map_map m1 measurable_fst, (measurePreserving_fst (μ := (mlw f).prod (stdGaussian (Ed d))) (ν := coin)).map_eq]
  rw [c] at b
  have e1 : (orw v : (Fin n → ℝ) × (Fin n → Ed d) → _) = fun q i => q.1 i • v + (q.2 i - ⟪q.2 i, v⟫ • v) := by funext q i; exact orw_eq v q i
  rw [e1]
  exact b.trans a.symm

theorem srw_ev (v : Ed d) {S : Set (Fin n → Ed d)} (mS : MeasurableSet S) : smd f n v {z | srw z ∈ S} = orl (mlw f) d n {q | orw v q ∈ S} := by
  have ms := sgy_meas
  have m1 : Measurable (srw : (Fin n → Ed d × Bool) → _) := by unfold srw; fun_prop
  have m2 : Measurable (orw v : (Fin n → ℝ) × (Fin n → Ed d) → _) := measurable_pi_lambda _ fun i => (orw_cont v i).measurable
  have := congrArg (fun μ => μ S) (C.srw_law (n := n) v)
  rwa [Measure.map_apply m1 mS, Measure.map_apply m2 mS] at this

/-- **The oracle alignment.** With access to the true direction `v`, the largest alignment with `v` of a classifier with margin `κ` tends to `c_or(κ)` in probability. -/
theorem oracle (hr : 0 < r) (hκ : 0 ≤ κ) (h0 : 0 ≤ c0) (h1 : c0 < 1) (hJ : orj (mlw f) r κ c0 < 0) {n d : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hd : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 r))
    (v : ∀ k, Ed (d k)) (hv : ∀ k, ‖v k‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => smd f (n k) (v k) {z | ¬ ((∃ w, Mgn κ w z ∧ cor (mlw f) r κ - ε < ⟪w, v k⟫) ∧ ∀ w, Mgn κ w z → ⟪w, v k⟫ < cor (mlw f) r κ + ε)}) atTop (𝓝 0) := by
  have h := C.oml
  have hg := Rg.seq hn hd
  obtain ⟨G, lt, lim⟩ := h.cor_spec hκ h0 h1 hJ
  set m := cor (mlw f) r κ with hm
  -- upper bound
  have sub : Icc (m + ε) 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc_left (by linarith)
  obtain ⟨β, b1, b2⟩ := h.oexc (κ := κ) hr (isCompact_Icc (a := m + ε) (b := 1)) sub fun c hc => by
    by_contra hh
    have := G.2 ⟨⟨by linarith [hc.1], hc.2⟩, not_lt.mp hh⟩
    linarith [hc.1]
  have up : Tendsto (fun k => smd f (n k) (v k) {z | ∃ w, Mgn κ w z ∧ m + ε ≤ ⟪w, v k⟫}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (b1.comp hg) (Eventually.of_forall fun _ => zero_le) ((hg.eventually b2).mono fun k hk => ?_)
    refine le_trans (le_of_eq (Eq.trans ?_ (C.srw_ev (n := n k) (v k) (ex_cl κ (v k) (isClosed_Icc (a := m + ε) (b := 1)))))) (hk (v k) (hv k))
    congr 1; ext z
    constructor
    · rintro ⟨w, hw, a⟩
      rw [mgn_srw] at hw
      exact ⟨w, hw.1, ⟨a, (ip_mem (hv k) hw.1).2⟩, hw.2⟩
    · rintro ⟨w, a1, a2, a3⟩; exact ⟨w, (mgn_srw _ _ _).mpr ⟨a1, a3⟩, a2.1⟩
  -- attainment
  have low : Tendsto (fun k => smd f (n k) (v k) {z | ¬ ∃ w, Mgn κ w z ∧ m - ε < ⟪w, v k⟫}) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le G.1.1.2 with h2 | h2
    · have g1 := h.orj_one (by rw [← h2]; exact G.1.2)
      have : ∀ k, smd f (n k) (v k) {z | ¬ ∃ w, Mgn κ w z ∧ m - ε < ⟪w, v k⟫} = 0 := fun k => by
        refine measure_mono_null (t := {z | srw z ∈ {X : Fin (n k) → Ed (d k) | ¬ ∀ i, κ ≤ ⟪X i, v k⟫}}) (fun z hz hc => hz ⟨v k, (mgn_srw _ _ _).mpr ⟨hv k, hc⟩, ?_⟩) ?_
        · rw [real_inner_self_eq_norm_sq, hv k]; linarith
        · have mS0 : MeasurableSet {X : Fin (n k) → Ed (d k) | ∀ i, κ ≤ ⟪X i, v k⟫} := by
            have : {X : Fin (n k) → Ed (d k) | ∀ i, κ ≤ ⟪X i, v k⟫} = ⋂ i, {X | κ ≤ ⟪X i, v k⟫} := by ext; simp
            rw [this]
            exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
          have mS : MeasurableSet {X : Fin (n k) → Ed (d k) | ¬ ∀ i, κ ≤ ⟪X i, v k⟫} := mS0.compl
          rw [C.srw_ev (v k) mS]
          have := C.mlw_prob
          have a1 := all_ae g1 (n k)
          have a2 : ∀ᵐ q ∂(orl (mlw f) (d k) (n k)), ∀ i, κ ≤ q.1 i := (measurePreserving_fst (μ := Measure.pi fun _ : Fin (n k) => mlw f) (ν := be (Ed (d k)) (n k))).quasiMeasurePreserving.ae a1
          rw [ae_iff] at a2
          refine measure_mono_null (t := {q | ¬ ∀ i, κ ≤ q.1 i}) (fun q hq hc => hq fun i => ?_) a2
          unfold orw
          rw [ref_e (hv k)]; exact hc i
      simp only [this]; exact tendsto_const_nhds
    · obtain ⟨τ, t0, t1, t2⟩ := lim h2 ε hε
      obtain ⟨β, b1, b2⟩ := h.oatt hr hκ t0 t2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (b1.comp hg) (Eventually.of_forall fun _ => zero_le) ((hg.eventually b2).mono fun k hk => ?_)
      refine le_trans ?_ (hk (v k) (hv k))
      have mS := ex_cl (n := n k) κ (v k) (isClosed_Ici (a := ell τ))
      have inc : {z | ¬ ∃ w, Mgn κ w z ∧ m - ε < ⟪w, v k⟫} ⊆ {z | srw z ∈ {X : Fin (n k) → Ed (d k) | ∃ w : Ed (d k), ‖w‖ = 1 ∧ ⟪w, v k⟫ ∈ Ici (ell τ) ∧ ∀ i, κ ≤ ⟪X i, w⟫}ᶜ} := by
        rintro z hz ⟨w, a1, a2, a3⟩
        exact hz ⟨w, (mgn_srw _ _ _).mpr ⟨a1, a3⟩, t1.trans_le a2⟩
      exact (measure_mono inc).trans (le_of_eq (C.srw_ev (v k) mS.compl))
  have E := low.add up
  rw [add_zero] at E
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds E (fun _ => zero_le) fun k => (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  rcases not_and_or.mp hz with a | a
  · exact Or.inl a
  · push Not at a; exact Or.inr a
end Cls
end Full
