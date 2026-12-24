import Full.Un12
/-! **The adaptive rule**: equivariance and measurability. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ κ c : ℝ}

theorem pfm_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin m → Ed d) (v : Ed d) : pfm s (fun i => O (x i)) (O v) = pfm s x v := by
  unfold pfm; simp only [O.inner_map_map]

theorem cnd_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin m → Ed d) : cnd (sphU (Ed d)) s (fun i => O (x i)) = O (cnd (sphU (Ed d)) s x) := by
  unfold cnd
  rw [← dr_rot, map_smul, ← int_rot, ← sph_int O]
  simp only [pfm_rot, map_smul]

theorem cdl_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (l : ℕ) (x : Fin n → Ed d) : cdl d n l (fun i => O (x i)) = O (cdl d n l x) := cnd_rot O _

theorem vsc_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (l : ℕ) (x : Fin n → Ed d) : vsc d n l (fun i => O (x i)) = vsc d n l x := by
  unfold vsc; simp only [cdl_rot, O.inner_map_map]

theorem win_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → Ed d) : win d n (fun i => O (x i)) = win d n x := by
  unfold win; simp only [vsc_rot]

theorem est_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → Ed d) : est d n (fun i => O (x i)) = O (est d n x) := by
  unfold est; rw [win_rot, cdl_rot]

theorem kv_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (e : Ed d) : (Kv κ c (fun i => O (X i)) (O e)).Nonempty ↔ (Kv κ c X e).Nonempty := by
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨O.symm w, by rwa [O.symm.norm_map], fun i => ?_, ?_⟩
    · have := h2 i; rwa [← O.inner_map_map, O.apply_symm_apply]
    · rwa [← O.inner_map_map, O.apply_symm_apply]
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨O w, by rwa [O.norm_map], fun i => by rw [O.inner_map_map]; exact h2 i, by rwa [O.inner_map_map]⟩

open Classical in
/-- The largest level `j / (n + 1)` for which some vector meets the margin `κ` and has alignment above the level with `e`. -/
def lvl (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : ℕ := Nat.findGreatest (fun j => (Kv κ ((j : ℝ) / (n + 1)) X e).Nonempty) n

/-- The direction of nearly maximal alignment with `e` among the vectors with margin `κ`. -/
def mxd (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d := dr (kbar κ ((lvl κ X e : ℝ) / (n + 1)) X e)

/-- **The adaptive rule.** Its input is the sample and the required margin. -/
def ada (κ : ℝ) (d n : ℕ) (z : Fin n → Ed d × Bool) : Ed d := mxd κ (rws (uns z)) (est d n (rws (uns z)))

theorem kvn_open (κ c : ℝ) (d n : ℕ) : IsOpen {q : (Fin n → Ed d) × Ed d | (Kv κ c q.1 q.2).Nonempty} := by
  have : {q : (Fin n → Ed d) × Ed d | (Kv κ c q.1 q.2).Nonempty} = ⋃ w : Ed d, {q | w ∈ Kv κ c q.1 q.2} := by ext q; simp [Set.Nonempty]
  rw [this]
  refine isOpen_iUnion fun w => ?_
  have e : {q : (Fin n → Ed d) × Ed d | w ∈ Kv κ c q.1 q.2} = {q | ‖w‖ < 1} ∩ ((⋂ i, {q | κ < ⟪q.1 i, w⟫}) ∩ {q | c < ⟪w, q.2⟫}) := by ext q; simp [Kv]
  rw [e]
  refine isOpen_const.inter (IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) ?_)
  · exact isOpen_lt (f := fun _ => κ) (g := fun q : (Fin n → Ed d) × Ed d => ⟪q.1 i, w⟫) continuous_const (by fun_prop)
  · exact isOpen_lt (f := fun _ => c) (g := fun q : (Fin n → Ed d) × Ed d => ⟪w, q.2⟫) continuous_const (by fun_prop)

open Classical in
theorem lvl_meas (κ : ℝ) (d n : ℕ) : Measurable fun q : (Fin n → Ed d) × Ed d => lvl κ q.1 q.2 :=
  measurable_findGreatest fun j _ => (kvn_open κ ((j : ℝ) / (n + 1)) d n).measurableSet

/-- The same direction at a given level. -/
def mxl (κ : ℝ) (q : ℕ × ((Fin n → Ed d) × Ed d)) : Ed d := dr (kbar κ ((q.1 : ℝ) / (n + 1)) q.2.1 q.2.2)

theorem mxl_meas (κ : ℝ) (d n : ℕ) : Measurable (mxl κ : ℕ × ((Fin n → Ed d) × Ed d) → Ed d) := by
  refine measurable_from_prod_countable_right fun j => ?_
  have := Measurable.comp (g := (dr : Ed d → Ed d)) (f := fun q : (Fin n → Ed d) × Ed d => kbar κ ((j : ℝ) / (n + 1)) q.1 q.2) dr_meas (kbar_meas κ ((j : ℝ) / (n + 1)))
  exact this

theorem mxd_meas (κ : ℝ) (d n : ℕ) : Measurable fun q : (Fin n → Ed d) × Ed d => mxd κ q.1 q.2 := by
  have h2 : Measurable fun q : (Fin n → Ed d) × Ed d => (lvl κ q.1 q.2, q) := Measurable.prodMk (lvl_meas κ d n) measurable_id
  have := Measurable.comp (g := (mxl κ : ℕ × ((Fin n → Ed d) × Ed d) → Ed d)) (mxl_meas κ d n) h2
  exact this

theorem ada_meas (κ : ℝ) (d n : ℕ) : Measurable (ada κ d n) := by
  have m1 : Measurable fun z : Fin n → Ed d × Bool => rws (uns z) := rws_meas.comp uns_meas
  have m2 : Measurable fun z : Fin n → Ed d × Bool => est d n (rws (uns z)) := Measurable.comp (g := est d n) (est_meas d n) m1
  have := Measurable.comp (g := fun q : (Fin n → Ed d) × Ed d => mxd κ q.1 q.2) (mxd_meas κ d n) (m1.prodMk m2)
  exact this

theorem mxd_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (e : Ed d) : mxd κ (fun i => O (X i)) (O e) = O (mxd κ X e) := by
  have : lvl κ (fun i => O (X i)) (O e) = lvl κ X e := by
    classical
    unfold lvl
    congr 1
    funext j
    exact propext (kv_rot O X e)
  unfold mxd; rw [this, kbar_rot, dr_rot]

theorem ada_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (z : Fin n → Ed d × Bool) : ada κ d n (rtl O z) = O (ada κ d n z) := by
  have e : rws (uns (rtl O z)) = fun i => O (rws (uns z) i) := by rw [uns_rot]; rfl
  unfold ada; rw [e, est_rot, mxd_rot]

/-- **What the level gives.** If some unit vector has margin above `κ` and alignment above `c` with `e`, then the rule meets the margin strictly and has alignment above `c - 1/(n+1)`. -/
theorem mxd_ok {X : Fin n → Ed d} {e w : Ed d} (h0 : 0 ≤ κ) (hw : ‖w‖ = 1) (he : ‖e‖ ≤ 1) (h1 : ∀ i, κ < ⟪X i, w⟫) (c0 : 0 ≤ c) (h2 : c < ⟪w, e⟫) :
    ‖mxd κ X e‖ = 1 ∧ (∀ i, κ < ⟪X i, mxd κ X e⟫) ∧ c - 1 / (n + 1) < ⟪mxd κ X e, e⟫ := by
  classical
  have n1 : (0:ℝ) < n + 1 := by positivity
  -- a vector in the open ball
  have ne : (Kv κ c X e).Nonempty := by
    obtain ⟨s, s1, s2, s3, s4⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (∀ i, κ < s * ⟪X i, w⟫) ∧ c < s * ⟪w, e⟫ := by
      have T : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
      have a1 : ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ i, κ < s * ⟪X i, w⟫ := eventually_all.mpr fun i => (T.mul_const ⟪X i, w⟫).eventually (lt_mem_nhds (by rw [one_mul]; exact h1 i))
      have a2 : ∀ᶠ s : ℝ in 𝓝[<] 1, c < s * ⟪w, e⟫ := (T.mul_const ⟪w, e⟫).eventually (lt_mem_nhds (by linarith))
      obtain ⟨s, h1, h2, h3, h4⟩ := (a1.and (a2.and ((T.eventually (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin))).exists
      exact ⟨s, h3, h4, h1, h2⟩
    refine ⟨s • w, ?_, fun i => ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg s1.le, hw, mul_one]; exact s2
    · rw [real_inner_smul_right]; exact s3 i
    · rw [real_inner_smul_left]; exact s4
  have c1 : c < 1 := by
    have := (abs_le.mp (abs_real_inner_le_norm w e)).2
    rw [hw, one_mul] at this; linarith
  set j := ⌊c * (n + 1)⌋₊ with hj
  have j1 : (j : ℝ) ≤ c * (n + 1) := Nat.floor_le (by positivity)
  have j2 : c * (n + 1) < j + 1 := Nat.lt_floor_add_one _
  have jn : j ≤ n := by
    have : (j : ℝ) < n + 1 := by nlinarith
    have : j < n + 1 := by exact_mod_cast this
    omega
  have Pj : (Kv κ ((j : ℝ) / (n + 1)) X e).Nonempty := by
    obtain ⟨w', a1, a2, a3⟩ := ne
    exact ⟨w', a1, a2, lt_of_le_of_lt ((div_le_iff₀ n1).mpr j1) a3⟩
  have Lj : j ≤ lvl κ X e := Nat.le_findGreatest jn Pj
  have PL : (Kv κ ((lvl κ X e : ℝ) / (n + 1)) X e).Nonempty := Nat.findGreatest_spec (P := fun j : ℕ => (Kv κ ((j : ℝ) / (n + 1)) X e).Nonempty) jn Pj
  obtain ⟨b1, b2, b3⟩ := kbar_ok h0 (by positivity) PL
  refine ⟨b1, b2, lt_of_le_of_lt ?_ b3⟩
  have : (j : ℝ) ≤ lvl κ X e := by exact_mod_cast Lj
  rw [le_div_iff₀ n1, sub_mul, one_div, inv_mul_cancel₀ n1.ne']
  linarith
end Full
