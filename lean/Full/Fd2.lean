import Full.Fd1
/-! **The estimate of the fast rule is close to the fitted direction.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

/-- Without the last `⌊√n⌋` rows the ratio has the same limit. -/
theorem Rg.cut : Tendsto (fun k : ℕ × ℕ => (k.1, k.2 - Nat.sqrt k.2)) (Rg r) (Rg r) := by
  have sq : Tendsto (fun k : ℕ × ℕ => ((k.2 - Nat.sqrt k.2 : ℕ) : ℝ) / k.2) (Rg r) (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ × ℕ => 1 - 1 / √(k.2:ℝ)) (Rg r) (𝓝 1) := by
      have := ((Real.tendsto_sqrt_atTop.comp (Rg.rows (l := r))).const_div_atTop 1).const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Rg.pos (l := r)] with k hk
      have s0 := Real.sqrt_pos.mpr hk
      have a1 : (Nat.sqrt k.2 : ℝ) ≤ √(k.2:ℝ) := Real.nat_sqrt_le_real_sqrt
      rw [Nat.cast_sub (Nat.sqrt_le_self _), sub_div, div_self hk.ne']
      have a2 : (Nat.sqrt k.2 : ℝ) / k.2 ≤ 1 / √(k.2:ℝ) := by
        rw [div_le_div_iff₀ hk s0, one_mul]
        nlinarith [Real.mul_self_sqrt hk.le]
      linarith
    · filter_upwards [Rg.pos (l := r)] with k hk
      rw [div_le_one hk]; exact_mod_cast Nat.sub_le _ _
  have rows : Tendsto (fun k : ℕ × ℕ => ((k.2 - Nat.sqrt k.2 : ℕ) : ℝ)) (Rg r) atTop := by
    have := sq.pos_mul_atTop one_pos (Rg.rows (l := r))
    refine this.congr' ?_
    filter_upwards [Rg.pos (l := r)] with k hk
    field_simp
  refine Rg.to (tendsto_natCast_atTop_iff.mp rows) ?_
  have := (Rg.ratio (l := r)).div sq one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [Rg.pos (l := r)] with k hk
  exact div_div_div_cancel_right₀ hk.ne' _ _

/-- Events for the first rows. -/
theorem smp_cut (C : Cls f) (hr : 0 < r) {A : ∀ k : ℕ × ℕ, Set (Ed k.1 × (Fin k.2 → Unit × Ed k.1))} (h : Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) A) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | (z.1, fst (Nat.sub_le k.2 (Nat.sqrt k.2)) z.2) ∈ A (k.1, k.2 - Nat.sqrt k.2)} := by
  have h' := h.comp (Rg.cut (r := r))
  have nt : ∀ᶠ k : ℕ × ℕ in Rg r, Nontrivial (Ed k.1) := by
    filter_upwards [(Rg.dim hr).eventually_ge_atTop 1] with k d1
    have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
    infer_instance
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' (Eventually.of_forall fun k => zero_le) (nt.mono fun k _ => ?_)
  have T := smp_fst (d := k.1) C.marg.chan (Nat.sub_le k.2 (Nat.sqrt k.2))
  refine (Measure.le_map_apply T.measurable.aemeasurable _).trans_eq ?_
  rw [T.map_eq]

/-- **The error count of one candidate** is close to its expectation given the rows used. -/
theorem cv_one (C : Cls f) {v : Ed d} (hv : ‖v‖ = 1) (l : ℕ) (hn : 0 < n) (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin n => rlw f v) {x | ‖cfd d n l x‖ = 1 ∧ Nat.sqrt n * η ≤ |rcv d n l x - Nat.sqrt n * risk f ⟪cfd d n l x, v⟫|} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * Nat.sqrt n * η ^ 2))) := by
  have := rlw_prob C.dns hv
  let P : Fin n → Prop := fun i => (i : ℕ) < n - Nat.sqrt n
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ed d) P
  have M : MeasurePreserving e (Measure.pi fun _ : Fin n => rlw f v) ((Measure.pi fun _ : Subtype P => rlw f v).prod (Measure.pi fun _ : {i // ¬ P i} => rlw f v)) := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => rlw f v) P
  let ex (a : Subtype P → Ed d) (i : Fin n) : Ed d := if hi : P i then a ⟨i, hi⟩ else 0
  have mex : Measurable ex := measurable_pi_iff.mpr fun i => by
    by_cases hi : P i
    · simp only [ex, hi, dif_pos]; fun_prop
    · simp only [ex, hi, dif_neg, not_false_eq_true]; fun_prop
  have mc : Measurable fun a => cfd d n l (ex a) := (cfd_meas d n l).comp mex
  have hcx (x : Fin n → Ed d) : cfd d n l (ex (e x).1) = cfd d n l x := by
    have q : fst (Nat.sub_le n (Nat.sqrt n)) (ex (e x).1) = fst (Nat.sub_le n (Nat.sqrt n)) x := funext fun i => by
      have hi : P (Fin.castLE (Nat.sub_le n (Nat.sqrt n)) i) := i.2
      simp only [fst, ex, hi, dif_pos]; rfl
    unfold cfd; rw [q]
  have card : Fintype.card {i // ¬ P i} = Nat.sqrt n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le (Nat.sub_le _ _)]
    have := Nat.sqrt_le_self n
    omega
  have hs (x : Fin n → Ed d) : rcv d n l x = ∑ i : {i // ¬ P i}, {y : Ed d | ⟪y, cfd d n l (ex (e x).1)⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) ((e x).2 i) := by
    rw [rcv, ← Fintype.sum_subtype_add_sum_subtype P, hcx x]
    rw [Finset.sum_eq_zero fun i _ => ?_, zero_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ¬ ((i : Fin n) : ℕ) < n - Nat.sqrt n := i.2
      have e2 : (e x).2 i = x i := rfl
      rw [indicator_apply, e2]
      simp only [hi, not_false_eq_true, true_and, Set.mem_ofPred_eq]
    · have hi : ((i : Fin n) : ℕ) < n - Nat.sqrt n := i.2
      simp only [hi, not_true_eq_false, false_and, if_false]
  obtain ⟨mA, h⟩ := prod_val C hv (A := Subtype P → Ed d) (ι := {i // ¬ P i}) (by rw [card]; exact Nat.sqrt_pos.mpr hn) (Measure.pi fun _ : Subtype P => rlw f v) mc hη
  rw [← M.measure_preimage mA.nullMeasurableSet, card] at h
  refine (measure_mono fun x hx => ?_).trans h
  have hx1 : ‖cfd d n l x‖ = 1 := hx.1
  have hx2 : Nat.sqrt n * η ≤ |rcv d n l x - Nat.sqrt n * risk f ⟪cfd d n l x, v⟫| := hx.2
  rw [hs x, ← hcx x] at hx2
  rw [← hcx x] at hx1
  exact ⟨hx1, hx2⟩

theorem rcv_zero {l : ℕ} {x : Fin n → Ed d} (h : cfd d n l x = 0) : rcv d n l x = Nat.sqrt n := by
  have card : Fintype.card {i : Fin n // ¬ (i : ℕ) < n - Nat.sqrt n} = Nat.sqrt n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le (Nat.sub_le _ _)]
    have := Nat.sqrt_le_self n
    omega
  simp only [rcv, h, inner_zero_right, le_refl, and_true]
  rw [Finset.sum_boole, ← Fintype.card_subtype, card]

theorem lgn_le (n : ℕ) : lgn n ≤ n := by
  rw [lgn, Nat.ceil_le]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos (α := ℝ).mpr h)]

/-- All candidates are validated with high probability, for the joint law of the direction and the rows. -/
theorem val_lst (C : Cls f) [Nontrivial (Ed d)] (hn : 0 < n) (hη : 0 ≤ η) :
    smp dU (U1 f) d n {z | ∃ l ≤ lgn n, ‖cfd d n l (rws z.2)‖ = 1 ∧ Nat.sqrt n * η ≤ |rcv d n l (rws z.2) - Nat.sqrt n * risk f ⟪cfd d n l (rws z.2), z.1⟫|} ≤ ENNReal.ofReal (vbd n η) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  let V (l : ℕ) : Set (Ed d × (Fin n → Ed d)) := {q | ‖cfd d n l q.2‖ = 1 ∧ Nat.sqrt n * η ≤ |rcv d n l q.2 - Nat.sqrt n * risk f ⟪cfd d n l q.2, q.1⟫|}
  have mV (l : ℕ) : MeasurableSet (V l) := by
    have m1 : Measurable fun q : Ed d × (Fin n → Ed d) => cfd d n l q.2 := (cfd_meas d n l).comp measurable_snd
    have m2 : Measurable fun q : Ed d × (Fin n → Ed d) => rcv d n l q.2 := (rcv_meas d n l).comp measurable_snd
    have m3 : Measurable fun q : Ed d × (Fin n → Ed d) => risk f ⟪cfd d n l q.2, q.1⟫ := C.risk_cont.measurable.comp (m1.inner measurable_fst)
    exact (measurableSet_eq_fun m1.norm measurable_const).inter (measurableSet_le measurable_const (m2.sub (m3.const_mul _)).abs)
  have hV (l : ℕ) : jm C.dns d n (V l) ≤ ENNReal.ofReal (2 * Real.exp (-(2 * Nat.sqrt n * η ^ 2))) := by
    rw [← lintegral_indicator_one (mV l), jm_lint C.dns n (measurable_one.indicator (mV l))]
    refine (lintegral_mono_ae (hρ.nm.mono fun v hv => ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
    have mv : MeasurableSet (Prod.mk v ⁻¹' V l) := measurable_prodMk_left (mV l)
    have e : ∫⁻ x, (V l).indicator 1 (v, x) ∂(Measure.pi fun _ : Fin n => rlw f v) = (Measure.pi fun _ : Fin n => rlw f v) (Prod.mk v ⁻¹' V l) := by
      rw [← lintegral_indicator_one mv]; rfl
    rw [e]; exact cv_one C hv l hn hη
  have T := smp_jl C.dns C.marg.chan (d := d) n
  have hU : {z : Ed d × (Fin n → Unit × Ed d) | ∃ l ≤ lgn n, ‖cfd d n l (rws z.2)‖ = 1 ∧ Nat.sqrt n * η ≤ |rcv d n l (rws z.2) - Nat.sqrt n * risk f ⟪cfd d n l (rws z.2), z.1⟫|} ⊆
      ⋃ l ∈ Finset.Iic ((n + 1) ^ 2), (fun q : Ed d × (Fin n → Unit × Ed d) => (q.1, rws q.2)) ⁻¹' V l := by
    rintro z ⟨l, hl, h⟩
    simp only [mem_iUnion]
    have h2 : n ≤ (n + 1) ^ 2 := by nlinarith
    exact ⟨l, Finset.mem_Iic.mpr (hl.trans ((lgn_le n).trans h2)), h⟩
  refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun l _ => (T.measure_preimage (mV l).nullMeasurableSet).trans_le (hV l)).trans ?_
  have e : (((n + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((n : ℝ) + 1) ^ 2 + 1) := by rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, e, ← ENNReal.ofReal_mul (by positivity), vbd]

/-- Deterministic part: a good candidate and accurate error counts give a good winner. -/
theorem win_gd (C : Cls f) {c1 c2 g : ℝ} (h12 : c1 < c2) (hg : risk f c2 + 2 * g ≤ risk f c1) {x : Fin n → Ed d} {v : Ed d} (hv : ‖v‖ = 1) (hn : 0 < n) {l : ℕ} (hl : l ≤ lgn n)
    (hc : c2 ≤ ⟪v, cfd d n l x⟫) (c20 : 0 < c2) (hV : ∀ l ≤ lgn n, ‖cfd d n l x‖ = 1 → |rcv d n l x - Nat.sqrt n * risk f ⟪cfd d n l x, v⟫| < Nat.sqrt n * g) :
    ‖esv d n x‖ = 1 ∧ c1 ≤ ⟪v, esv d n x⟫ := by
  have hs : (0:ℝ) < Nat.sqrt n := by exact_mod_cast Nat.sqrt_pos.mpr hn
  obtain ⟨w1, w2⟩ := wnv_spec d n x
  have := C.mlw_prob
  have r1 : risk f c1 ≤ 1 := measureReal_le_one
  have nz : cfd d n l x ≠ 0 := fun h => by rw [h, inner_zero_right] at hc; linarith
  have u : ‖cfd d n l x‖ = 1 := (cfd_or _ _).resolve_right nz
  have b := abs_real_inner_le_norm v (cfd d n l x)
  rw [hv, u, one_mul] at b
  have r2 : risk f ⟪cfd d n l x, v⟫ ≤ risk f c2 := by
    rw [real_inner_comm]
    rcases hc.eq_or_lt with e | e
    · rw [← e]
    · exact (C.risk_lt (by linarith) e (abs_le.mp b).2).le
  have a1 := (abs_lt.mp (hV l hl u)).2
  have a2 := w2 l hl
  have el : vsv d n l x = rcv d n l x := by rw [vsv, if_neg nz, add_zero]
  rw [el] at a2
  have a3 : vsv d n (wnv d n x) x < Nat.sqrt n * (risk f c2 + g) := by nlinarith
  have g0 : 0 < g := by
    have := (abs_nonneg _).trans_lt (hV l hl u)
    exact pos_of_mul_pos_right this hs.le
  have nw : esv d n x ≠ 0 := fun h => by
    have h' : cfd d n (wnv d n x) x = 0 := h
    rw [vsv, if_pos h', rcv_zero h'] at a3
    have : (Nat.sqrt n : ℝ) * (risk f c2 + g) ≤ Nat.sqrt n * 1 := mul_le_mul_of_nonneg_left (by linarith) hs.le
    linarith
  have ne : ‖esv d n x‖ = 1 := (esv_or d n x).resolve_right nw
  refine ⟨ne, ?_⟩
  by_contra! hh
  have b2 := abs_real_inner_le_norm v (esv d n x)
  rw [hv, ne, one_mul] at b2
  have r3 : risk f c1 < risk f ⟪esv d n x, v⟫ := by
    rw [real_inner_comm]; exact C.risk_lt (abs_le.mp b2).1 hh (h12.le.trans (hc.trans (abs_le.mp b).2))
  have a5 := (abs_lt.mp (hV _ w1 ne)).1
  have a5 : -(Nat.sqrt n * g) < rcv d n (wnv d n x) x - Nat.sqrt n * risk f ⟪esv d n x, v⟫ := a5
  have nw' : ¬ cfd d n (wnv d n x) x = 0 := nw
  rw [vsv, if_neg nw', add_zero] at a3
  nlinarith
end Full
