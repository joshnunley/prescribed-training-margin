import Full.Un9
/-! **Validation**: the listed candidates, their errors on the last `⌊√n⌋` rows, and the winner. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

/-- Number of rows used by candidate `l`. -/
def cln (n l : ℕ) : ℕ := min (Nat.unpair l).2 (n - Nat.sqrt n)
theorem cln_le (n l : ℕ) : cln n l ≤ n := (min_le_right _ _).trans (Nat.sub_le _ _)

/-- **Candidate `l`**: model number `(unpair l).1` on the first `(unpair l).2` rows, always without the last `⌊√n⌋` rows. -/
def cdl (d n l : ℕ) (x : Fin n → Ed d) : Ed d := cnd (sphU (Ed d)) (sfu (Nat.unpair l).1) (fst (cln_le n l) x)

/-- Number of errors of candidate `l` on the last `⌊√n⌋` rows. -/
def vsc (d n l : ℕ) (x : Fin n → Ed d) : ℝ := ∑ i : Fin n, if ¬ (i : ℕ) < n - Nat.sqrt n ∧ ⟪x i, cdl d n l x⟫ ≤ 0 then 1 else 0

theorem cdl_meas (d n l : ℕ) : Measurable (cdl d n l) := by
  have := sphU_fin d
  exact (cnd_meas (sfu_bdd _).meas _).comp (fst_meas _)

theorem vsc_meas (d n l : ℕ) : Measurable (vsc d n l) := by
  have := cdl_meas d n l
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have a : MeasurableSet {x : Fin n → Ed d | ⟪x i, cdl d n l x⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  exact (MeasurableSet.const _).inter a

theorem win_ex (d n : ℕ) (x : Fin n → Ed d) : ∃ l, l ≤ (n + 1) ^ 2 ∧ ∀ l' ≤ (n + 1) ^ 2, vsc d n l x ≤ vsc d n l' x := by
  obtain ⟨l, h1, h2⟩ := Finset.exists_min_image (Finset.Iic ((n + 1) ^ 2)) (fun l => vsc d n l x) ⟨0, by simp⟩
  exact ⟨l, Finset.mem_Iic.mp h1, fun l' h => h2 l' (Finset.mem_Iic.mpr h)⟩

open Classical in
/-- The winner of the validation. -/
def win (d n : ℕ) (x : Fin n → Ed d) : ℕ := Nat.find (win_ex d n x)

/-- **The estimated direction.** -/
def est (d n : ℕ) (x : Fin n → Ed d) : Ed d := cdl d n (win d n x) x

open Classical in
theorem win_spec (d n : ℕ) (x : Fin n → Ed d) : win d n x ≤ (n + 1) ^ 2 ∧ ∀ l' ≤ (n + 1) ^ 2, vsc d n (win d n x) x ≤ vsc d n l' x := Nat.find_spec (win_ex d n x)

open Classical in
theorem win_meas (d n : ℕ) : Measurable (win d n) := by
  refine measurable_find (win_ex d n) fun l => ?_
  refine (MeasurableSet.const _).inter ?_
  have : {x : Fin n → Ed d | ∀ l' ≤ (n + 1) ^ 2, vsc d n l x ≤ vsc d n l' x} = ⋂ l', ⋂ (_ : l' ≤ (n + 1) ^ 2), {x | vsc d n l x ≤ vsc d n l' x} := by ext x; simp
  change MeasurableSet {x : Fin n → Ed d | ∀ l' ≤ (n + 1) ^ 2, vsc d n l x ≤ vsc d n l' x}
  rw [this]
  exact MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => measurableSet_le (vsc_meas d n l) (vsc_meas d n l')

theorem est_meas (d n : ℕ) : Measurable (est d n) := by
  have h : Measurable fun q : ℕ × (Fin n → Ed d) => cdl d n q.1 q.2 := measurable_from_prod_countable_right fun l => cdl_meas d n l
  have h2 : Measurable fun x : Fin n → Ed d => (win d n x, x) := (win_meas d n).prodMk measurable_id'
  have h3 := h.comp h2
  exact h3

theorem est_or (d n : ℕ) (x : Fin n → Ed d) : ‖est d n x‖ = 1 ∨ est d n x = 0 := dr_or _

/-- Error counts of a direction computed from independent data. -/
theorem prod_val (C : Cls f) {v : Ed d} (hv : ‖v‖ = 1) {A ι : Type} [MeasurableSpace A] [Fintype ι] (hι : 0 < Fintype.card ι) (μ : Measure A) [IsProbabilityMeasure μ] {c : A → Ed d} (mc : Measurable c) (hη : 0 ≤ η) :
    MeasurableSet {q : A × (ι → Ed d) | ‖c q.1‖ = 1 ∧ Fintype.card ι * η ≤ |∑ i, {y : Ed d | ⟪y, c q.1⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (q.2 i) - Fintype.card ι * risk f ⟪c q.1, v⟫|} ∧
    (μ.prod (Measure.pi fun _ : ι => rlw f v)) {q | ‖c q.1‖ = 1 ∧ Fintype.card ι * η ≤ |∑ i, {y : Ed d | ⟪y, c q.1⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (q.2 i) - Fintype.card ι * risk f ⟪c q.1, v⟫|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * Fintype.card ι * η ^ 2))) := by
  have := rlw_prob C.dns hv
  set N := Fintype.card ι with hN
  have mS : Measurable fun q : A × (ι → Ed d) => ∑ i, {y : Ed d | ⟪y, c q.1⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (q.2 i) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    simp only [indicator_apply, Set.mem_ofPred_eq]
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  have mR : Measurable fun q : A × (ι → Ed d) => risk f ⟪c q.1, v⟫ := C.risk_cont.measurable.comp (by fun_prop)
  have m1 : MeasurableSet {q : A × (ι → Ed d) | ‖c q.1‖ = 1} := measurableSet_eq_fun (by fun_prop) measurable_const
  have m2 : MeasurableSet {q : A × (ι → Ed d) | N * η ≤ |∑ i, {y : Ed d | ⟪y, c q.1⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (q.2 i) - N * risk f ⟪c q.1, v⟫|} := measurableSet_le measurable_const (mS.sub (mR.const_mul _)).abs
  have mA := m1.inter m2
  refine ⟨mA, ?_⟩
  refine (Measure.prod_apply mA).trans_le ?_
  refine (lintegral_mono fun a => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  by_cases ha : ‖c a‖ = 1
  · have mB : MeasurableSet {y : Ed d | ⟪y, c a⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
    obtain ⟨h1, h2⟩ := hoeff (ι := ι) (rlw f v) mB hη hι
    rw [rlw_err C hv ha] at h1 h2
    rw [← ofReal_measureReal]
    have h3 := (measureReal_union_le _ _).trans (add_le_add h1 h2)
    rw [← two_mul] at h3
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono (fun b hb => ?_) (measure_ne_top _ _)) h3)
    have hb : N * η ≤ |∑ i, {y : Ed d | ⟪y, c a⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (b i) - N * risk f ⟪c a, v⟫| := hb.2
    have t : ∑ i : ι, ({y : Ed d | ⟪y, c a⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (b i) - risk f ⟪c a, v⟫) = ∑ i, {y : Ed d | ⟪y, c a⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (b i) - N * risk f ⟪c a, v⟫ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have t' : ∑ i : ι, (risk f ⟪c a, v⟫ - {y : Ed d | ⟪y, c a⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (b i)) = -(∑ i, {y : Ed d | ⟪y, c a⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) (b i) - N * risk f ⟪c a, v⟫) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rcases le_abs.mp hb with h | h
    · left; exact h.trans t.symm.le
    · right; exact h.trans t'.symm.le
  · refine le_of_eq_of_le (measure_mono_null (fun b hb => ha hb.1) measure_empty) zero_le

/-- **The error count of one candidate** is close to its expectation given the rows used. -/
theorem cl_one (C : Cls f) {v : Ed d} (hv : ‖v‖ = 1) (l : ℕ) (hn : 0 < n) (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin n => rlw f v) {x | ‖cdl d n l x‖ = 1 ∧ Nat.sqrt n * η ≤ |vsc d n l x - Nat.sqrt n * risk f ⟪cdl d n l x, v⟫|} ≤ ENNReal.ofReal (2 * Real.exp (-(2 * Nat.sqrt n * η ^ 2))) := by
  have := rlw_prob C.dns hv
  let P : Fin n → Prop := fun i => (i : ℕ) < n - Nat.sqrt n
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Ed d) P
  have M : MeasurePreserving e (Measure.pi fun _ : Fin n => rlw f v) ((Measure.pi fun _ : Subtype P => rlw f v).prod (Measure.pi fun _ : {i // ¬ P i} => rlw f v)) := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => rlw f v) P
  let ex (a : Subtype P → Ed d) (i : Fin n) : Ed d := if hi : P i then a ⟨i, hi⟩ else 0
  have mex : Measurable ex := measurable_pi_iff.mpr fun i => by
    by_cases hi : P i
    · simp only [ex, hi, dif_pos]; fun_prop
    · simp only [ex, hi, dif_neg, not_false_eq_true]; fun_prop
  have mc : Measurable fun a => cdl d n l (ex a) := (cdl_meas d n l).comp mex
  have hcx (x : Fin n → Ed d) : cdl d n l (ex (e x).1) = cdl d n l x := by
    simp only [cdl]
    refine congrArg _ (funext fun i => ?_)
    have hi : P (Fin.castLE (cln_le n l) i) := lt_of_lt_of_le i.2 (min_le_right _ _)
    simp only [fst, ex, hi, dif_pos]; rfl
  have card : Fintype.card {i // ¬ P i} = Nat.sqrt n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le (Nat.sub_le _ _)]
    have := Nat.sqrt_le_self n
    omega
  have hs (x : Fin n → Ed d) : vsc d n l x = ∑ i : {i // ¬ P i}, {y : Ed d | ⟪y, cdl d n l (ex (e x).1)⟫ ≤ 0}.indicator (fun _ => (1:ℝ)) ((e x).2 i) := by
    rw [vsc, ← Fintype.sum_subtype_add_sum_subtype P, hcx x]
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
  have hx1 : ‖cdl d n l x‖ = 1 := hx.1
  have hx2 : Nat.sqrt n * η ≤ |vsc d n l x - Nat.sqrt n * risk f ⟪cdl d n l x, v⟫| := hx.2
  rw [hs x, ← hcx x] at hx2
  rw [← hcx x] at hx1
  exact ⟨hx1, hx2⟩
end Full
