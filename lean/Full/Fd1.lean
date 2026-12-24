import Full.Fc12
import Full.Un14
/-! **The candidates of the fast rule** and the choice on held-out rows. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

/-- **From fixed directions to the uniform direction.** -/
theorem jm_fix (C : Cls f) {V : ∀ k : ℕ × ℕ, Set (Ed k.1 × (Fin k.2 → Ed k.1))} (mV : ∀ k, MeasurableSet (V k)) (hr : 0 < r)
    (h : ∀ v : ∀ k : ℕ × ℕ, Ed k.1, (∀ᶠ k in Rg r, ‖v k‖ = 1) → Sm (Rg r) (fun k : ℕ × ℕ => Measure.pi fun _ : Fin k.2 => rlw f (v k)) fun k => {x | (v k, x) ∈ V k}) :
    Sm (Rg r) (fun k : ℕ × ℕ => smp dU (U1 f) k.1 k.2) fun k => {z | (z.1, rws z.2) ∈ V k} := by
  classical
  have ex (k : ℕ × ℕ) : ∃ v : Ed k.1, Nontrivial (Ed k.1) → ‖v‖ = 1 ∧ smp dU (U1 f) k.1 k.2 {z | (z.1, rws z.2) ∈ V k} ≤ (Measure.pi fun _ : Fin k.2 => rlw f v) {x | (v, x) ∈ V k} := by
    by_cases nt : Nontrivial (Ed k.1)
    · have hρ := sphU_sph (E := Ed k.1)
      have := hρ.prob
      have T := smp_jl C.dns C.marg.chan (d := k.1) k.2
      have e1 : smp dU (U1 f) k.1 k.2 {z | (z.1, rws z.2) ∈ V k} = ∫⁻ v, (Measure.pi fun _ : Fin k.2 => rlw f v) {x | (v, x) ∈ V k} ∂(sphU (Ed k.1)) := by
        refine (T.measure_preimage (mV k).nullMeasurableSet).trans ?_
        rw [← lintegral_indicator_one (mV k), jm_lint C.dns k.2 (measurable_one.indicator (mV k))]
        refine lintegral_congr fun v => ?_
        exact lintegral_indicator_one (measurable_prodMk_left (mV k) : MeasurableSet (Prod.mk v ⁻¹' V k))
      have fin : ∫⁻ v, (Measure.pi fun _ : Fin k.2 => rlw f v) {x | (v, x) ∈ V k} ∂(sphU (Ed k.1)) ≠ ∞ := by
        have := smp_prob C.marg.chan k.1 k.2
        rw [← e1]; exact measure_ne_top _ _
      obtain ⟨v, hv, h2⟩ := exists_notMem_null_lintegral_le fin (ae_iff.mp hρ.nm)
      exact ⟨v, fun _ => ⟨not_not.mp hv, e1.trans_le h2⟩⟩
    · exact ⟨0, fun h => absurd h nt⟩
  choose v hv using ex
  have nt : ∀ᶠ k in Rg r, Nontrivial (Ed k.1) := by
    filter_upwards [(Rg.dim hr).eventually_ge_atTop 1] with k d1
    have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
    infer_instance
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h v (nt.mono fun k hk => (hv k hk).1)) (Eventually.of_forall fun k => zero_le) (nt.mono fun k hk => (hv k hk).2)

/-- **Iterate `l`** of the learned iteration on the sample `X`. -/
def wtr (d n l : ℕ) (X : Fin n → Ed d) : Ed d := (mpi (Smx (d, n)) ((d:ℝ) / n) X l).1

theorem wtr_or (l : ℕ) (X : Fin n → Ed d) : ‖wtr d n l X‖ = 1 ∨ wtr d n l X = 0 := by
  cases l with
  | zero => right; rfl
  | succ l => exact dr_or _

theorem wtr_meas (d n l : ℕ) : Measurable (wtr d n l) := measurable_fst.comp (mpi_meas (Smx_meas (d, n)) _ l)

open Classical in
/-- **Candidate `l`**: iterate `l` on the rows without the last `⌊√n⌋`, as long as no iterate before was zero. Candidate `0` is zero. -/
def cfd (d n l : ℕ) (X : Fin n → Ed d) : Ed d :=
  if ∀ j ∈ Finset.Icc 1 l, wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) X) ≠ 0 then wtr d (n - Nat.sqrt n) l (fst (Nat.sub_le _ _) X) else 0

theorem cfd_or (l : ℕ) (X : Fin n → Ed d) : ‖cfd d n l X‖ = 1 ∨ cfd d n l X = 0 := by
  unfold cfd; split_ifs
  · exact wtr_or _ _
  · right; rfl

theorem cfd_meas (d n l : ℕ) : Measurable (cfd d n l) := by
  classical
  unfold cfd
  have w (j : ℕ) : Measurable fun X : Fin n → Ed d => wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) X) := (wtr_meas _ _ j).comp (fst_meas _)
  refine Measurable.ite ?_ (w l) measurable_const
  have : {X : Fin n → Ed d | ∀ j ∈ Finset.Icc 1 l, wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) X) ≠ 0} = ⋂ j ∈ Finset.Icc 1 l, {X | wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) X) ≠ 0} := by ext X; simp
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => (measurableSet_eq_fun (w j) measurable_const).compl

/-- Number of errors of candidate `l` on the last `⌊√n⌋` rows. -/
def rcv (d n l : ℕ) (x : Fin n → Ed d) : ℝ := ∑ i : Fin n, if ¬ (i : ℕ) < n - Nat.sqrt n ∧ ⟪x i, cfd d n l x⟫ ≤ 0 then 1 else 0
open Classical in
/-- The number of errors, with one more if the candidate is zero. -/
def vsv (d n l : ℕ) (x : Fin n → Ed d) : ℝ := rcv d n l x + if cfd d n l x = 0 then 1 else 0
/-- Number of iterations, `⌈log n⌉`. -/
def lgn (n : ℕ) : ℕ := ⌈Real.log n⌉₊

open Classical in
/-- The latest candidate with the fewest errors. -/
def wnv (d n : ℕ) (x : Fin n → Ed d) : ℕ := Nat.findGreatest (fun l => ∀ l' ≤ lgn n, vsv d n l x ≤ vsv d n l' x) (lgn n)

/-- **The estimated direction of the fast rule.** -/
def esv (d n : ℕ) (x : Fin n → Ed d) : Ed d := cfd d n (wnv d n x) x

theorem wnv_spec (d n : ℕ) (x : Fin n → Ed d) : wnv d n x ≤ lgn n ∧ ∀ l' ≤ lgn n, vsv d n (wnv d n x) x ≤ vsv d n l' x := by
  classical
  obtain ⟨l, h1, h2⟩ := Finset.exists_min_image (Finset.Iic (lgn n)) (fun l => vsv d n l x) ⟨0, by simp⟩
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun l => ∀ l' ≤ lgn n, vsv d n l x ≤ vsv d n l' x) (Finset.mem_Iic.mp h1) fun l' h => h2 l' (Finset.mem_Iic.mpr h)⟩

theorem rcv_meas (d n l : ℕ) : Measurable (rcv d n l) := by
  have := cfd_meas d n l
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have a : MeasurableSet {x : Fin n → Ed d | ⟪x i, cfd d n l x⟫ ≤ 0} := measurableSet_le (by fun_prop) measurable_const
  exact (MeasurableSet.const _).inter a

theorem vsv_meas (d n l : ℕ) : Measurable (vsv d n l) :=
  (rcv_meas d n l).add (Measurable.ite (measurableSet_eq_fun (cfd_meas d n l) measurable_const) measurable_const measurable_const)

theorem wnv_meas (d n : ℕ) : Measurable (wnv d n) := by
  classical
  refine measurable_findGreatest fun l _ => ?_
  have : {x : Fin n → Ed d | ∀ l' ≤ lgn n, vsv d n l x ≤ vsv d n l' x} = ⋂ l', ⋂ (_ : l' ≤ lgn n), {x | vsv d n l x ≤ vsv d n l' x} := by ext x; simp
  rw [this]
  exact MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => measurableSet_le (vsv_meas d n l) (vsv_meas d n l')

theorem esv_meas (d n : ℕ) : Measurable (esv d n) := by
  have h : Measurable fun q : ℕ × (Fin n → Ed d) => cfd d n q.1 q.2 := measurable_from_prod_countable_right fun l => cfd_meas d n l
  have h2 : Measurable fun x : Fin n → Ed d => (wnv d n x, x) := (wnv_meas d n).prodMk measurable_id'
  have h3 := h.comp h2
  exact h3

theorem esv_or (d n : ℕ) (x : Fin n → Ed d) : ‖esv d n x‖ = 1 ∨ esv d n x = 0 := cfd_or _ _

/-! ### Rotations -/

theorem bk_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (b : Ed n) : bk (fun i => O (X i)) b = O (bk X b) := by
  unfold bk; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
theorem rm_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (w : Ed d) : rm (fun i => O (X i)) (O w) = rm X w := by
  ext i; exact O.inner_map_map _ _

theorem mpi_rot (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) (i : ℕ) : mpi S α (fun i => O (X i)) i = (O (mpi S α X i).1, (mpi S α X i).2) := by
  induction i with
  | zero =>
    change (mp0 : Mp (Ed d) n) = _
    refine Prod.ext ?_ rfl
    exact (map_zero O).symm
  | succ i ih =>
    have e1 : mpt (bk (fun i => O (X i)) (mpi S α X i).2.1) (O (mpi S α X i).1, (mpi S α X i).2) = O (mpt (bk X (mpi S α X i).2.1) (mpi S α X i)) := by
      unfold mpt; rw [bk_rot, map_sub, map_smul, map_smul]
    change mpx S α (fun i => O (X i)) (mpi S α (fun i => O (X i)) i) = _
    rw [ih, mpx, mpn, e1, dr_rot, rm_rot, O.norm_map]; rfl

theorem wtr_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (l : ℕ) (X : Fin n → Ed d) : wtr d n l (fun i => O (X i)) = O (wtr d n l X) := by unfold wtr; rw [mpi_rot]

theorem cfd_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (l : ℕ) (X : Fin n → Ed d) : cfd d n l (fun i => O (X i)) = O (cfd d n l X) := by
  have e (j : ℕ) : wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) fun i => O (X i)) = O (wtr d (n - Nat.sqrt n) j (fst (Nat.sub_le _ _) X)) := wtr_rot O j _
  unfold cfd
  simp only [e, ne_eq, map_eq_zero_iff O O.injective]
  split_ifs
  · rfl
  · exact (map_zero O).symm

theorem vsv_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (l : ℕ) (x : Fin n → Ed d) : vsv d n l (fun i => O (x i)) = vsv d n l x := by
  unfold vsv rcv; simp only [cfd_rot, O.inner_map_map, map_eq_zero_iff O O.injective]

theorem wnv_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → Ed d) : wnv d n (fun i => O (x i)) = wnv d n x := by
  unfold wnv; simp only [vsv_rot]

theorem esv_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (x : Fin n → Ed d) : esv d n (fun i => O (x i)) = O (esv d n x) := by
  unfold esv; rw [wnv_rot, cfd_rot]
end Full
