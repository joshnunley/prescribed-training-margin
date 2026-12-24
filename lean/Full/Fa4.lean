import Full.Fa3
/-! **The message passing iteration** on the data and its exact description by fresh replies. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- State of the iteration: the vector `w`, the scores `b` and the average derivative `L`. -/
abbrev Mp (E : Type) (n : ℕ) : Type := E × Ed n × ℝ

/-- The vector before normalization, `c / n - L w`, for the reply `c = Xᵀ b`. -/
def mpt (c : E) (s : Mp E n) : E := (n:ℝ)⁻¹ • c - s.2.2 • s.1

/-- One step from the reply `c = Xᵀ b` and the map `R` that gives the reply `X w`. The rule `S` gives the new scores and their average derivative from the old scores, the norm `D` and the fitted
values `y = X w - (α / D) b`. -/
def mpn (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (c : E) (R : E → Ed n) (s : Mp E n) : Mp E n :=
  (dr (mpt c s), S (s.2.1, ‖mpt c s‖, R (dr (mpt c s)) - (α / ‖mpt c s‖) • s.2.1))

/-- One step on the matrix `X`. -/
def mpx (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (X : Fin n → E) (s : Mp E n) : Mp E n := mpn S α (bk X s.2.1) (fun w => rm X w) s

/-- The initial state. -/
def mp0 : Mp E n := (0, cvc fun _ => 1, 0)

/-- **The iteration.** -/
def mpi (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (X : Fin n → E) : ℕ → Mp E n
  | 0 => mp0
  | i + 1 => mpx S α X (mpi S α X i)

/-! ### The description by fresh replies -/

/-- State with the orthonormal vectors on both sides. -/
abbrev Ls (E : Type) (n : ℕ) : Type := Mp E n × (ℕ → Ed n) × (ℕ → E)

/-- New orthonormal vector. -/
def ons {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (i : ℕ) (x : V) (u : ℕ → V) : V := dr (x - ∑ j ∈ Finset.range i, ⟪x, u j⟫ • u j)

/-- Reply on the left to the vector `q j`. -/
def lru (ω : Lz E n) (q : ℕ → Ed n) (e : ℕ → E) (j : ℕ) : E := ∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k + (ω.2 j - ∑ k ∈ Finset.range j, ⟪ω.2 j, e k⟫ • e k)

/-- Reply on the left to the scores. -/
def lcx (v : E) (ω : Lz E n) (i : ℕ) (b : Ed n) (q : ℕ → Ed n) (e : ℕ → E) : E :=
  ⟪cvc (gco ω), b⟫ • v + (∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • lru ω q e j - ⟪∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • lru ω q e j, v⟫ • v)

/-- Part off the axis. -/
def lax (v w : E) : E := w - ⟪w, v⟫ • v

/-- Reply on the right to the vector `e k`. -/
def lrz (ω : Lz E n) (q : ℕ → Ed n) (e : ℕ → E) (k : ℕ) : Ed n := ∑ j ∈ Finset.range (k + 1), ⟪ω.2 j, e k⟫ • q j + (cvc (bco ω k) - ∑ j ∈ Finset.range (k + 1), ⟪cvc (bco ω k), q j⟫ • q j)

/-- Reply on the right to the new vector. -/
def lxw (v : E) (ω : Lz E n) (i : ℕ) (q : ℕ → Ed n) (e : ℕ → E) (w : E) : Ed n := ⟪v, w⟫ • cvc (gco ω) + ∑ k ∈ Finset.range (i + 1), ⟪lax v w, e k⟫ • lrz ω q e k

/-- The new vectors on the left. -/
def lnq (i : ℕ) (s : Ls E n) : ℕ → Ed n := Function.update s.2.1 i (ons i s.1.2.1 s.2.1)
/-- The reply to the scores in state `s`. -/
def lnc (v : E) (ω : Lz E n) (i : ℕ) (s : Ls E n) : E := lcx v ω i s.1.2.1 (lnq i s) s.2.2
/-- The new vectors on the right. -/
def lne (v : E) (ω : Lz E n) (i : ℕ) (s : Ls E n) : ℕ → E := Function.update s.2.2 i (ons i (lax v (dr (mpt (lnc v ω i s) s.1))) s.2.2)

/-- One step from fresh replies. -/
def lsn (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (v : E) (ω : Lz E n) (i : ℕ) (s : Ls E n) : Ls E n := (mpn S α (lnc v ω i s) (lxw v ω i (lnq i s) (lne v ω i s)) s.1, lnq i s, lne v ω i s)

/-- The iteration from fresh replies. -/
def lzs (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (v : E) (ω : Lz E n) : ℕ → Ls E n
  | 0 => (mp0, 0, 0)
  | i + 1 => lsn S α v ω i (lzs S α v ω i)

/-- The orthonormal vectors on the left. -/
def qq (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (v : E) (ω : Lz E n) (k : ℕ) : Ed n := (lzs S α v ω (k + 1)).2.1 k
/-- The orthonormal vectors on the right. -/
def ee (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (v : E) (ω : Lz E n) (k : ℕ) : E := (lzs S α v ω (k + 1)).2.2 k

variable {S : Ed n × ℝ × Ed n → Ed n × ℝ} {α : ℝ} {v : E}

theorem lzs_q (ω : Lz E n) {i j : ℕ} (h : j < i) : (lzs S α v ω i).2.1 j = qq S α v ω j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [← ih h]
      change Function.update _ i _ j = _
      rw [Function.update_of_ne h.ne]
    · subst h; rfl

theorem lzs_e (ω : Lz E n) {i j : ℕ} (h : j < i) : (lzs S α v ω i).2.2 j = ee S α v ω j := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [← ih h]
      change Function.update _ i _ j = _
      rw [Function.update_of_ne h.ne]
    · subst h; rfl

theorem ons_congr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {i : ℕ} (x : V) {u u' : ℕ → V} (h : ∀ j < i, u j = u' j) : ons i x u = ons i x u' := by
  unfold ons
  rw [Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]]

theorem qq_eq (ω : Lz E n) (i : ℕ) : qq S α v ω i = ons i (lzs S α v ω i).1.2.1 (qq S α v ω) := by
  rw [← ons_congr _ fun j hj => lzs_q ω hj]
  change Function.update _ i _ i = _
  rw [Function.update_self]

theorem ee_eq (ω : Lz E n) (i : ℕ) : ee S α v ω i = ons i (lax v (lzs S α v ω (i + 1)).1.1) (ee S α v ω) := by
  rw [← ons_congr _ fun j hj => lzs_e ω hj]
  change Function.update _ i _ i = _
  rw [Function.update_self]; rfl

theorem qq_gs (ω : Lz E n) (N : ℕ) : GSo (fun i => (lzs S α v ω i).1.2.1) (qq S α v ω) N := fun i _ => qq_eq ω i
theorem ee_gs (ω : Lz E n) (N : ℕ) : GSo (fun i => lax v (lzs S α v ω (i + 1)).1.1) (ee S α v ω) N := fun i _ => ee_eq ω i

theorem lru_congr (ω : Lz E n) {q q' : ℕ → Ed n} {e e' : ℕ → E} {j : ℕ} (hq : q j = q' j) (he : ∀ k < j, e k = e' k) : lru ω q e j = lru ω q' e' j := by
  unfold lru
  have a1 : ∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k = ∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q' j⟫ • e' k := Finset.sum_congr rfl fun k hk => by rw [hq, he k (Finset.mem_range.mp hk)]
  have a2 : ∑ k ∈ Finset.range j, ⟪ω.2 j, e k⟫ • e k = ∑ k ∈ Finset.range j, ⟪ω.2 j, e' k⟫ • e' k := Finset.sum_congr rfl fun k hk => by rw [he k (Finset.mem_range.mp hk)]
  rw [a1, a2]

theorem lcx_congr (ω : Lz E n) {q q' : ℕ → Ed n} {e e' : ℕ → E} {i : ℕ} (b : Ed n) (hq : ∀ j ≤ i, q j = q' j) (he : ∀ k < i, e k = e' k) : lcx v ω i b q e = lcx v ω i b q' e' := by
  unfold lcx
  have : ∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • lru ω q e j = ∑ j ∈ Finset.range (i + 1), ⟪b, q' j⟫ • lru ω q' e' j := Finset.sum_congr rfl fun j hj => by
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hq j hj, lru_congr ω (hq j hj) fun k hk => he k (hk.trans_le hj)]
  rw [this]

theorem lrz_congr (ω : Lz E n) {q q' : ℕ → Ed n} {e e' : ℕ → E} {k : ℕ} (hq : ∀ j ≤ k, q j = q' j) (he : e k = e' k) : lrz ω q e k = lrz ω q' e' k := by
  unfold lrz
  have a1 : ∑ j ∈ Finset.range (k + 1), ⟪ω.2 j, e k⟫ • q j = ∑ j ∈ Finset.range (k + 1), ⟪ω.2 j, e' k⟫ • q' j := Finset.sum_congr rfl fun j hj => by rw [hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), he]
  have a2 : ∑ j ∈ Finset.range (k + 1), ⟪cvc (bco ω k), q j⟫ • q j = ∑ j ∈ Finset.range (k + 1), ⟪cvc (bco ω k), q' j⟫ • q' j := Finset.sum_congr rfl fun j hj => by rw [hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [a1, a2]

theorem lxw_congr (ω : Lz E n) {q q' : ℕ → Ed n} {e e' : ℕ → E} {i : ℕ} (w : E) (hq : ∀ j ≤ i, q j = q' j) (he : ∀ k ≤ i, e k = e' k) : lxw v ω i q e w = lxw v ω i q' e' w := by
  unfold lxw
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [he k hk, lrz_congr ω (fun j hj => hq j (hj.trans hk)) (he k hk)]

theorem lnq_eq (ω : Lz E n) {i j : ℕ} (h : j ≤ i) : lnq i (lzs S α v ω i) j = qq S α v ω j := lzs_q (S := S) (α := α) (v := v) ω (Nat.lt_succ_of_le h)
theorem lne_eq (ω : Lz E n) {i j : ℕ} (h : j ≤ i) : lne v ω i (lzs S α v ω i) j = ee S α v ω j := lzs_e (S := S) (α := α) (v := v) ω (Nat.lt_succ_of_le h)

/-- The reply to the scores in terms of all orthonormal vectors. -/
theorem lnc_eq (ω : Lz E n) (i : ℕ) : lnc v ω i (lzs S α v ω i) = lcx v ω i (lzs S α v ω i).1.2.1 (qq S α v ω) (ee S α v ω) := lcx_congr ω _ (fun _ hj => lnq_eq ω hj) fun _ hk => lzs_e ω hk

/-- **One step** in terms of all orthonormal vectors. -/
theorem lzs_succ (ω : Lz E n) (i : ℕ) : (lzs S α v ω (i + 1)).1 = mpn S α (lcx v ω i (lzs S α v ω i).1.2.1 (qq S α v ω) (ee S α v ω)) (lxw v ω i (qq S α v ω) (ee S α v ω)) (lzs S α v ω i).1 := by
  change mpn S α (lnc v ω i (lzs S α v ω i)) (lxw v ω i (lnq i (lzs S α v ω i)) (lne v ω i (lzs S α v ω i))) (lzs S α v ω i).1 = _
  rw [lnc_eq]
  have : lxw v ω i (lnq i (lzs S α v ω i)) (lne v ω i (lzs S α v ω i)) = lxw v ω i (qq S α v ω) (ee S α v ω) := funext fun w => lxw_congr ω w (fun _ hj => lnq_eq ω hj) fun _ hk => lne_eq ω hk
  rw [this]

/-- The matrix built from fresh replies, with `N` steps. -/
def lzX (S : Ed n × ℝ × Ed n → Ed n × ℝ) (α : ℝ) (v : E) (N : ℕ) (p : Lz E n × (Fin n → E)) : Fin n → E :=
  sgw v (gco p.1) (rpz (qq S α v p.1) (ee S α v p.1) p.1.2 (bco p.1) 0 N p.2)

/-- **The iteration on the matrix built from fresh replies** is the iteration from fresh replies. -/
theorem mpi_lzs (N : ℕ) (p : Lz E n × (Fin n → E)) (i : ℕ) (hi : i ≤ N) : mpi S α (lzX S α v N p) i = (lzs S α v p.1 i).1 := by
  obtain ⟨ω, m⟩ := p
  induction i with
  | zero => rfl
  | succ i ih =>
    have gq := qq_gs (S := S) (α := α) (v := v) ω N
    have ge := ee_gs (S := S) (α := α) (v := v) ω N
    set Z := rpz (qq S α v ω) (ee S α v ω) ω.2 (bco ω) 0 N m with hZ
    have r1 (b : Ed n) (hb : b = ∑ j ∈ Finset.range (i + 1), ⟪b, qq S α v ω j⟫ • qq S α v ω j) : bk (sgw v (gco ω) Z) b = lcx v ω i b (qq S α v ω) (ee S α v ω) := by
      have : bk Z b = ∑ j ∈ Finset.range (i + 1), ⟪b, qq S α v ω j⟫ • lru ω (qq S α v ω) (ee S α v ω) j := by
        conv_lhs => rw [hb]
        rw [bk_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        rw [bk_smul]
        rcases gq.zo (show j < N by omega) with h | h
        · rw [hZ, bk_rpz (N := N) (fun a ha b hb hab => gq.orth ha hb hab) (fun a ha b hb hab => ge.orth ha hb hab) m N 0 j (by omega) (Nat.zero_le _) (by omega) h, ← Finset.range_eq_Ico]; rfl
        · rw [h, inner_zero_right, zero_smul, zero_smul]
      rw [bk_sgw, this]; rfl
    have r2 (w : E) (hw : lax v w = ∑ k ∈ Finset.range (i + 1), ⟪lax v w, ee S α v ω k⟫ • ee S α v ω k) : rm (sgw v (gco ω) Z) w = lxw v ω i (qq S α v ω) (ee S α v ω) w := by
      have : rm Z (lax v w) = ∑ k ∈ Finset.range (i + 1), ⟪lax v w, ee S α v ω k⟫ • lrz ω (qq S α v ω) (ee S α v ω) k := by
        conv_lhs => rw [hw]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_range.mp hk
        rw [map_smul]
        rcases ge.zo (show k < N by omega) with h | h
        · rw [hZ, rm_rpz (N := N) (fun a ha b hb hab => gq.orth ha hb hab) (fun a ha b hb hab => ge.orth ha hb hab) m N 0 k (by omega) (Nat.zero_le _) (by omega) h, ← Finset.range_eq_Ico]; rfl
        · rw [h, inner_zero_right, zero_smul, zero_smul]
      rw [rm_sgw]
      exact congrArg _ this
    rw [mpi, ih (by omega), lzs_succ]
    change mpn S α (bk (sgw v (gco ω) Z) _) (fun w => rm (sgw v (gco ω) Z) w) _ = _
    have hs := gq.span (show i < N by omega)
    have h1 := r1 _ hs
    have he := ge.span (show i < N by omega)
    beta_reduce at he
    rw [lzs_succ] at he
    rw [h1]
    have h2 : rm (sgw v (gco ω) Z) (dr (mpt (lcx v ω i (lzs S α v ω i).1.2.1 (qq S α v ω) (ee S α v ω)) (lzs S α v ω i).1)) = _ := r2 _ he
    unfold mpn
    beta_reduce
    rw [h2]
end Full
