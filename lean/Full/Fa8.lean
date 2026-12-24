import Full.Fa7
/-! **One step of the iteration in the limit.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {V : ι → Type} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]

/-- Finite combinations with random coefficients. -/
theorem Nv.lin (s : Finset ℕ) {x : ℕ → ∀ k, Ω k → ℝ} {c b : ℕ → ℝ} {u u' : ℕ → ∀ k, Ω k → V k} (hx : ∀ j ∈ s, TP F P (x j) (c j)) (hu : ∀ j ∈ s, Nv F P (u j) (u' j))
    (hb : ∀ j ∈ s, TP F P (fun k ω => ‖u' j k ω‖) (b j)) : Nv F P (fun k ω => ∑ j ∈ s, x j k ω • u j k ω) fun k ω => ∑ j ∈ s, c j • u' j k ω :=
  Nv.sum s fun j hj => Nv.smul (hx j hj) (hb j hj) (hu j hj)
end

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}

theorem io_norm {G : Src → ℝ} (mG : Measurable G) (h : MemLp G 2 (rwm ν)) : TP (Rg r) (lP ν) (fun k ω => ‖io G k ω‖) √(∫ x, G x * G x ∂(rwm ν)) := (io_ip mG mG (h.integrable_mul h)).norm_sq

/-- The coefficient of `Φ i` on `Q j`. -/
def cq (ν : Measure ℝ) (Φ Q : ℕ → Src → ℝ) (i j : ℕ) : ℝ := ∫ x, Φ i x * Q j x ∂(rwm ν)

/-- The scalar recursion for `N` steps. The functions `Φ i` describe the scores, `Q i` their orthonormal sequence, `a i` the alignment, `l i` the average derivative, `D i` the norm before normalization,
and `g i k` the coefficients of the normal variables in the fitted values. -/
structure Slm (ν : Measure ℝ) (r : ℝ) (Φ Q : ℕ → Src → ℝ) (a l D : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (N : ℕ) : Prop where
  r0 : 0 < r
  G2 : MemLp (fun x : Src => x.1) 2 (rwm ν)
  X2 : ∀ k, MemLp (fun x : Src => x.2 k) 2 (rwm ν)
  mΦ : ∀ i < N, Measurable (Φ i)
  LΦ : ∀ i < N, MemLp (Φ i) 2 (rwm ν)
  mQ : ∀ i < N, Measurable (Q i)
  LQ : ∀ i < N, MemLp (Q i) 2 (rwm ν)
  on : ∀ i < N, ∀ j < N, ∫ x, Q i x * Q j x ∂(rwm ν) = if i = j then 1 else 0
  ex : ∀ i < N, ∀ x, Φ i x = ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * Q j x
  cp : ∀ i < N, 0 < cq ν Φ Q i i
  qx : ∀ j < N, ∀ k, j ≤ k → ∫ x : Src, x.2 k * Q j x ∂(rwm ν) = 0
  st : ∀ i < N, ∀ k < i, ∫ x : Src, x.2 k * Φ i x ∂(rwm ν) = l i * g i k
  Dp : ∀ i < N, 0 < D i
  De : ∀ i < N, D i ^ 2 = (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) ^ 2 + r * ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j ^ 2
  a0 : a 0 = 0
  as : ∀ i < N, a (i + 1) = (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) / D i
  gs : ∀ i < N, ∀ k ≤ i, g (i + 1) k = √r * cq ν Φ Q i k / D i

variable {Φ Q : ℕ → Src → ℝ} {a l D : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {N : ℕ}
variable {S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ} {v : ∀ k : ℕ × ℕ, Ed k.1}

/-- The state after `i` steps. -/
def Msz (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Mp (Ed k.1) k.2 := (lzs (S k) ((k.1:ℝ) / k.2) (v k) ω i).1
def qz (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.2 := qq (S k) ((k.1:ℝ) / k.2) (v k) ω i
def ez (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.1 := ee (S k) ((k.1:ℝ) / k.2) (v k) ω i
/-- The scores after `i` steps, divided by `√n`. -/
def bz (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.2 := (√(k.2:ℝ))⁻¹ • (Msz S v i k ω).2.1
/-- The limit of `ez`. -/
def evr (r : ℝ) (j : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.1 := (√r)⁻¹ • fvr j k ω

/-- What the induction carries. -/
structure Hw (ν : Measure ℝ) (r : ℝ) (Q : ℕ → Src → ℝ) (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) : Prop where
  w : TP (Rg r) (lP ν) (fun k ω => ⟪(Msz S v i k ω).1, v k⟫) (a i)
  g : ∀ j < i, TP (Rg r) (lP ν) (fun k ω => ⟪lax (v k) (Msz S v i k ω).1, ez S v j k ω⟫) (g i j)
  q : ∀ j < i, Nv (Rg r) (lP ν) (qz S v j) (io (Q j))
  e : ∀ j < i, Nv (Rg r) (lP ν) (ez S v j) (evr r j)

theorem evr_norm (hr : 0 < r) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ‖evr r j k ω‖) 1 := by
  have h := (fvr_norm (ν := ν) hr j).const_mul (√r)⁻¹
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne'] at h
  exact h.congr fun k ω => by rw [evr, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem v_norm (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) : TP (Rg r) (lP ν) (fun k _ => ‖v k‖) 1 := TP.of_tendsto (tendsto_const_nhds.congr' (hv.mono fun _ h => h.symm))

theorem fvr_er (hr : 0 < r) (i j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr i k ω, evr r j k ω⟫) (if i = j then √r else 0) := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    refine (((fvr_self (ν := ν) hr i).const_mul (√r)⁻¹).cast ?_).congr fun k ω => by rw [evr, real_inner_smul_right]
    rw [inv_mul_eq_div, Real.div_sqrt]
  · rw [if_neg h]
    exact (((fvr_ip (ν := ν) h).const_mul (√r)⁻¹).cast (mul_zero _)).congr fun k ω => by rw [evr, real_inner_smul_right]

namespace Slm
variable (H : Slm ν r Φ Q a l D g N)
include H

theorem qnorm {i : ℕ} (hi : i < N) : TP (Rg r) (lP ν) (fun k ω => ‖io (Q i) k ω‖) 1 :=
  (io_norm (H.mQ i hi) (H.LQ i hi)).cast (by rw [H.on i hi i hi, if_pos rfl, Real.sqrt_one])

theorem q_ip {i j : ℕ} (hi : i < N) (hj : j < N) : TP (Rg r) (lP ν) (fun k ω => ⟪io (Q i) k ω, io (Q j) k ω⟫) (if i = j then 1 else 0) :=
  (io_ip (H.mQ i hi) (H.mQ j hj) ((H.LQ i hi).integrable_mul (H.LQ j hj))).cast (H.on i hi j hj)

theorem fq {i j : ℕ} (hi : i < N) (hj : j < N) : TP (Rg r) (lP ν) (fun k ω => ⟪io (Φ i) k ω, io (Q j) k ω⟫) (cq ν Φ Q i j) :=
  io_ip (H.mΦ i hi) (H.mQ j hj) ((H.LΦ i hi).integrable_mul (H.LQ j hj))

/-- The scores in the orthonormal sequence. -/
theorem io_ex {i : ℕ} (hi : i < N) (k : ℕ × ℕ) (ω) : io (Φ i) k ω = ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • io (Q j) k ω := by
  have : Φ i = fun x => ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * Q j x := funext (H.ex i hi)
  conv_lhs => rw [this]
  rw [io_sum]
  exact Finset.sum_congr rfl fun j _ => io_smul _ _ _ _

/-- The inner product of a score and a normal variable. -/
theorem xi_sum {i k : ℕ} (hi : i < N) (hk : k < i) : ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * ∫ x : Src, x.2 k * Q j x ∂(rwm ν) = l i * g i k := by
  rw [← H.st i hi k hk]
  have e : (fun x : Src => x.2 k * Φ i x) = fun x => ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j * (x.2 k * Q j x) := funext fun x => by
    rw [H.ex i hi x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have i1 (j : ℕ) (hj : j ∈ Finset.range (i + 1)) : Integrable (fun x : Src => cq ν Φ Q i j * (x.2 k * Q j x)) (rwm ν) :=
    ((H.X2 k).integrable_mul (H.LQ j (by have := Finset.mem_range.mp hj; omega))).const_mul (cq ν Φ Q i j)
  rw [e, integral_finsetSum _ i1]
  exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm

/-- **The new left vector.** -/
theorem q_new (W : Hw ν r Q a g S v i) (hi : i < N) (hb : Nv (Rg r) (lP ν) (bz S v i) (io (Φ i))) : Nv (Rg r) (lP ν) (qz S v i) (io (Q i)) ∧
    ∀ j ≤ i, TP (Rg r) (lP ν) (fun k ω => ⟪bz S v i k ω, qz S v j k ω⟫) (cq ν Φ Q i j) := by
  have nb := io_norm (r := r) (H.mΦ i hi) (H.LΦ i hi)
  have c1 : ∀ j < i, TP (Rg r) (lP ν) (fun k ω => ⟪bz S v i k ω, qz S v j k ω⟫) (cq ν Φ Q i j) := fun j hj => hb.inner (W.q j hj) nb (H.qnorm (hj.trans hi)) (H.fq hi (hj.trans hi))
  have s1 := hb.sub (Nv.lin (Finset.range i) (x := fun j k ω => ⟪bz S v i k ω, qz S v j k ω⟫) (fun j hj => c1 j (Finset.mem_range.mp hj)) (fun j hj => W.q j (Finset.mem_range.mp hj))
    fun j hj => H.qnorm ((Finset.mem_range.mp hj).trans hi))
  have s2 := s1.congr (y' := fun k ω => cq ν Φ Q i i • io (Q i) k ω) (fun _ _ => rfl) fun k ω => by rw [H.io_ex hi, Finset.sum_range_succ, add_sub_cancel_left]
  have cp := H.cp i hi
  have n1 : TP (Rg r) (lP ν) (fun k ω => ‖cq ν Φ Q i i • io (Q i) k ω‖) (cq ν Φ Q i i) :=
    (((H.qnorm hi).const_mul (cq ν Φ Q i i)).cast (mul_one _)).congr fun k ω => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos cp]
  have s3 := (s2.dr n1 cp.ne').congr (x' := fun k ω => dr (bz S v i k ω - ∑ j ∈ Finset.range i, ⟪bz S v i k ω, qz S v j k ω⟫ • qz S v j k ω)) (y' := io (Q i)) (fun _ _ => rfl) fun k ω => by
    rw [smul_smul, inv_mul_cancel₀ cp.ne', one_smul]
  have s4 : Nv (Rg r) (lP ν) (qz S v i) (io (Q i)) := s3.congr' TP.empty <| (Rg.pos (l := r)).mono fun k k0 ω _ => by
    have e : bz S v i k ω - ∑ j ∈ Finset.range i, ⟪bz S v i k ω, qz S v j k ω⟫ • qz S v j k ω = (√(k.2:ℝ))⁻¹ • ((Msz S v i k ω).2.1 - ∑ j ∈ Finset.range i, ⟪(Msz S v i k ω).2.1, qz S v j k ω⟫ • qz S v j k ω) := by
      rw [smul_sub, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [bz, real_inner_smul_left, mul_smul]
    rw [e]
    exact (qq_eq ω i).trans (dr_smul (E := Ed k.2) _ (inv_pos.mpr (Real.sqrt_pos.mpr k0))).symm
  refine ⟨s4, fun j hj => ?_⟩
  rcases hj.lt_or_eq with h | h
  · exact c1 j h
  · subst h; exact hb.inner s4 nb (H.qnorm hi) (H.fq hi hi)

/-- The limit of the vector before normalization. -/
def _root_.Full.Zz (ν : Measure ℝ) (Φ Q : ℕ → Src → ℝ) (a l : ℕ → ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.1 :=
  (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) • v k + ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω

omit H in
theorem fvr_n (hr : 0 < r) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ‖fvr j k ω‖) √r := fvr_norm hr j

/-- Reply on the left to `q j`, divided by `√n`. -/
theorem lru_lim (W : Hw ν r Q a g S v i) (hi : i < N) (hq : Nv (Rg r) (lP ν) (qz S v i) (io (Q i))) {j : ℕ} (hj : j ≤ i) :
    Nv (Rg r) (lP ν) (fun k ω => (√(k.2:ℝ))⁻¹ • lru ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) j)
      fun k ω => ∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω := by
  have hr := H.r0
  have q' : Nv (Rg r) (lP ν) (qz S v j) (io (Q j)) := by
    rcases hj.lt_or_eq with h | h
    · exact W.q j h
    · subst h; exact hq
  have jN : j < N := by omega
  have b1 (m : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪io (fun x => x.2 m) k ω, qz S v j k ω⟫) (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) :=
    (Nv.refl _).inner q' (io_norm (by fun_prop) (H.X2 m)) (H.qnorm jN) (io_ip (by fun_prop) (H.mQ j jN) ((H.X2 m).integrable_mul (H.LQ j jN)))
  have b2 (m : ℕ) (hm : m < j) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr j k ω, ez S v m k ω⟫) 0 :=
    ((Nv.refl _).inner (W.e m (hm.trans_le hj)) (fvr_n hr j) (evr_norm hr m) (fvr_er hr j m)).cast (if_neg hm.ne')
  have s1 := Nv.lin (Finset.range j) (x := fun m k ω => ⟪io (fun x => x.2 m) k ω, qz S v j k ω⟫) (u := fun m => ez S v m) (fun m _ => b1 m) (fun m hm => W.e m ((Finset.mem_range.mp hm).trans_le hj)) fun m _ => evr_norm hr m
  have s2 := Nv.lin (Finset.range j) (x := fun m k ω => ⟪fvr j k ω, ez S v m k ω⟫) (u := fun m => ez S v m) (fun m hm => b2 m (Finset.mem_range.mp hm)) (fun m hm => W.e m ((Finset.mem_range.mp hm).trans_le hj)) fun m _ => evr_norm hr m
  refine (s1.add ((Nv.refl (fvr j)).sub s2)).congr (fun k ω => ?_) fun k ω => ?_
  · unfold lru fvr
    rw [smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by rw [io, real_inner_smul_left, mul_smul]; rfl
    · congr 1
      exact Finset.sum_congr rfl fun m _ => by rw [real_inner_smul_left, mul_smul]
  · simp only [zero_smul, Finset.sum_const_zero, sub_zero]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono hj) fun m _ hm => ?_).symm
    rw [H.qx j jN m (not_lt.mp fun h => hm (Finset.mem_range.mpr h)), zero_smul]
end Slm
end Full
