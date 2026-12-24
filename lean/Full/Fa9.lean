import Full.Fa8
/-! **The new direction in the limit.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {V : ι → Type} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]

/-- Inner products of finite combinations. -/
theorem tp_sum1 (s : Finset ℕ) (a : ℕ → ℝ) {c : ℕ → ℝ} {u : ℕ → ∀ k, Ω k → V k} {w : ∀ k, Ω k → V k} (h : ∀ i ∈ s, TP F P (fun k ω => ⟪u i k ω, w k ω⟫) (c i)) :
    TP F P (fun k ω => ⟪∑ i ∈ s, a i • u i k ω, w k ω⟫) (∑ i ∈ s, a i * c i) :=
  (TP.sum s fun i hi => (h i hi).const_mul (a i)).congr fun k ω => by
    rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _

theorem tp_comm {u w : ∀ k, Ω k → V k} {c : ℝ} (h : TP F P (fun k ω => ⟪u k ω, w k ω⟫) c) : TP F P (fun k ω => ⟪w k ω, u k ω⟫) c := h.congr fun _ _ => real_inner_comm _ _

theorem tp_add {u u' w : ∀ k, Ω k → V k} {c c' : ℝ} (h : TP F P (fun k ω => ⟪u k ω, w k ω⟫) c) (h' : TP F P (fun k ω => ⟪u' k ω, w k ω⟫) c') : TP F P (fun k ω => ⟪u k ω + u' k ω, w k ω⟫) (c + c') :=
  (h.add h').congr fun _ _ => inner_add_left _ _ _

theorem tp_smul (a : ℝ) {u w : ∀ k, Ω k → V k} {c : ℝ} (h : TP F P (fun k ω => ⟪u k ω, w k ω⟫) c) : TP F P (fun k ω => ⟪a • u k ω, w k ω⟫) (a * c) := (h.const_mul a).congr fun _ _ => real_inner_smul_left _ _ _

/-- Combinations of nearly orthogonal vectors. -/
theorem tp_sq (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} {u : ℕ → ∀ k, Ω k → V k} (h : ∀ j m, TP F P (fun k ω => ⟪u j k ω, u m k ω⟫) (if m = j then r else 0)) :
    TP F P (fun k ω => ⟪∑ j ∈ s, a j • u j k ω, ∑ j ∈ s, a j • u j k ω⟫) (r * ∑ j ∈ s, a j ^ 2) := by
  have h1 (m : ℕ) (hm : m ∈ s) : TP F P (fun k ω => ⟪∑ j ∈ s, a j • u j k ω, u m k ω⟫) (a m * r) := by
    have := tp_sum1 s a fun j _ => h j m
    simpa only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hm] using this
  have h2 := tp_sum1 s a (w := fun k ω => ∑ j ∈ s, a j • u j k ω) fun m hm => tp_comm (h1 m hm)
  refine h2.cast ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
end

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}
variable {Φ Q : ℕ → Src → ℝ} {a l D : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {N i : ℕ}
variable {S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ} {v : ∀ k : ℕ × ℕ, Ed k.1}

theorem v_self (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) : TP (Rg r) (lP ν) (fun k _ => ⟪v k, v k⟫) 1 := TP.of_tendsto (tendsto_const_nhds.congr' (hv.mono fun k h => by beta_reduce; rw [real_inner_self_eq_norm_sq, h, one_pow]))

theorem evr_dir (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪evr r j k ω, v k⟫) 0 := (tp_smul (√r)⁻¹ (fvr_dir (ν := ν) hv j)).cast (mul_zero _)

theorem evr_ip (hr : 0 < r) (i j : ℕ) : ∃ c, TP (Rg r) (lP ν) (fun k ω => ⟪evr r i k ω, evr r j k ω⟫) c := ⟨_, tp_smul (√r)⁻¹ (fvr_er (ν := ν) hr i j)⟩

/-- Combinations of `v` and fresh vectors. -/
inductive Cbo (r : ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) : (∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.1) → Prop
  | dir : Cbo r v fun k _ => v k
  | vec (j : ℕ) : Cbo r v (evr r j)
  | add {x y} : Cbo r v x → Cbo r v y → Cbo r v fun k ω => x k ω + y k ω
  | smul (c : ℝ) {x} : Cbo r v x → Cbo r v fun k ω => c • x k ω

namespace Cbo
variable {x y : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.1}

theorem fv (hr : 0 < r) (j : ℕ) : Cbo r v (fvr j) := by
  have : (fvr j : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.1) = fun k ω => √r • evr r j k ω := by
    funext k ω; rw [evr, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_smul]
  rw [this]; exact (Cbo.vec j).smul _

theorem sum (s : Finset ℕ) {f : ℕ → ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.1} (h : ∀ j ∈ s, Cbo r v (f j)) : Cbo r v fun k ω => ∑ j ∈ s, f j k ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (fun (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) => ∑ j ∈ (∅ : Finset ℕ), f j k ω) = fun k _ => (0:ℝ) • v k := by funext k ω; simp
    rw [this]; exact Cbo.dir.smul 0
  | insert i s hi ih =>
    have : (fun (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) => ∑ j ∈ insert i s, f j k ω) = fun k ω => f i k ω + ∑ j ∈ s, f j k ω := by funext k ω; rw [Finset.sum_insert hi]
    rw [this]; exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ip (hr : 0 < r) (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (hx : Cbo r v x) (hy : Cbo r v y) : ∃ c, TP (Rg r) (lP ν) (fun k ω => ⟪x k ω, y k ω⟫) c := by
  induction hx with
  | dir =>
    induction hy with
    | dir => exact ⟨1, v_self hv⟩
    | vec j => exact ⟨0, tp_comm (evr_dir hv j)⟩
    | add _ _ h1 h2 => obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a + b, tp_comm (tp_add (tp_comm ha) (tp_comm hb))⟩
    | smul c _ h => obtain ⟨a, ha⟩ := h; exact ⟨c * a, tp_comm (tp_smul c (tp_comm ha))⟩
  | vec i =>
    induction hy with
    | dir => exact ⟨0, evr_dir hv i⟩
    | vec j => exact evr_ip hr i j
    | add _ _ h1 h2 => obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a + b, tp_comm (tp_add (tp_comm ha) (tp_comm hb))⟩
    | smul c _ h => obtain ⟨a, ha⟩ := h; exact ⟨c * a, tp_comm (tp_smul c (tp_comm ha))⟩
  | add _ _ h1 h2 => obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a + b, tp_add ha hb⟩
  | smul c _ h => obtain ⟨a, ha⟩ := h; exact ⟨c * a, tp_smul c ha⟩

theorem norm (hr : 0 < r) (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (hx : Cbo r v x) : ∃ c, TP (Rg r) (lP ν) (fun k ω => ‖x k ω‖) c := by
  obtain ⟨c, hc⟩ := ip (ν := ν) hr hv hx hx
  exact ⟨_, hc.norm_sq⟩
end Cbo

/-- The direction after `i` steps through its orthonormal sequence. -/
theorem lax_ex (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : lax (v k) (Msz S v i k ω).1 = ∑ m ∈ Finset.range i, ⟪lax (v k) (Msz S v i k ω).1, ez S v m k ω⟫ • ez S v m k ω := by
  cases i with
  | zero =>
    have : (Msz S v 0 k ω).1 = 0 := rfl
    rw [this]; simp [lax]
  | succ i => exact (ee_gs (S := S k) (α := (k.1:ℝ) / k.2) (v := v k) ω (i + 1)).span (Nat.lt_succ_self i)

namespace Slm
variable (H : Slm ν r Φ Q a l D g N)
include H

omit H in
theorem w_lim (hr : 0 < r) (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (W : Hw ν r Q a g S v i) : Nv (Rg r) (lP ν) (fun k ω => (Msz S v i k ω).1) fun k ω => a i • v k + ∑ m ∈ Finset.range i, g i m • evr r m k ω := by
  have s1 := Nv.lin (Finset.range i) (x := fun m k ω => ⟪lax (v k) (Msz S v i k ω).1, ez S v m k ω⟫) (u := fun m => ez S v m) (fun m hm => W.g m (Finset.mem_range.mp hm)) (fun m hm => W.e m (Finset.mem_range.mp hm))
    fun m _ => evr_norm hr m
  have s2 := Nv.smul W.w (v_norm hv) (Nv.refl fun k _ => v k)
  refine (s2.add s1).congr (fun k ω => ?_) fun _ _ => rfl
  rw [← lax_ex, lax]; abel

/-- **The limit of the reply to the scores.** -/
theorem c_lim (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (W : Hw ν r Q a g S v i) (hi : i < N) (hb : Nv (Rg r) (lP ν) (bz S v i) (io (Φ i))) :
    Nv (Rg r) (lP ν) (fun k ω => (k.2:ℝ)⁻¹ • lcx (v k) ω i (Msz S v i k ω).2.1 (fun j => qz S v j k ω) (fun j => ez S v j k ω))
      fun k ω => (∫ x : Src, x.1 * Φ i x ∂(rwm ν)) • v k + ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • (∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω) := by
  have hr := H.r0
  obtain ⟨hq, hc⟩ := H.q_new W hi hb
  have cb (j : ℕ) : Cbo r v fun k ω => ∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω := (Cbo.sum _ fun m _ => (Cbo.vec m).smul _).add (Cbo.fv hr j)
  choose b hb' using fun j => (cb j).norm (ν := ν) hr hv
  have s1 := Nv.lin (Finset.range (i + 1)) (x := fun j k ω => ⟪bz S v i k ω, qz S v j k ω⟫) (u := fun j k ω => (√(k.2:ℝ))⁻¹ • lru ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) j)
    (fun j hj => hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (fun j hj => H.lru_lim W hi hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) fun j _ => hb' j
  have cU : Cbo r v fun k ω => ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • (∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω) := Cbo.sum _ fun j _ => (cb j).smul _
  obtain ⟨bU, hU⟩ := cU.norm (ν := ν) hr hv
  have d1 (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω, v k⟫) 0 :=
    (tp_add (tp_sum1 _ _ fun m _ => evr_dir (ν := ν) hv m) (fvr_dir hv j)).cast (by simp)
  have d2 : TP (Rg r) (lP ν) (fun k ω => ⟪∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • (∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω), v k⟫) 0 :=
    (tp_sum1 _ _ fun j _ => d1 j).cast (by simp)
  have d3 := s1.inner (Nv.refl fun k _ => v k) hU (v_norm hv) d2
  have s2 := Nv.smul d3 (v_norm hv) (Nv.refl fun k _ => v k)
  have g1' : TP (Rg r) (lP ν) (fun k ω => ⟪io (fun x => x.1) k ω, bz S v i k ω⟫) (∫ x : Src, x.1 * Φ i x ∂(rwm ν)) :=
    (Nv.refl _).inner hb (io_norm (by fun_prop) H.G2) (io_norm (H.mΦ i hi) (H.LΦ i hi)) (io_ip (by fun_prop) (H.mΦ i hi) (H.G2.integrable_mul (H.LΦ i hi)))
  have s3 := Nv.smul g1' (v_norm hv) (Nv.refl fun k _ => v k)
  refine (s3.add (s1.sub s2)).congr (fun k ω => ?_) fun k ω => by rw [zero_smul, sub_zero]
  have e1 : (k.2:ℝ)⁻¹ • ∑ j ∈ Finset.range (i + 1), ⟪(Msz S v i k ω).2.1, qz S v j k ω⟫ • lru ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) j =
      ∑ j ∈ Finset.range (i + 1), ⟪bz S v i k ω, qz S v j k ω⟫ • (√(k.2:ℝ))⁻¹ • lru ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bz, real_inner_smul_left, smul_smul, smul_smul, ← inv_sq_n]; congr 1; ring
  have e2 : (k.2:ℝ)⁻¹ * ⟪cvc (gco ω), (Msz S v i k ω).2.1⟫ = ⟪io (fun x => x.1) k ω, bz S v i k ω⟫ := by
    rw [bz, io, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_sq_n]; rfl
  unfold lcx
  rw [smul_add, smul_sub, smul_smul, smul_smul, e2, ← real_inner_smul_left, e1]

/-- The vector before normalization. -/
def _root_.Full.ttz (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.1 :=
  mpt (lcx (v k) ω i (Msz S v i k ω).2.1 (fun j => qz S v j k ω) (fun j => ez S v j k ω)) (Msz S v i k ω)

omit H in
theorem cZ (hr : 0 < r) (i : ℕ) : Cbo r v (Zz ν Φ Q a l v i) := (Cbo.dir.smul _).add (Cbo.sum _ fun j _ => (Cbo.fv hr j).smul _)

/-- **The limit of the vector before normalization.** The corrections cancel. -/
theorem t_lim (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (W : Hw ν r Q a g S v i) (hi : i < N) (hb : Nv (Rg r) (lP ν) (bz S v i) (io (Φ i))) (hL : TP (Rg r) (lP ν) (fun k ω => (Msz S v i k ω).2.2) (l i)) :
    Nv (Rg r) (lP ν) (ttz S v i) (Zz ν Φ Q a l v i) := by
  have hr := H.r0
  have cw : Cbo r v fun k ω => a i • v k + ∑ m ∈ Finset.range i, g i m • evr r m k ω := (Cbo.dir.smul _).add (Cbo.sum _ fun m _ => (Cbo.vec m).smul _)
  obtain ⟨b, hb'⟩ := cw.norm (ν := ν) hr hv
  refine ((H.c_lim hv W hi hb).sub (Nv.smul hL hb' (w_lim hr hv W))).congr (fun _ _ => rfl) fun k ω => ?_
  have e : ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • (∑ m ∈ Finset.range i, (∫ x : Src, x.2 m * Q j x ∂(rwm ν)) • evr r m k ω + fvr j k ω) =
      ∑ m ∈ Finset.range i, (l i * g i m) • evr r m k ω + ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← H.xi_sum hi (Finset.mem_range.mp hm), Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
  rw [e, Zz, smul_add, Finset.smul_sum, sub_smul, smul_smul]
  have e2 : ∑ m ∈ Finset.range i, l i • g i m • evr r m k ω = ∑ m ∈ Finset.range i, (l i * g i m) • evr r m k ω := Finset.sum_congr rfl fun m _ => smul_smul _ _ _
  rw [e2]; abel

omit H in
/-- Inner products of the fresh part. -/
theorem fr_self (hr : 0 < r) (i : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω, ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω⟫) (r * ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j ^ 2) := by
  refine tp_sq (Finset.range (i + 1)) (cq ν Φ Q i) (u := fvr) fun j m => ?_
  by_cases h : m = j
  · subst h; rw [if_pos rfl]; exact fvr_self hr m
  · rw [if_neg h]; exact fvr_ip (Ne.symm h)

omit H in
theorem fr_dir (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (i : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω, v k⟫) 0 :=
  (tp_sum1 _ _ fun j _ => fvr_dir hv j).cast (by simp)

theorem Z_norm (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (hi : i < N) : TP (Rg r) (lP ν) (fun k ω => ‖Zz ν Φ Q a l v i k ω‖) (D i) := by
  have hr := H.r0
  have h1 := fr_self (ν := ν) (Φ := Φ) (Q := Q) hr i
  have h2 := fr_dir (ν := ν) (Φ := Φ) (Q := Q) hv i
  have x1 := tp_add (tp_smul (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) (v_self (ν := ν) hv)) h2
  have x2 := tp_add (tp_smul (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) (tp_comm h2)) h1
  have x3 := tp_add (tp_smul (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) (tp_comm x1)) (tp_comm x2)
  refine (x3.norm_sq (y := Zz ν Φ Q a l v i)).cast ?_
  rw [← Real.sqrt_sq (H.Dp i hi).le, H.De i hi]; congr 1; ring

theorem Z_dir (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (i : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪Zz ν Φ Q a l v i k ω, v k⟫) (∫ x : Src, x.1 * Φ i x ∂(rwm ν) - l i * a i) :=
  (tp_add (tp_smul _ (v_self hv)) (fr_dir hv i)).cast (by ring)
end Slm
end Full
