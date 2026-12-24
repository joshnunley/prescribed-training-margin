import Full.Fa9
/-! **The fitted values in the limit.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ}
variable {Φ Q : ℕ → Src → ℝ} {a l D : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {N i : ℕ}
variable {S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ} {v : ∀ k : ℕ × ℕ, Ed k.1}

/-- The corrected fitted values. -/
def yz (S : ∀ k : ℕ × ℕ, Ed k.2 × ℝ × Ed k.2 → Ed k.2 × ℝ) (v : ∀ k : ℕ × ℕ, Ed k.1) (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Ed k.2 :=
  lxw (v k) ω i (fun j => qz S v j k ω) (fun j => ez S v j k ω) (dr (ttz S v i k ω)) - ((k.1:ℝ) / k.2 / ‖ttz S v i k ω‖) • (Msz S v i k ω).2.1

theorem Msz_succ (i : ℕ) (k : ℕ × ℕ) (ω : Lz (Ed k.1) k.2) : Msz S v (i + 1) k ω = (dr (ttz S v i k ω), S k ((Msz S v i k ω).2.1, ‖ttz S v i k ω‖, yz S v i k ω)) := lzs_succ ω i

/-- Limit of the fitted values: `a G + ∑ g k ξ_k`. -/
def Bfi (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (i : ℕ) (x : Src) : ℝ := a i * x.1 + ∑ k ∈ Finset.range i, g i k * x.2 k

namespace Slm
variable (H : Slm ν r Φ Q a l D g N)
include H

/-- Everything known after the transposed product. -/
theorem step_w (hv : ∀ᶠ k in Rg r, ‖v k‖ = 1) (W : Hw ν r Q a g S v i) (hi : i < N) (hb : Nv (Rg r) (lP ν) (bz S v i) (io (Φ i))) (hL : TP (Rg r) (lP ν) (fun k ω => (Msz S v i k ω).2.2) (l i)) :
    TP (Rg r) (lP ν) (fun k ω => ‖ttz S v i k ω‖) (D i) ∧ Hw ν r Q a g S v (i + 1) := by
  have hr := H.r0
  have sr := Real.sqrt_pos.mpr hr
  have dp := H.Dp i hi
  have T := H.t_lim hv W hi hb hL
  have Zn := H.Z_norm (v := v) hv hi
  have Tn := T.norm Zn
  have w1 : Nv (Rg r) (lP ν) (fun k ω => (Msz S v (i + 1) k ω).1) fun k ω => (D i)⁻¹ • Zz ν Φ Q a l v i k ω := (T.dr Zn dp.ne').congr (fun k ω => by rw [Msz_succ]) fun _ _ => rfl
  have cZ' : Cbo r v fun k ω => (D i)⁻¹ • Zz ν Φ Q a l v i k ω := (cZ hr i).smul _
  obtain ⟨b1, hb1⟩ := cZ'.norm (ν := ν) hr hv
  have w2 : TP (Rg r) (lP ν) (fun k ω => ⟪(Msz S v (i + 1) k ω).1, v k⟫) (a (i + 1)) :=
    (w1.inner (Nv.refl fun k _ => v k) hb1 (v_norm hv) (tp_smul _ (H.Z_dir hv i))).cast (by rw [H.as i hi, div_eq_inv_mul])
  have l1 : Nv (Rg r) (lP ν) (fun k ω => lax (v k) (Msz S v (i + 1) k ω).1) fun k ω => (D i)⁻¹ • ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω :=
    (w1.sub (Nv.smul w2 (v_norm hv) (Nv.refl fun k _ => v k))).congr (fun _ _ => rfl) fun k ω => by
      rw [Zz, smul_add, smul_smul, ← div_eq_inv_mul, ← H.as i hi, add_sub_cancel_left]
  have cF : Cbo r v fun k ω => (D i)⁻¹ • ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω := (Cbo.sum _ fun j _ => (Cbo.fv hr j).smul _).smul _
  obtain ⟨b2, hb2⟩ := cF.norm (ν := ν) hr hv
  have gl (m : ℕ) (hm : m ≤ i) : TP (Rg r) (lP ν) (fun k ω => ⟪(D i)⁻¹ • ∑ j ∈ Finset.range (i + 1), cq ν Φ Q i j • fvr j k ω, evr r m k ω⟫) (g (i + 1) m) :=
    (tp_smul _ (tp_sum1 _ (cq ν Φ Q i) fun j _ => fvr_er hr j m)).cast (by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)), H.gs i hi m hm]; field_simp)
  have g1' (m : ℕ) (hm : m < i) : TP (Rg r) (lP ν) (fun k ω => ⟪lax (v k) (Msz S v (i + 1) k ω).1, ez S v m k ω⟫) (g (i + 1) m) := l1.inner (W.e m hm) hb2 (evr_norm hr m) (gl m hm.le)
  have s1 := l1.sub (Nv.lin (Finset.range i) (x := fun m k ω => ⟪lax (v k) (Msz S v (i + 1) k ω).1, ez S v m k ω⟫) (u := fun m => ez S v m) (fun m hm => g1' m (Finset.mem_range.mp hm))
    (fun m hm => W.e m (Finset.mem_range.mp hm)) fun m _ => evr_norm hr m)
  have cp := H.cp i hi
  have s2 := s1.congr (y' := fun k ω => (cq ν Φ Q i i / D i) • fvr i k ω) (fun _ _ => rfl) fun k ω => by
    rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]
    have e : ∑ m ∈ Finset.range i, g (i + 1) m • evr r m k ω = ∑ m ∈ Finset.range i, (D i)⁻¹ • cq ν Φ Q i m • fvr m k ω := Finset.sum_congr rfl fun m hm => by
      rw [H.gs i hi m (Finset.mem_range.mp hm).le, evr, smul_smul, smul_smul]; congr 1; field_simp
    rw [e, add_sub_cancel_left, smul_smul, div_eq_inv_mul]
  have cd : 0 < cq ν Φ Q i i / D i := div_pos cp dp
  have n1 : TP (Rg r) (lP ν) (fun k ω => ‖(cq ν Φ Q i i / D i) • fvr i k ω‖) (cq ν Φ Q i i / D i * √r) :=
    ((fvr_norm hr i).const_mul _).congr fun k ω => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos cd]
  have e1 : Nv (Rg r) (lP ν) (ez S v i) (evr r i) := (s2.dr n1 (mul_pos cd sr).ne').congr (fun k ω => ee_eq ω i) fun k ω => by
    rw [evr, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ cd.ne', one_mul]
  refine ⟨Tn, w2, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | h
    · exact g1' j h
    · subst h; exact l1.inner e1 hb2 (evr_norm hr j) (gl j le_rfl)
  · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | h
    · exact W.q j h
    · subst h; exact (H.q_new W hi hb).1
  · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | h
    · exact W.e j h
    · subst h; exact e1

/-- Reply on the right to `e m`, divided by `√n`. -/
theorem lrz_lim (W : Hw ν r Q a g S v (i + 1)) (hi : i < N) {m : ℕ} (hm : m ≤ i) :
    Nv (Rg r) (lP ν) (fun k ω => (√(k.2:ℝ))⁻¹ • lrz ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) m) fun k ω => √r • io (Q m) k ω + io (fun x => x.2 m) k ω := by
  have hr := H.r0
  have q' (j : ℕ) (hj : j ≤ m) : Nv (Rg r) (lP ν) (qz S v j) (io (Q j)) := W.q j (by omega)
  have b1 (j : ℕ) (hj : j ≤ m) : TP (Rg r) (lP ν) (fun k ω => ⟪io (fun x => x.2 m) k ω, qz S v j k ω⟫) 0 :=
    ((Nv.refl _).inner (q' j hj) (io_norm (by fun_prop) (H.X2 m)) (H.qnorm (by omega)) (io_ip (by fun_prop) (H.mQ j (by omega)) ((H.X2 m).integrable_mul (H.LQ j (by omega))))).cast (H.qx j (by omega) m hj)
  have b2 (j : ℕ) : TP (Rg r) (lP ν) (fun k ω => ⟪fvr j k ω, ez S v m k ω⟫) (if j = m then √r else 0) := (Nv.refl _).inner (W.e m (by omega)) (fvr_n hr j) (evr_norm hr m) (fvr_er hr j m)
  have s1 := Nv.lin (Finset.range (m + 1)) (x := fun j k ω => ⟪fvr j k ω, ez S v m k ω⟫) (u := fun j => qz S v j) (fun j _ => b2 j) (fun j hj => q' j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) fun j hj => H.qnorm (by have := Finset.mem_range.mp hj; omega)
  have s2 := Nv.lin (Finset.range (m + 1)) (x := fun j k ω => ⟪io (fun x => x.2 m) k ω, qz S v j k ω⟫) (u := fun j => qz S v j) (fun j hj => b1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    (fun j hj => q' j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) fun j hj => H.qnorm (by have := Finset.mem_range.mp hj; omega)
  refine (s1.add ((Nv.refl (io fun x => x.2 m)).sub s2)).congr (fun k ω => ?_) fun k ω => ?_
  · unfold lrz
    rw [smul_add, smul_sub, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [fvr, real_inner_smul_left, mul_smul]
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [io, real_inner_smul_left, mul_smul]; rfl
  · simp only [zero_smul, Finset.sum_const_zero, sub_zero, ite_smul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, if_true]

/-- **The limit of the corrected fitted values.** -/
theorem y_lim (W : Hw ν r Q a g S v (i + 1)) (hi : i < N) (hb : Nv (Rg r) (lP ν) (bz S v i) (io (Φ i))) (hT : TP (Rg r) (lP ν) (fun k ω => ‖ttz S v i k ω‖) (D i)) :
    Nv (Rg r) (lP ν) (fun k ω => (√(k.2:ℝ))⁻¹ • yz S v i k ω) (io (Bfi a g (i + 1))) := by
  have hr := H.r0
  have dp := H.Dp i hi
  have mx (m : ℕ) : Measurable fun x : Src => x.2 m := by fun_prop
  have nq (m : ℕ) (hm : m ≤ i) : TP (Rg r) (lP ν) (fun k ω => ‖√r • io (Q m) k ω + io (fun x => x.2 m) k ω‖) √(∫ x, (√r * Q m x + x.2 m) * (√r * Q m x + x.2 m) ∂(rwm ν)) :=
    (io_norm (((H.mQ m (by omega)).const_mul √r).add (mx m)) (((H.LQ m (by omega)).const_mul √r).add (H.X2 m))).congr fun k ω => by rw [← io_smul, ← io_add]; rfl
  have s1 := Nv.lin (Finset.range (i + 1)) (x := fun m k ω => ⟪lax (v k) (Msz S v (i + 1) k ω).1, ez S v m k ω⟫) (u := fun m k ω => (√(k.2:ℝ))⁻¹ • lrz ω (fun j => qz S v j k ω) (fun j => ez S v j k ω) m)
    (fun m hm => W.g m (Finset.mem_range.mp hm)) (fun m hm => H.lrz_lim W hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) fun m hm => nq m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have s2 := Nv.smul (tp_comm W.w) (io_norm (r := r) (ν := ν) (G := fun x : Src => x.1) (by fun_prop) H.G2) (Nv.refl _)
  have c1 : TP (Rg r) (lP ν) (fun k ω => (k.1:ℝ) / k.2 / ‖ttz S v i k ω‖) (r / D i) := (TP.of_tendsto Rg.ratio).div hT dp.ne'
  have s3 := Nv.smul c1 (io_norm (H.mΦ i hi) (H.LΦ i hi)) hb
  refine ((s2.add s1).sub s3).congr (fun k ω => ?_) fun k ω => ?_
  · unfold yz lxw
    rw [Msz_succ, smul_sub, smul_add, Finset.smul_sum]
    congr 1
    · congr 1
      · rw [io, smul_comm]; rfl
      · exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    · rw [bz, smul_comm]
  · have e0 : io (Bfi a g (i + 1)) k ω = a (i + 1) • io (fun x => x.1) k ω + ∑ m ∈ Finset.range (i + 1), g (i + 1) m • io (fun x => x.2 m) k ω := by
      unfold Bfi
      rw [io_add, io_smul, io_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ => io_smul _ _ _ _
    have e1 : ∑ m ∈ Finset.range (i + 1), g (i + 1) m • (√r • io (Q m) k ω + io (fun x => x.2 m) k ω) = (r / D i) • io (Φ i) k ω + ∑ m ∈ Finset.range (i + 1), g (i + 1) m • io (fun x => x.2 m) k ω := by
      simp only [smul_add, Finset.sum_add_distrib]
      congr 1
      rw [H.io_ex hi, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [H.gs i hi m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), smul_smul, smul_smul]
      congr 1
      rw [div_mul_eq_mul_div, mul_right_comm, Real.mul_self_sqrt hr.le]; ring
    rw [e0, e1]; abel
end Slm
end Full
