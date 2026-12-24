import Full.Fb6
/-! **The scalar recursion stays regular** while the alignment is below the fixed point. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r P : ℝ} {i m : ℕ}

/-- The second moment of the score at alignment `c`. -/
def Ihc (ν : Measure ℝ) (c : ℝ) : ℝ := ∫ p, phs ν c (Bsc c (1 - c ^ 2) p) ^ 2 ∂(ν.prod g1)

/-- The scalar condition: the recursion increases below `P`. -/
structure Esy (ν : Measure ℝ) (r P : ℝ) : Prop where
  L2 : MemLp (fun x : ℝ => x) 2 ν
  m0 : 0 < ∫ x, x ∂ν
  r0 : 0 < r
  P1 : P ≤ 1
  es : ∀ c, 0 < c → c < P → c ^ 2 < Ihc ν c / c ^ 2 / (Ihc ν c / c ^ 2 + r)

/-- Coefficients at one level: the alignment is in `(0, 1)` and the noise has the remaining variance. -/
structure Lvw (ν : Measure ℝ) (r : ℝ) (i : ℕ) : Prop where
  a0 : 0 < azz ν r i
  a1 : azz ν r i < 1
  gg : ∑ k ∈ Finset.range i, gzz ν r i k ^ 2 = 1 - azz ν r i ^ 2

namespace Lvw
variable (W : Lvw ν r (i + 1)) (hν : MemLp (fun x : ℝ => x) 2 ν)
include W

theorem q0 : 0 < 1 - azz ν r (i + 1) ^ 2 := by nlinarith [W.a0, W.a1]

theorem mP : Measurable (Phz ν r (i + 1)) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => azz ν r (i + 1) * x) (by fun_prop)
  rw [Phz_succ]; exact (msc_cont W.q0).measurable.comp (Bfi_meas _ _ _)

omit W in
theorem uP (k : ℕ) (hk : i + 1 ≤ k) (x : Src) (z : ℝ) : Phz ν r (i + 1) (upS k x z) = Phz ν r (i + 1) x := by
  rw [Phz_succ]
  beta_reduce
  congr 1
  unfold Bfi
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [upS_ne (by have := Finset.mem_range.mp hj; omega)]

include hν
theorem LP : MemLp (Phz ν r (i + 1)) 2 (rwm ν) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => azz ν r (i + 1) * x) (by fun_prop)
  rw [Phz_succ]; exact msc_L2 W.q0 (Bfi_meas _ _ _) (Bfi_L2 hν _ _ _)

/-- Second moment of the score and the signal part of the next vector. -/
theorem vals : ∫ x, Phz ν r (i + 1) x * Phz ν r (i + 1) x ∂(rwm ν) = Ihc ν (azz ν r (i + 1)) ∧
    azz ν r (i + 1) * (∫ x : Src, x.1 * Phz ν r (i + 1) x ∂(rwm ν) - lzz ν r (i + 1) * azz ν r (i + 1)) = Ihc ν (azz ν r (i + 1)) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => azz ν r (i + 1) * x) (by fun_prop)
  have cm := (msc_cont (M := ν.map fun x => azz ν r (i + 1) * x) W.q0).measurable
  have cd := (msd_cont (M := ν.map fun x => azz ν r (i + 1) * x) W.q0).measurable
  have e1 := (Bfi_int (ν := ν) (a := azz ν r) W.gg (F := fun p => msc (ν.map fun x => azz ν r (i + 1) * x) (1 - azz ν r (i + 1) ^ 2) p.2 ^ 2) (by fun_prop)).2
  have e2 := (Bfi_int (ν := ν) (a := azz ν r) W.gg (F := fun p => p.1 * msc (ν.map fun x => azz ν r (i + 1) * x) (1 - azz ν r (i + 1) ^ 2) p.2) (by fun_prop)).2
  have e3 := (Bfi_int (ν := ν) (a := azz ν r) W.gg (F := fun p => msd (ν.map fun x => azz ν r (i + 1) * x) (1 - azz ν r (i + 1) ^ 2) p.2) (by fun_prop)).2
  have h := msc_main hν (c := azz ν r (i + 1)) W.q0 (by ring)
  constructor
  · rw [Phz_succ, Ihc]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) e1
    exact (sq _).symm
  · rw [lzz_succ, Phz_succ]
    refine Eq.trans ?_ h
    rw [← e2, ← e3, mul_comm (∫ x, phd ν _ _ ∂_)]
    rfl
end Lvw

theorem d_pos (hm : 0 < ∫ x, x ∂ν) (hν : MemLp (fun x : ℝ => x) 2 ν) (G : Gsl ν (Phz ν r) (Qzz ν r) i) (W : i ≠ 0 → Lvw ν r i) :
    0 < ∫ x : Src, x.1 * Phz ν r i x ∂(rwm ν) - lzz ν r i * azz ν r i ∧ 0 < ∫ x, Phz ν r i x * Phz ν r i x ∂(rwm ν) := by
  have h2 : 0 < ∫ x, Phz ν r i x * Phz ν r i x ∂(rwm ν) := by
    rw [G.pr]
    exact lt_of_lt_of_le (pow_pos G.cp 2) (Finset.single_le_sum (f := fun j => cq ν (Phz ν r) (Qzz ν r) i j ^ 2) (fun j _ => sq_nonneg _) (Finset.self_mem_range_succ i))
  refine ⟨?_, h2⟩
  cases i with
  | zero =>
    rw [Phz_zero, lzz_zero, zero_mul, sub_zero]
    simp only [mul_one]
    exact hm.trans_eq (mpint (measurePreserving_fst (μ := ν) (ν := Measure.infinitePi fun _ : ℕ => g1)) measurable_id).2.symm
  | succ i =>
    have W := W (Nat.succ_ne_zero i)
    obtain ⟨v1, v2⟩ := W.vals hν
    rw [v1, ← v2] at h2
    exact (mul_pos_iff_of_pos_left W.a0).mp h2

/-- The next coefficients. -/
theorem lv_next (hr : 0 < r) (hm : 0 < ∫ x, x ∂ν) (hν : MemLp (fun x : ℝ => x) 2 ν) (G : Gsl ν (Phz ν r) (Qzz ν r) i) (W : i ≠ 0 → Lvw ν r i) :
    0 < Dzz ν r i ∧ Dzz ν r i ^ 2 = (∫ x : Src, x.1 * Phz ν r i x ∂(rwm ν) - lzz ν r i * azz ν r i) ^ 2 + r * ∫ x, Phz ν r i x * Phz ν r i x ∂(rwm ν) ∧ Lvw ν r (i + 1) ∧ 0 < gzz ν r (i + 1) i := by
  obtain ⟨h1, h2⟩ := d_pos hm hν G W
  have e := Dzz_eq (ν := ν) (r := r) i
  rw [← G.pr] at e
  set d := ∫ x : Src, x.1 * Phz ν r i x ∂(rwm ν) - lzz ν r i * azz ν r i with hd
  set V := ∫ x, Phz ν r i x * Phz ν r i x ∂(rwm ν) with hV
  have p0 : 0 < d ^ 2 + r * V := by positivity
  have D0 : 0 < Dzz ν r i := by rw [e]; exact Real.sqrt_pos.mpr p0
  have D2 : Dzz ν r i ^ 2 = d ^ 2 + r * V := by rw [e]; exact Real.sq_sqrt p0.le
  have ea : azz ν r (i + 1) = d / Dzz ν r i := azz_succ i
  refine ⟨D0, D2, ⟨ea ▸ div_pos h1 D0, ?_, ?_⟩, ?_⟩
  · rw [ea, div_lt_one D0]
    exact lt_of_pow_lt_pow_left₀ 2 D0.le (by rw [D2]; nlinarith [mul_pos hr h2])
  · rw [ea, div_pow, D2]
    have : ∑ k ∈ Finset.range (i + 1), gzz ν r (i + 1) k ^ 2 = r / Dzz ν r i ^ 2 * ∑ k ∈ Finset.range (i + 1), cq ν (Phz ν r) (Qzz ν r) i k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [gzz_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), div_pow, mul_pow, Real.sq_sqrt hr.le]; ring
    rw [this, ← G.pr, ← hV, D2]; field_simp; ring
  · rw [gzz_succ le_rfl]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr hr) G.cp) D0

/-- **The new score is not in the span of the earlier ones**, unless the information is constant. -/
theorem nondeg (hν : MemLp (fun x : ℝ => x) 2 ν) (G : ∀ m ≤ i, Gsl ν (Phz ν r) (Qzz ν r) m) (W : Lvw ν r (i + 1)) (hg : 0 < gzz ν r (i + 1) i) (hne : Ihc ν (azz ν r (i + 1)) / azz ν r (i + 1) ^ 2 ≠ (∫ x, x ∂ν) ^ 2) :
    0 < ∫ y, Rzz ν r (i + 1) y * Rzz ν r (i + 1) y ∂(rwm ν) := by
  have := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => azz ν r (i + 1) * x) (by fun_prop)
  have h0 : 0 ≤ ∫ y, Rzz ν r (i + 1) y * Rzz ν r (i + 1) y ∂(rwm ν) := integral_nonneg fun y => mul_self_nonneg _
  refine h0.lt_of_ne fun h => hne ?_
  have lt (j : ℕ) (hj : j ∈ Finset.range (i + 1)) : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set F : Src → ℝ := fun x => ∑ j ∈ Finset.range (i + 1), cq ν (Phz ν r) (Qzz ν r) (i + 1) j * Qzz ν r j x with hF
  have mF : Measurable F := Finset.measurable_fun_sum _ fun j hj => ((G j (lt j hj)).mQ).const_mul _
  have LF : MemLp F 2 (rwm ν) := memLp_finsetSum _ fun j hj => ((G j (lt j hj)).LQ).const_mul _
  have LR : MemLp (Rzz ν r (i + 1)) 2 (rwm ν) := (W.LP hν).sub LF
  have a1 : ∀ᵐ x ∂(rwm ν), Phz ν r (i + 1) x = F x := by
    have := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg (Rzz ν r (i + 1) y)) (LR.integrable_mul LR)).mp h.symm
    filter_upwards [this] with x hx
    have : Rzz ν r (i + 1) x = 0 := mul_self_eq_zero.mp hx
    exact sub_eq_zero.mp this
  have a2 := (rwm_up (ν := ν) i).quasiMeasurePreserving.ae a1
  have a3 := Measure.ae_ae_of_ae_prod a2
  obtain ⟨x, hx⟩ := a3.exists
  have uF (z : ℝ) : F (upS i x z) = F x := Finset.sum_congr rfl fun j hj => by rw [(G j (lt j hj)).uQ i (lt j hj)]
  set u := azz ν r (i + 1) * x.1 + ∑ j ∈ (Finset.range (i + 1)).erase i, gzz ν r (i + 1) j * x.2 j
  set γ := gzz ν r (i + 1) i
  have a4 : ∀ᵐ z ∂g1, phs ν (azz ν r (i + 1)) (u + γ * z) = F x := hx.mono fun z hz => by
    have hz : Phz ν r (i + 1) (upS i x z) = F (upS i x z) := hz
    rw [uF, Phz_succ] at hz
    beta_reduce at hz
    rwa [Bfi_up (Nat.lt_succ_self i)] at hz
  have a5 : ∀ᵐ z ∂(volume : Measure ℝ), phs ν (azz ν r (i + 1)) (u + γ * z) = F x := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le a4
  have cp : Continuous (phs ν (azz ν r (i + 1))) := msc_cont W.q0
  have a6 := (Continuous.ae_eq_iff_eq volume (cp.comp (by fun_prop : Continuous fun z : ℝ => u + γ * z)) continuous_const).mp a5
  have a7 (y : ℝ) : phs ν (azz ν r (i + 1)) y = F x := by
    have := congrFun a6 ((y - u) / γ)
    simp only [Function.comp] at this
    rwa [mul_div_cancel₀ _ hg.ne', add_sub_cancel] at this
  have b1 := msc_mean hν (c := azz ν r (i + 1)) W.q0 (by ring)
  change ∫ p, phs ν (azz ν r (i + 1)) _ ∂_ = _ at b1
  simp only [a7] at b1
  have b2 : Ihc ν (azz ν r (i + 1)) = F x ^ 2 := by unfold Ihc; simp only [a7]; simp
  have b3 : F x = azz ν r (i + 1) * ∫ x, x ∂ν := by simpa using b1
  rw [b2, b3]
  have := W.a0
  field_simp

/-- The recursion for the squared alignment. -/
theorem asq (hr : 0 < r) (hm : 0 < ∫ x, x ∂ν) (hν : MemLp (fun x : ℝ => x) 2 ν) (G : Gsl ν (Phz ν r) (Qzz ν r) (i + 1)) (W : Lvw ν r (i + 1)) :
    azz ν r (i + 2) ^ 2 = Ihc ν (azz ν r (i + 1)) / azz ν r (i + 1) ^ 2 / (Ihc ν (azz ν r (i + 1)) / azz ν r (i + 1) ^ 2 + r) ∧ 0 < Ihc ν (azz ν r (i + 1)) := by
  obtain ⟨-, h2⟩ := d_pos hm hν G fun _ => W
  obtain ⟨D0, D2, -, -⟩ := lv_next hr hm hν G fun _ => W
  obtain ⟨v1, v2⟩ := W.vals hν
  rw [v1] at h2 D2
  refine ⟨?_, h2⟩
  have a0 := W.a0
  rw [azz_succ (i + 1), div_pow, D2]
  set d := ∫ x : Src, x.1 * Phz ν r (i + 1) x ∂(rwm ν) - lzz ν r (i + 1) * azz ν r (i + 1)
  set I := Ihc ν (azz ν r (i + 1))
  have hd : d = I / azz ν r (i + 1) := by rw [← v2]; field_simp
  rw [hd]; field_simp

theorem Gsl_zero : Gsl ν (Phz ν r) (Qzz ν r) 0 := by
  have e : Rzz ν r 0 = fun _ => 1 := funext fun x => by unfold Rzz; simp [Phz_zero]
  refine Gsl.step (R := Rzz ν r 0) (fun m hm => absurd hm (Nat.not_lt_zero m)) (by rw [Phz_zero]; exact measurable_const) (by rw [Phz_zero]; exact memLp_const 1) (fun k _ x z => by rw [Phz_zero]) (fun x => rfl) (Qzz_eq 0) ?_
  rw [e]; simp

theorem asq_one (hr : 0 < r) (hm : 0 < ∫ x, x ∂ν) (hν : MemLp (fun x : ℝ => x) 2 ν) : azz ν r 1 ^ 2 = (∫ x, x ∂ν) ^ 2 / ((∫ x, x ∂ν) ^ 2 + r) := by
  obtain ⟨D0, D2, -, -⟩ := lv_next hr hm hν Gsl_zero fun h => absurd rfl h
  have e : ∫ x : Src, x.1 ∂(rwm ν) = ∫ x, x ∂ν := (mpint (measurePreserving_fst (μ := ν) (ν := Measure.infinitePi fun _ : ℕ => g1)) measurable_id).2
  rw [azz_succ 0, div_pow, D2, Phz_zero, lzz_zero]
  simp only [mul_one, zero_mul, sub_zero, e]
  simp

/-- Everything about the recursion through step `i`. -/
structure Kr (ν : Measure ℝ) (r : ℝ) (i : ℕ) : Prop where
  G : ∀ m ≤ i, Gsl ν (Phz ν r) (Qzz ν r) m
  W : ∀ m ≤ i, Lvw ν r (m + 1)
  gp : 0 < gzz ν r (i + 1) i
  D0 : ∀ m ≤ i, 0 < Dzz ν r m
  D2 : ∀ m ≤ i, Dzz ν r m ^ 2 = (∫ x : Src, x.1 * Phz ν r m x ∂(rwm ν) - lzz ν r m * azz ν r m) ^ 2 + r * ∫ x, Phz ν r m x * Phz ν r m x ∂(rwm ν)
  mo : ∀ m ≤ i, azz ν r 1 ≤ azz ν r (m + 1)

theorem Esy.run (H : Esy ν r P) : ∀ i, (∀ m < i, azz ν r (m + 1) < P) → Kr ν r i := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨D0, D2, W, g0⟩ := lv_next H.r0 H.m0 H.L2 Gsl_zero fun h => absurd rfl h
    refine ⟨fun m hm => ?_, fun m hm => ?_, g0, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩ <;> obtain rfl := Nat.le_zero.mp hm
    · exact Gsl_zero
    · exact W
    · exact D0
    · exact D2
    · exact le_rfl
  | succ i ih =>
    intro hP
    have K := ih fun m hm => hP m (by omega)
    have W := K.W i le_rfl
    have a0 := W.a0
    have a1 : azz ν r 1 ≤ azz ν r (i + 1) := K.mo i le_rfl
    have a10 := (K.W 0 (Nat.zero_le i)).a0
    have es := H.es _ a0 (hP i (Nat.lt_succ_self i))
    have hne : Ihc ν (azz ν r (i + 1)) / azz ν r (i + 1) ^ 2 ≠ (∫ x, x ∂ν) ^ 2 := fun h => by
      rw [h, ← asq_one H.r0 H.m0 H.L2] at es
      exact absurd (pow_le_pow_left₀ a10.le a1 2) (not_le.mpr es)
    have G' : Gsl ν (Phz ν r) (Qzz ν r) (i + 1) := Gsl.step (R := Rzz ν r (i + 1)) (fun m hm => K.G m (Nat.lt_succ_iff.mp hm)) W.mP (W.LP H.L2) Lvw.uP (fun x => rfl) (Qzz_eq (i + 1)) (nondeg H.L2 K.G W K.gp hne)
    obtain ⟨D0, D2, W', g0⟩ := lv_next H.r0 H.m0 H.L2 G' fun _ => W
    have a2 := (asq H.r0 H.m0 H.L2 G' W).1
    have a3 : azz ν r (i + 1) ≤ azz ν r (i + 2) := (lt_of_pow_lt_pow_left₀ 2 W'.a0.le (by rw [a2]; exact es)).le
    refine ⟨fun m hm => ?_, fun m hm => ?_, g0, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩ <;> rcases hm.lt_or_eq with h | h
    · exact K.G m (Nat.lt_succ_iff.mp h)
    · subst h; exact G'
    · exact K.W m (Nat.lt_succ_iff.mp h)
    · subst h; exact W'
    · exact K.D0 m (Nat.lt_succ_iff.mp h)
    · subst h; exact D0
    · exact K.D2 m (Nat.lt_succ_iff.mp h)
    · subst h; exact D2
    · exact K.mo m (Nat.lt_succ_iff.mp h)
    · subst h; exact a1.trans a3
end Full
