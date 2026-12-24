import Full.Fc10
/-! **The learned score rule is consistent.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r c q : ℝ}

theorem eit_gauss (hq : 0 ≤ q) (t : ℝ) : ∫ z, eit (√q * z) t ∂g1 = gwt q t := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) (t * √q)
  rw [charFun_apply_real] at h
  have e1 : ∫ z, eit (√q * z) t ∂g1 = ∫ z : ℝ, Complex.exp ((t * √q : ℝ) * z * Complex.I) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [eit]; congr 1; push_cast; ring
  rw [e1, h, gwt, Complex.ofReal_exp]
  congr 1
  have s : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq]
  push_cast
  rw [mul_pow, s]; ring

/-- The transform of the law of `c G + √q N`. -/
theorem mft_loc (hν : MemLp (fun x : ℝ => x) 2 ν) (hq : 0 ≤ q) (t : ℝ) : ∫ p, eit (Bsc c q p) t ∂(ν.prod g1) = mft (ν.map fun x => c * x) q t := by
  have _ := hν
  have e (p : ℝ × ℝ) : eit (Bsc c q p) t = eit (c * p.1) t * eit (√q * p.2) t := by
    rw [eit, eit, eit, ← Complex.exp_add, Bsc]; congr 1; push_cast; ring
  simp only [e]
  have ce : Continuous fun a : ℝ => eit a t := eit_cont.comp (by fun_prop : Continuous fun a : ℝ => (a, t))
  rw [integral_prod_mul (μ := ν) (ν := g1) (fun x => eit (c * x) t) fun z => eit (√q * z) t, eit_gauss hq, mft_eq, integral_map (by fun_prop) ce.aestronglyMeasurable, Complex.real_smul, mul_comm]

/-- The law of `B` from its integrals. -/
theorem law_src {B : Src → ℝ} (mB : Measurable B) (hν : MemLp (fun x : ℝ => x) 2 ν) (h : ∀ F : ℝ → ℝ, Measurable F → ∫ x, F (B x) ∂(rwm ν) = ∫ p, F (Bsc c q p) ∂(ν.prod g1)) : (rwm ν).map B = (ν.prod g1).map (Bsc c q) := by
  have mb := Bsc_meas hν c q
  refine Measure.ext fun A hA => ?_
  have h1 := h (A.indicator fun _ => 1) (measurable_const.indicator hA)
  have e1 (x : Src) : A.indicator (fun _ => (1:ℝ)) (B x) = (B ⁻¹' A).indicator (fun _ => 1) x := rfl
  have e2 (p : ℝ × ℝ) : A.indicator (fun _ => (1:ℝ)) (Bsc c q p) = (Bsc c q ⁻¹' A).indicator (fun _ => 1) p := rfl
  simp only [e1, e2] at h1
  rw [integral_indicator_const _ (mB hA), integral_indicator_const _ (mb hA), smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  rw [Measure.map_apply mB hA, Measure.map_apply mb hA]
  exact (measureReal_eq_measureReal_iff).mp h1

theorem src_mft {B : Src → ℝ} (mB : Measurable B) (hν : MemLp (fun x : ℝ => x) 2 ν) (hq : 0 ≤ q) (h : ∀ F : ℝ → ℝ, Measurable F → ∫ x, F (B x) ∂(rwm ν) = ∫ p, F (Bsc c q p) ∂(ν.prod g1)) : mft ((rwm ν).map B) 0 = mft (ν.map fun x => c * x) q := funext fun t => by
  have ce : Continuous fun a : ℝ => eit a t := eit_cont.comp (by fun_prop : Continuous fun a : ℝ => (a, t))
  rw [mft_eq, gwt_zero, one_smul, law_src mB hν h, integral_map (Bsc_meas hν c q).aemeasurable ce.aestronglyMeasurable]
  exact mft_loc hν hq t

theorem sq_split {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 ≤ b ^ 2 + c) : a ≤ b + √c := by
  have h1 := Real.sq_sqrt hc
  have h2 := Real.sqrt_nonneg c
  by_contra hn
  push Not at hn
  nlinarith

/-- Error of the fit for one sample. -/
theorem fit_err {M : Measure ℝ} [IsProbabilityMeasure M] {w : ∀ m : ℕ, Fin (2 * m ^ 2 + 1) → ℝ} {e : ℕ → ℝ} (hw : ∀ m, (∀ k, 0 ≤ w m k) ∧ ∑ k, w m k = 1) (he : ∀ m q, 0 ≤ q → ‖Lf (mft (mixw m (w m)) q) - Lf (mft M q)‖ ^ 2 ≤ e m)
    {k : ℕ × ℕ} (hk : 0 < k.2) (a : Ed k.2 × ℝ × Ed k.2) {s : ℝ} (hs : 0 ≤ s) :
    ‖Lf (mft (mixw (gmn k.2) (whx k a)) (qhx k a)) - Lf (mft M s)‖ ≤ √(e (gmn k.2)) + √(|qhx k a - s| * ∫ t, t ^ 2 ∂muh) + 2 * ‖Lf (emt fun i => a.2.2 i) - Lf (mft M s)‖ + √(16 / (gmn k.2 : ℝ)) := by
  have m0 := gmn_pos hk
  have q0 : 0 ≤ qhx k a := (clq_pos hk _).le
  set m := gmn k.2 with hm
  set z := Lf (emt fun i => a.2.2 i)
  set x := Lf (mft (mixw m (whx k a)) (qhx k a))
  set p := Lf (mft (mixw m (w m)) (qhx k a))
  set u := Lf (mft M (qhx k a))
  set v := Lf (mft M s)
  obtain ⟨j, hj⟩ : ∃ j, m ^ 3 = j + 1 := Nat.exists_eq_succ_of_ne_zero (pow_pos m0 3).ne'
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr m0
  have f := fww_fit q0 (fun i => a.2.2 i) (hw m).1 (hw m).2 j
  have ex : mixw m (whx k a) = mixw m (fww m (qhx k a) (fun i => a.2.2 i) (j + 1)) := by rw [← hj]; rfl
  rw [← ex] at f
  have b16 : 16 / ((j:ℝ) + 3) ≤ 16 / m := by
    refine div_le_div_of_nonneg_left (by norm_num) mp ?_
    have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    have h2 : m ≤ j + 1 := hj ▸ h1
    have h3 : (m:ℝ) ≤ j + 1 := by exact_mod_cast h2
    linarith
  have f1 : ‖x - z‖ ≤ ‖p - z‖ + √(16 / (m:ℝ)) := sq_split (norm_nonneg _) (by positivity) (f.trans (add_le_add_right b16 _))
  have f2 : ‖p - u‖ ≤ √(e m) := Real.le_sqrt_of_sq_le (he m _ q0)
  have f3 : ‖u - v‖ ≤ √(|qhx k a - s| * ∫ t, t ^ 2 ∂muh) := Real.le_sqrt_of_sq_le (mft_var M q0 hs)
  have t1 := norm_sub_le_norm_sub_add_norm_sub x z v
  have t2 := norm_sub_le_norm_sub_add_norm_sub p u z
  have t3 := norm_sub_le_norm_sub_add_norm_sub u v z
  rw [norm_sub_rev v z] at t3
  linarith

/-- **The fitted mixture converges.** -/
theorem smx_tr (hν : MemLp (fun x : ℝ => x) 2 ν) (h0 : 0 < q) (h1 : q ≤ 1) {B : Src → ℝ} (mB : Measurable B) (hB : ∀ F : ℝ → ℝ, Measurable F → ∫ x, F (B x) ∂(rwm ν) = ∫ p, F (Bsc c q p) ∂(ν.prod g1))
    {b y : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → Ed k.2} {t : ∀ k : ℕ × ℕ, Lz (Ed k.1) k.2 → ℝ} (hy : TP (Rg r) (lP ν) (fun k ω => (∑ j, (y k ω j - B (ω.1 j)) ^ 2) / k.2) 0)
    (ht : TP (Rg r) (lP ν) (fun k ω => (k.1:ℝ) / k.2 * (‖b k ω‖ ^ 2 / k.2) / t k ω ^ 2) q) :
    TP (Rg r) (lP ν) (fun k ω => qhx k (b k ω, t k ω, y k ω)) q ∧
    TP (Rg r) (lP ν) (fun k ω => ‖Lf (mft (mixw (gmn k.2) (whx k (b k ω, t k ω, y k ω))) (qhx k (b k ω, t k ω, y k ω))) - Lf (mft (ν.map fun x => c * x) q)‖) 0 := by
  have pM := Measure.isProbabilityMeasure_map (μ := ν) (f := fun x => c * x) (by fun_prop)
  have q1 : TP (Rg r) (lP ν) (fun k ω => qhx k (b k ω, t k ω, y k ω)) q := by
    have a := (ht.sub (TP.const q)).abs
    rw [sub_self, abs_zero] at a
    refine a.squeeze TP.empty ?_
    filter_upwards [(Rg.rows (l := r)).eventually_ge_atTop (1 / q)] with k hk ω _
    have : 1 / (k.2:ℝ) ≤ q := by
      have := one_div_le_one_div_of_le (by positivity) hk
      rwa [one_div_one_div] at this
    exact clq_near this h1
  refine ⟨q1, ?_⟩
  obtain ⟨w, e, hw, he0, he⟩ := grid_app (ν.map fun x => c * x)
  have L := src_mft mB hν h0.le hB
  have s1 := emt_tp (ν := ν) (r := r) mB
  rw [L] at s1
  have s2 : TP (Rg r) (lP ν) (fun k ω => ‖Lf (emt fun i => y k ω i) - Lf (emt fun i => B (ω.1 i))‖ ^ 2) 0 := by
    have a := hy.mul (TP.const (∫ t, t ^ 2 ∂muh))
    rw [zero_mul] at a
    refine a.le fun k ω => ?_
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; exact emt_near _ _
  have s3 : TP (Rg r) (lP ν) (fun k ω => ‖Lf (emt fun i => y k ω i) - Lf (mft (ν.map fun x => c * x) q)‖) 0 := by
    have a := s2.sqrt.add s1.sqrt
    rw [Real.sqrt_zero, add_zero] at a
    refine a.le fun k ω => ?_
    rw [sub_zero, abs_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have g : Tendsto (fun k : ℕ × ℕ => gmn k.2) (Rg r) atTop := gmn_lim.comp Rg.snd
  have p1 : TP (Rg r) (lP ν) (fun k _ => √(e (gmn k.2))) 0 := by
    have := (TP.of_tendsto (P := lP ν) (he0.comp g)).sqrt
    rwa [Real.sqrt_zero] at this
  have p2 : TP (Rg r) (lP ν) (fun k ω => √(|qhx k (b k ω, t k ω, y k ω) - q| * ∫ t, t ^ 2 ∂muh)) 0 := by
    have := ((q1.sub (TP.const q)).abs.mul (TP.const (∫ t, t ^ 2 ∂muh))).sqrt
    rwa [sub_self, abs_zero, zero_mul, Real.sqrt_zero] at this
  have p4 : TP (Rg r) (lP ν) (fun k _ => √(16 / (gmn k.2 : ℝ))) 0 := by
    have a : Tendsto (fun k : ℕ × ℕ => 16 / (gmn k.2 : ℝ)) (Rg r) (𝓝 0) := (tendsto_natCast_atTop_atTop.comp g).const_div_atTop 16
    have := (TP.of_tendsto (P := lP ν) a).sqrt
    rwa [Real.sqrt_zero] at this
  have T := ((p1.add p2).add (s3.const_mul 2)).add p4
  simp only [mul_zero, add_zero] at T
  refine T.squeeze TP.empty ?_
  filter_upwards [Rg.pos (l := r)] with k hk ω _
  rw [sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact fit_err hw he (Nat.cast_pos.mp hk) _ h0.le
end Full
