import Full.Fc6
/-! **From the distance to the score**: mixtures that are close in the weighted distance have scores that are close on compact sets, with common growth bounds. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M M' : Measure ℝ} [IsProbabilityMeasure M] [IsProbabilityMeasure M'] {q q' x : ℝ}

theorem mul_split {a b s : ℝ} (hs : 0 < s) : a * b ≤ s⁻¹ * b ^ 2 + s * a ^ 2 / 4 := by
  have h := sq_nonneg (b - s * a / 2)
  have e : s⁻¹ * b ^ 2 + s * a ^ 2 / 4 - a * b = s⁻¹ * (b - s * a / 2) ^ 2 := by field_simp; ring
  nlinarith [mul_nonneg (inv_pos.mpr hs).le h]

/-- A function below a normal density with small weighted norm has a small integral against `1 + t²`. -/
theorem wgt_small (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ D : ℝ → ℝ, Measurable D → (∀ t, 0 ≤ D t) → (∀ t, D t ≤ 2 * gwt q t) → ∫ t, D t ^ 2 ∂muh ≤ δ → ∫ t, (1 + t ^ 2) * D t ≤ ε := by
  set A : ℝ → ℝ := fun t => 2 * ((1 + t ^ 2) * gwt q t) with hA
  have iA : Integrable A := (gwt_int hq).const_mul 2
  have A0 (t : ℝ) : 0 ≤ A t := by have := gwt_pos q t; positivity
  set E : ℝ → ℝ := fun t => (1 + t ^ 2) ^ 2 * Real.exp (t ^ 2) / 4 with hE
  have E0 (t : ℝ) : 0 ≤ E t := by positivity
  have mA : Measurable A := by have := (gwt_cont q).measurable; fun_prop
  set R : ℕ → ℝ → ℝ := fun k t => min (A t) (1 / ((k:ℝ) + 1) * E t) with hR
  have p (k : ℕ) : 0 < 1 / ((k:ℝ) + 1) := by positivity
  have R0 (k : ℕ) (t : ℝ) : 0 ≤ R k t := le_min (A0 t) (mul_nonneg (p k).le (E0 t))
  have mR (k : ℕ) : Measurable (R k) := mA.min (by fun_prop)
  have T : Tendsto (fun k => ∫ t, R k t) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence A (fun k => (mR k).aestronglyMeasurable) iA (fun k => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [Real.norm_of_nonneg (R0 k t)]; exact min_le_left _ _
    · have z : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1) * E t) atTop (𝓝 0) := by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (E t)
      exact squeeze_zero (fun k => R0 k t) (fun k => min_le_right _ _) z
  rw [integral_zero] at T
  obtain ⟨k, hk⟩ := (T.eventually (gt_mem_nhds (half_pos hε))).exists
  set s := 1 / ((k:ℝ) + 1) with hs
  have s0 : 0 < s := p k
  have pi0 := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨s * (ε / 2) / √Real.pi, by positivity, fun D mD D0 D1 hD => ?_⟩
  have iD : Integrable fun t => Real.exp (-t ^ 2) * D t ^ 2 := by
    refine (iA.const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    have g1 := gwt_le hq.le t
    have g0 := gwt_pos q t
    have e1 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    rw [Real.norm_of_nonneg (by positivity)]
    have a1 : D t ^ 2 ≤ 4 * gwt q t := by nlinarith [D0 t, D1 t]
    have a2 : Real.exp (-t ^ 2) * D t ^ 2 ≤ D t ^ 2 := mul_le_of_le_one_left (sq_nonneg _) e1
    have a3 : 0 ≤ t ^ 2 * gwt q t := by positivity
    simp only [hA]; linarith
  have key (t : ℝ) : (1 + t ^ 2) * D t ≤ s⁻¹ * (Real.exp (-t ^ 2) * D t ^ 2) + R k t := by
    have a1 : (1 + t ^ 2) * D t ≤ A t := by
      have := mul_le_mul_of_nonneg_left (D1 t) (show 0 ≤ 1 + t ^ 2 by positivity)
      simp only [hA]; linarith
    have a2 : (1 + t ^ 2) * D t ≤ s⁻¹ * (Real.exp (-t ^ 2) * D t ^ 2) + s * E t := by
      have h := mul_split (a := (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) (b := Real.exp (-(t ^ 2 / 2)) * D t) s0
      have e1 : (1 + t ^ 2) * Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * D t) = (1 + t ^ 2) * D t := by
        rw [Real.exp_neg]; field_simp
      have e2 : (Real.exp (-(t ^ 2 / 2)) * D t) ^ 2 = Real.exp (-t ^ 2) * D t ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have e3 : s * ((1 + t ^ 2) * Real.exp (t ^ 2 / 2)) ^ 2 / 4 = s * E t := by rw [mul_pow, ← Real.exp_nat_mul, hE]; push_cast; ring_nf
      rwa [e1, e2, e3] at h
    have a3 : 0 ≤ s⁻¹ * (Real.exp (-t ^ 2) * D t ^ 2) := by positivity
    rw [hR]
    rcases min_choice (A t) (s * E t) with h | h
    · beta_reduce; rw [h]; linarith
    · beta_reduce; rw [h]; exact a2
  have iR : Integrable (R k) := iA.mono' (mR k).aestronglyMeasurable (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (R0 k t)]; exact min_le_left _ _)
  have h1 : ∫ t, (1 + t ^ 2) * D t ≤ ∫ t, (s⁻¹ * (Real.exp (-t ^ 2) * D t ^ 2) + R k t) :=
    integral_mono_of_nonneg (μ := volume) (Eventually.of_forall fun t => mul_nonneg (show 0 ≤ 1 + t ^ 2 by positivity) (D0 t)) ((iD.const_mul s⁻¹).add iR) (Eventually.of_forall key)
  rw [integral_add (iD.const_mul s⁻¹) iR, integral_const_mul] at h1
  rw [muh_int, inv_mul_eq_div, div_le_div_iff_of_pos_right pi0] at hD
  have h2 := mul_le_mul_of_nonneg_left hD (inv_pos.mpr s0).le
  rw [inv_mul_cancel_left₀ s0.ne'] at h2
  linarith

/-- The normalized derivatives of the mixture. -/
def nzj (j : Fin 3) (M : Measure ℝ) (q x : ℝ) : ℝ := √(2 * Real.pi / q) * zmj j M q x

theorem gwt_mono (h : q ≤ q') (t : ℝ) : gwt q' t ≤ gwt q t := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)])

theorem nzj_near (hq : 0 < q) (hq' : 0 < q') (j : Fin 3) (x : ℝ) : |nzj j M' q' x - nzj j M q x| ≤ ∫ t, (1 + t ^ 2) * ‖mft M' q' t - mft M q t‖ := by
  have i (M : Measure ℝ) [IsProbabilityMeasure M] {q : ℝ} (hq : 0 < q) : Integrable fun t => ⟪mft M q t, ejt j x t⟫ := by
    refine (gwt_int hq).mono' ((mft_meas M q).inner (ejt_meas j x)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]; exact mul_le_mul (ejt_norm j x t) (mft_norm M q t) (norm_nonneg _) (by positivity)
  have iD : Integrable fun t => (1 + t ^ 2) * ‖mft M' q' t - mft M q t‖ := by
    have mm := (mft_meas M' q').sub (mft_meas M q)
    refine ((gwt_int hq').add (gwt_int hq)).mono' (by have := mm.norm; fun_prop) (Eventually.of_forall fun t => ?_)
    have h := (norm_sub_le (mft M' q' t) (mft M q t)).trans (add_le_add (mft_norm M' q' t) (mft_norm M q t))
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [nzj, nzj, zmj_eq hq', zmj_eq hq, ← integral_sub (i M' hq') (i M hq)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (μ := volume) (Eventually.of_forall fun t => norm_nonneg (⟪mft M' q' t, ejt j x t⟫ - ⟪mft M q t, ejt j x t⟫)) iD (Eventually.of_forall fun t => ?_))
  beta_reduce
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ejt_norm j x t) (norm_nonneg _)

/-- The score and its derivative in the normalized quantities. -/
theorem msc_nz (hq : 0 < q) (x : ℝ) : msc M q x = x + nzj 1 M q x / nzj 0 M q x ∧ msd M q x = 1 + (nzj 2 M q x / nzj 0 M q x - (nzj 1 M q x / nzj 0 M q x) ^ 2) := by
  have p : √(2 * Real.pi / q) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have e (j : Fin 3) : nzj j M q x / nzj 0 M q x = zmj j M q x / zm0 M q x := mul_div_mul_left _ _ p
  rw [e, e]; exact ⟨rfl, rfl⟩

/-- Growth of the score and its derivative with a constant that depends only on bounds for the variance and the value at zero. -/
theorem msc_gro {q0 c0 : ℝ} (h0 : 0 < q0) (hq : q0 ≤ q) (hc : 0 < c0) (h : c0 ≤ zm0 M q 0) (x : ℝ) :
    |msc M q x| ^ 2 ≤ (2 + 1 / q0 + 8 / q0 ^ 2 + 16 / q0 * |Real.log c0|) * (1 + x ^ 2) ∧ |msd M q x| ≤ (2 + 1 / q0 + 8 / q0 ^ 2 + 16 / q0 * |Real.log c0|) * (1 + x ^ 2) := by
  have qp := h0.trans_le hq
  have l1 : -Real.log (zm0 M q 0) ≤ |Real.log c0| := (neg_le_neg (Real.log_le_log hc h)).trans (neg_le_abs _)
  have l0 : 0 ≤ |Real.log c0| := abs_nonneg _
  have iq : 1 / q ≤ 1 / q0 := one_div_le_one_div_of_le h0 hq
  have i0 : 0 < 1 / q := by positivity
  have g1 := msc_grow (M := M) qp x
  have g2 := msd_grow (M := M) qp x
  set L := |Real.log c0|
  set u := 1 / q with hu
  set v := 1 / q0 with hv
  have v0 : 0 < v := i0.trans_le iq
  have b1 : u * (x ^ 2 * u + 2 * -Real.log (zm0 M q 0)) ≤ v * (x ^ 2 * v + 2 * L) := by
    have a1 : u * (x ^ 2 * u + 2 * -Real.log (zm0 M q 0)) ≤ u * (x ^ 2 * v + 2 * L) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left iq (sq_nonneg x)) (by linarith)) i0.le
    exact a1.trans (mul_le_mul_of_nonneg_right iq (by positivity))
  have e1 : 2 / q * (x ^ 2 / q + 2 * -Real.log (zm0 M q 0)) = 2 * (u * (x ^ 2 * u + 2 * -Real.log (zm0 M q 0))) := by rw [hu]; ring
  have e2 : 1 + u + 4 / q * (x ^ 2 / q + 2 * -Real.log (zm0 M q 0)) = 1 + u + 4 * (u * (x ^ 2 * u + 2 * -Real.log (zm0 M q 0))) := by rw [hu]; ring
  have e3 : 2 + v + 8 / q0 ^ 2 + 16 / q0 * L = 2 + v + 8 * v ^ 2 + 16 * v * L := by rw [hv]; ring
  rw [e1] at g1
  rw [e2] at g2
  rw [e3]
  have x0 := sq_nonneg x
  have vL : 0 ≤ v * L := mul_nonneg v0.le l0
  have p1 : 0 ≤ v * x ^ 2 := by positivity
  have p2 : 0 ≤ v ^ 2 := by positivity
  have p3 : 0 ≤ v * L * x ^ 2 := by positivity
  have p4 : 0 ≤ v ^ 2 * x ^ 2 := by positivity
  constructor
  · rw [sq_abs]
    have : msc M q x ^ 2 ≤ 2 * x ^ 2 + 2 * (msc M q x - x) ^ 2 := by nlinarith [sq_nonneg (msc M q x - 2 * x)]
    nlinarith
  · nlinarith

/-- **Close in the distance implies close scores** on compact sets, with one growth constant. -/
theorem fit_close (M : Measure ℝ) [IsProbabilityMeasure M] (hq : 0 < q) : ∃ C > 0, ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ (M' : Measure ℝ) (_ : IsProbabilityMeasure M') (q' : ℝ), |q' - q| ≤ δ → ‖Lf (mft M' q') - Lf (mft M q)‖ ^ 2 ≤ δ →
    (∀ x, |x| ≤ K → |msc M' q' x - msc M q x| ≤ ε ∧ |msd M' q' x - msd M q x| ≤ ε) ∧ ∀ x, |msc M' q' x| ^ 2 ≤ C * (1 + x ^ 2) ∧ |msd M' q' x| ≤ C * (1 + x ^ 2) := by
  have q2 := half_pos hq
  have cz (j : Fin 3) : Continuous (nzj j M q) := by
    unfold nzj
    have m0 : Continuous (zm0 M q) := continuous_iff_continuousAt.mpr fun x => (zm0_der hq x).continuousAt
    have m1 : Continuous (zm1 M q) := continuous_iff_continuousAt.mpr fun x => (zm1_der hq x).continuousAt
    refine continuous_const.mul ?_
    fin_cases j
    · exact m0
    · exact m1
    · have e : zm2 M q = fun x => zm0 M q x * (msd M q x - 1 + (zm1 M q x / zm0 M q x) ^ 2) := funext fun x => by
        have := (zm0_pos (M := M) hq x).ne'
        rw [msd]; field_simp; ring
      change Continuous (zm2 M q)
      rw [e]
      exact m0.mul (((msd_cont hq).sub continuous_const).add ((m1.div m0 fun x => (zm0_pos hq x).ne').pow 2))
  have pz (x : ℝ) : 0 < nzj 0 M q x := mul_pos (Real.sqrt_pos.mpr (by positivity)) (zm0_pos hq x)
  set s := √(2 * Real.pi / (q / 2)) with hs
  have s0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set c0 := nzj 0 M q 0 / 2 / s with hc0
  have c00 : 0 < c0 := div_pos (half_pos (pz 0)) s0
  refine ⟨2 + 1 / (q / 2) + 8 / (q / 2) ^ 2 + 16 / (q / 2) * |Real.log c0|, by positivity, fun K ε hε => ?_⟩
  set K' := max K 0 with hK'
  have cI : IsCompact (Icc (-K') K') := isCompact_Icc
  have nI : (Icc (-K') K').Nonempty := ⟨0, by simp [hK'], le_max_right _ _⟩
  obtain ⟨x0, hx0, hmin⟩ := cI.exists_isMinOn nI (cz 0).continuousOn
  set c := nzj 0 M q x0 with hc
  have cp : 0 < c := pz x0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ x ∈ Icc (-K') K', ∀ j : Fin 3, |nzj j M q x| ≤ A := by
    choose A hA using fun j : Fin 3 => cI.exists_bound_of_continuousOn (cz j).continuousOn
    refine ⟨∑ j, |A j|, fun x hx j => (hA j x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |A j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))⟩
  set G : ℝ × ℝ × ℝ → ℝ × ℝ := fun a => (a.2.1 / a.1, a.2.2 / a.1 - (a.2.1 / a.1) ^ 2) with hG
  set Z : Set (ℝ × ℝ × ℝ) := Icc (c / 2) (A + 1) ×ˢ Icc (-(A + 1)) (A + 1) ×ˢ Icc (-(A + 1)) (A + 1) with hZ
  have cZ : IsCompact Z := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ne (a : ℝ × ℝ × ℝ) (ha : a ∈ Z) : a.1 ≠ 0 := ((half_pos cp).trans_le ha.1.1).ne'
  have cG : ContinuousOn G Z := by
    have h1 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.2.1 / a.1) Z := ContinuousOn.div (by fun_prop) (by fun_prop) ne
    have h2 : ContinuousOn (fun a : ℝ × ℝ × ℝ => a.2.2 / a.1) Z := ContinuousOn.div (by fun_prop) (by fun_prop) ne
    exact h1.prodMk (h2.sub (h1.pow 2))
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff.mp (cZ.uniformContinuousOn_of_continuous cG) ε hε
  set ε1 := min (min (c / 2) 1) (min (η / 2) (nzj 0 M q 0 / 2)) with hε1
  have e10 : 0 < ε1 := lt_min (lt_min (half_pos cp) one_pos) (lt_min (half_pos η0) (half_pos (pz 0)))
  obtain ⟨δ, δ0, hδ⟩ := wgt_small q2 e10
  refine ⟨min δ (q / 2), lt_min δ0 q2, fun M' _ q' h1 h2 => ?_⟩
  have q1 : q / 2 ≤ q' := by have := (abs_le.mp (h1.trans (min_le_right _ _))).1; linarith
  have qp := q2.trans_le q1
  have near (j : Fin 3) (x : ℝ) : |nzj j M' q' x - nzj j M q x| ≤ ε1 := by
    refine (nzj_near hq qp j x).trans (hδ _ ((mft_meas M' q').sub (mft_meas M q)).norm (fun t => norm_nonneg _) (fun t => ?_) ?_)
    · have a := (norm_sub_le (mft M' q' t) (mft M q t)).trans (add_le_add (mft_norm M' q' t) (mft_norm M q t))
      have b1 := gwt_mono q1 t
      have b2 := gwt_mono (by linarith : q / 2 ≤ q) t
      linarith
    · rw [← Lf_dist (mft_L2 M' qp.le) (mft_L2 M hq.le)]; exact h2.trans (min_le_left _ _)
  have ea : ε1 ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have eb : ε1 ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have ec : ε1 ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ed : ε1 ≤ nzj 0 M q 0 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · intro x hx
    have hx' : x ∈ Icc (-K') K' := abs_le.mp (hx.trans (le_max_left _ _))
    have m0 : c ≤ nzj 0 M q x := hmin hx'
    have n0 := abs_le.mp (near 0 x)
    have n1 := abs_le.mp (near 1 x)
    have n2 := abs_le.mp (near 2 x)
    have a0 := abs_le.mp (hA x hx' 0)
    have a1 := abs_le.mp (hA x hx' 1)
    have a2 := abs_le.mp (hA x hx' 2)
    have z1 : (nzj 0 M q x, nzj 1 M q x, nzj 2 M q x) ∈ Z := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have z2 : (nzj 0 M' q' x, nzj 1 M' q' x, nzj 2 M' q' x) ∈ Z := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have d : dist (nzj 0 M' q' x, nzj 1 M' q' x, nzj 2 M' q' x) (nzj 0 M q x, nzj 1 M q x, nzj 2 M q x) < η := by
      have lt (j : Fin 3) : dist (nzj j M' q' x) (nzj j M q x) < η := by rw [Real.dist_eq]; linarith [near j x]
      exact max_lt (lt 0) (max_lt (lt 1) (lt 2))
    have g := hη _ z2 _ z1 d
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at g
    rw [(msc_nz qp x).1, (msc_nz hq x).1, (msc_nz qp x).2, (msc_nz hq x).2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    exact ⟨g.1.le, g.2.le⟩
  · refine msc_gro q2 q1 c00 ?_
    have n0 := (abs_le.mp (near 0 0)).1
    have h3 : nzj 0 M q 0 / 2 ≤ nzj 0 M' q' 0 := by linarith
    have h4 : √(2 * Real.pi / q') ≤ s := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) q2 q1)
    rw [hc0, div_le_iff₀ s0]
    refine h3.trans ?_
    rw [nzj, mul_comm]; exact mul_le_mul_of_nonneg_left h4 (zm0_pos qp 0).le
end Full
