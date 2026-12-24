import Full.Mix
/-! Every channel with finite entropy is approximated by channels that are bounded, positive and Lipschitz. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h' h'' : S → ℝ → ℝ}

/-- All averages of the two channels have entropies within `ε`. -/
def Near (π : Measure S) (h h' : S → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ (Y V : Type) [MeasurableSpace Y] [MeasurableSpace V] (τ : Measure Y) (σ : Measure V) [IsProbabilityMeasure τ] [IsProbabilityMeasure σ]
    (W : Y × V → S × ℝ), Measurable W → (τ.prod σ).map W = π.prod g1 →
    |∫ y, klFun (∫ v, h (W (y, v)).1 (W (y, v)).2 ∂σ) ∂τ - ∫ y, klFun (∫ v, h' (W (y, v)).1 (W (y, v)).2 ∂σ) ∂τ| ≤ ε

theorem Near.trans {ε ε' : ℝ} (h1 : Near π h h' ε) (h2 : Near π h' h'' ε') : Near π h h'' (ε + ε') := by
  intro Y V _ _ τ σ _ _ W hW hν
  exact (abs_sub_le _ _ _).trans (add_le_add (h1 Y V τ σ W hW hν) (h2 Y V τ σ W hW hν))

theorem Chan.int (ch : Chan π h) : Integrable (fun p : S × ℝ => h p.1 p.2) (π.prod g1) := by
  by_contra hc
  have := ch.one
  rw [show gaussianReal 0 1 = g1 from rfl, integral_undef hc] at this
  exact zero_ne_one this

theorem Chan.near (ch : Chan π h) (ch' : Chan π h') {M ε C : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hK : ∀ x y, 0 ≤ x → 0 ≤ y → |Kt M x - Kt M y| ≤ ε + C * |x - y|) :
    Near π h h' (ε + C * ∫ p : S × ℝ, |h p.1 p.2 - h' p.1 p.2| ∂(π.prod g1) + ∫ p : S × ℝ, Tt M (h p.1 p.2) ∂(π.prod g1) +
      ∫ p : S × ℝ, Tt M (h' p.1 p.2) ∂(π.prod g1)) := by
  intro Y V _ _ τ σ _ _ W hW hν
  exact mix_close (f := fun p : S × ℝ => h p.1 p.2) (f' := fun p : S × ℝ => h' p.1 p.2) hW hν ch.meas (fun _ => ch.nn _ _) ch.int ch.ent ch'.meas
    (fun _ => ch'.nn _ _) ch'.int ch'.ent hM hC hK

/-- Bounded densities define channels. -/
theorem chan_bd (hp : IsProbabilityMeasure π) (hm : Measurable (Function.uncurry h)) {C : ℝ} (h0 : ∀ m x, 0 ≤ h m x) (h1 : ∀ m x, h m x ≤ C)
    (one : ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1) : Chan π h := by
  refine ⟨hp, hm, h0, one, ?_⟩
  have hc : ContinuousOn klFun (Icc 0 C) := continuous_klFun.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact Integrable.of_bound (measurable_klFun.comp hm).aestronglyMeasurable B (Eventually.of_forall fun p => hB _ ⟨h0 _ _, h1 _ _⟩)

theorem kl_shift {x : ℝ} (hx : 0 ≤ x) : klFun (x + 1) ≤ klFun x + x := by
  have e (y : ℝ) : klFun y = y * Real.log y + 1 - y := rfl
  rcases hx.eq_or_lt with rfl | h
  · simp [e]
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + 1) / x)
    rw [Real.log_div (by positivity) h.ne'] at h1
    have h2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hx
    rw [mul_one_div_cancel h.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < x + 1)
    rw [e, e]; linarith

/-- First approximation: densities bounded above and below. -/
theorem approx_bd (ch : Chan π h) {ε : ℝ} (hε : 0 < ε) : ∃ h' c C, 0 < c ∧ (∀ m x, c ≤ h' m x) ∧ (∀ m x, h' m x ≤ C) ∧ Chan π h' ∧ Near π h h' ε := by
  have := ch.prob
  set ν := π.prod g1 with hν
  set f : S × ℝ → ℝ := fun p => h p.1 p.2 with hf
  have mf : Measurable f := ch.meas
  have nf (p : S × ℝ) : 0 ≤ f p := ch.nn _ _
  have fi : Integrable f ν := ch.int
  have fk : Integrable (fun p => klFun (f p)) ν := ch.ent
  -- the level of the tail
  have t1 : Tendsto (fun n : ℕ => ∫ p, Tt n (f p + 1) ∂ν) atTop (𝓝 (∫ _p, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => klFun (f p) + f p) ?_ ?_ (fk.fun_add fi) ?_
    · exact Eventually.of_forall fun (n : ℕ) => ((tt_meas _).comp (mf.add_const 1)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (tt_nn hn' _)]
      exact (tt_le hn' (by linarith [nf p])).trans (kl_shift (nf p))
    · refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f p + 1⌉₊] with n hn
      exact (tt_low (Nat.ceil_le.mp hn)).symm
  rw [integral_zero] at t1
  obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop 1).and (t1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))).exists
  set M : ℝ := (n : ℝ) with hM
  have M1 : 1 ≤ M := by rw [hM]; exact_mod_cast hn1
  obtain ⟨C, hC, hK⟩ := kt_mod M1 (by positivity : 0 < ε / 4)
  -- truncation
  have ti (K : ℕ) : Integrable (fun p => min (f p) K) ν := fi.mono' (mf.min measurable_const).aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (le_min (nf p) K.cast_nonneg)]; exact min_le_left _ _)
  have t2 : Tendsto (fun K : ℕ => ∫ p, min (f p) K ∂ν) atTop (𝓝 (∫ p, f p ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ fi ?_
    · exact Eventually.of_forall fun K => (ti K).aestronglyMeasurable
    · refine Eventually.of_forall fun K => Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (le_min (nf p) K.cast_nonneg)]; exact min_le_left _ _
    · refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈f p⌉₊] with n hn
      exact (min_eq_left (Nat.ceil_le.mp hn)).symm
  have f1 : ∫ p, f p ∂ν = 1 := ch.one
  rw [f1] at t2
  set δ := min 1 (ε / (16 * (C + 1))) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δ2 : C * δ ≤ ε / 16 := by
    have h1 : C * δ ≤ C * (ε / (16 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  obtain ⟨K, hK2⟩ := (t2.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).exists
  set r := 1 - ∫ p, min (f p) K ∂ν with hr
  have r1 : r ≤ δ := by linarith
  have r0 : 0 ≤ r := by
    have := integral_mono (ti K) fi fun p => min_le_left (f p) (K:ℝ)
    rw [f1] at this; linarith
  set f' : S × ℝ → ℝ := fun p => (1 - δ) * (min (f p) K + r) + δ with hf'
  have mf' : Measurable f' := (((mf.min measurable_const).add_const r).const_mul _).add_const δ
  have b1 (p : S × ℝ) : 0 ≤ min (f p) K + r := add_nonneg (le_min (nf p) K.cast_nonneg) r0
  have b2 (p : S × ℝ) : min (f p) K + r ≤ K + 1 := add_le_add (min_le_right _ _) (r1.trans δ1)
  have b3 (p : S × ℝ) : min (f p) K + r ≤ f p + 1 := add_le_add (min_le_left _ _) (r1.trans δ1)
  have lo (p : S × ℝ) : δ ≤ f' p := by
    have := mul_nonneg (sub_nonneg.mpr δ1) (b1 p)
    simp only [hf']; linarith
  have hi (p : S × ℝ) : f' p ≤ K + 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1) (b1 p)
    have := b2 p
    simp only [hf']; linarith
  have i1 : Integrable (fun p => min (f p) K + r) ν := (ti K).fun_add (integrable_const r)
  have e1 : ∫ p, min (f p) K + r ∂ν = 1 := by rw [integral_add (ti K) (integrable_const r)]; simp [hr]
  have e2 : ∫ p, f' p ∂ν = 1 := by
    simp only [hf']
    rw [integral_add (i1.const_mul _) (integrable_const δ), integral_const_mul, e1]; simp
  have ch' : Chan π fun m x => f' (m, x) := chan_bd ch.prob mf' (fun m x => δ0.le.trans (lo _)) (fun m x => hi _) e2
  refine ⟨fun m x => f' (m, x), δ, K + 2, δ0, fun m x => lo _, fun m x => hi _, ch', ?_⟩
  have near := ch.near ch' M1 hC hK
  have d1 : ∫ p : S × ℝ, |h p.1 p.2 - f' (p.1, p.2)| ∂ν ≤ 4 * δ := by
    have j1 : Integrable (fun p => (f p - min (f p) K) + (r + δ * ((min (f p) K + r) + 1))) ν :=
      (int_sub fi (ti K)).fun_add ((integrable_const r).fun_add ((i1.fun_add (integrable_const 1)).const_mul δ))
    refine (integral_mono (int_sub ch.int ch'.int).abs j1 fun p => ?_).trans (le_of_eq_of_le ?_ (by linarith : r + (r + δ * (1 + 1)) ≤ 4 * δ))
    · have a1 := min_le_left (f p) (K:ℝ)
      have a2 := mul_nonneg δ0.le (b1 p)
      change |f p - f' p| ≤ _
      simp only [hf']
      rw [abs_le]
      constructor <;> linarith
    · rw [integral_add (int_sub fi (ti K)) ((integrable_const r).fun_add ((i1.fun_add (integrable_const 1)).const_mul δ)), integral_sub fi (ti K), f1,
        integral_add (integrable_const r) ((i1.fun_add (integrable_const 1)).const_mul δ), integral_const_mul, integral_add i1 (integrable_const 1), e1]
      simp [hr]
  have ig : Integrable (fun p => Tt M (f p + 1)) ν := (fk.fun_add fi).mono' ((tt_meas _).comp (mf.add_const 1)).aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (tt_nn M1 _)]
    exact (tt_le M1 (by linarith [nf p])).trans (kl_shift (nf p)))
  have d2 : ∫ p : S × ℝ, Tt M (h p.1 p.2) ∂ν ≤ ε / 4 := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun p => tt_nn M1 _) ig (Eventually.of_forall fun p => ?_)) hn2.le
    exact tt_mono M1 (by change f p ≤ f p + 1; linarith)
  have d3 : ∫ p : S × ℝ, Tt M (f' (p.1, p.2)) ∂ν ≤ ε / 4 := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun p => tt_nn M1 _) ig (Eventually.of_forall fun p => ?_)) hn2.le
    change Tt M (f' p) ≤ Tt M (f p + 1)
    have a1 := (tt_convex M1).2 (show min (f p) K + r ∈ Ici 0 from b1 p) (show (1:ℝ) ∈ Ici 0 from mem_Ici.mpr zero_le_one) (sub_nonneg.mpr δ1) δ0.le (by ring)
    simp only [smul_eq_mul, mul_one, tt_low M1, mul_zero, add_zero] at a1
    refine a1.trans ?_
    have a2 := mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1) (tt_nn M1 (min (f p) K + r))
    rw [one_mul] at a2
    exact a2.trans (tt_mono M1 (b3 p))
  have d4 := mul_le_mul_of_nonneg_left d1 hC
  intro Y V _ _ τ σ _ _ W hW hW'
  exact (near Y V τ σ W hW hW').trans (by linarith)

end Full
