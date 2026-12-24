import Full.Un10
/-! **The winner of the validation has nearly the best alignment.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p η δ : ℝ}

theorem cnd_cast (ρ : Measure (Ed d)) {k k' m m' : ℕ} (hk : k' = k) (hm : m' = m) (h : m ≤ n) (h' : m' ≤ n) (x : Fin n → Ed d) : cnd ρ (sfu k') (fst h' x) = cnd ρ (sfu k) (fst h x) := by
  subst hk hm; rfl

theorem cdl_pair (k : ℕ) (hm : m ≤ n) (hm' : m ≤ n - Nat.sqrt n) (x : Fin n → Ed d) : cdl d n (Nat.pair k m) x = cnd (sphU (Ed d)) (sfu k) (fst hm x) := by
  refine cnd_cast _ (by rw [Nat.unpair_pair]) ?_ hm _ x
  rw [cln, Nat.unpair_pair]; exact min_eq_left hm'

theorem vsc_zero {l : ℕ} {x : Fin n → Ed d} (h : cdl d n l x = 0) : vsc d n l x = Nat.sqrt n := by
  have card : Fintype.card {i : Fin n // ¬ (i : ℕ) < n - Nat.sqrt n} = Nat.sqrt n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin_lt_of_le (Nat.sub_le _ _)]
    have := Nat.sqrt_le_self n
    omega
  simp only [vsc, h, inner_zero_right, le_refl, and_true]
  rw [Finset.sum_boole, ← Fintype.card_subtype, card]

/-- The bound for all candidates together. -/
def vbd (n : ℕ) (g : ℝ) : ℝ := ((n + 1) ^ 2 + 1) * (2 * Real.exp (-(2 * Nat.sqrt n * g ^ 2)))

theorem vbd_lim {g : ℝ} (hg : 0 < g) : Tendsto (fun n => vbd n g) atTop (𝓝 0) := by
  set a := 2 * g ^ 2 with ha
  have a0 : 0 < a := by positivity
  have hs : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩)
  have h1 : Tendsto (fun n : ℕ => a * ((Nat.sqrt n : ℝ) + 1)) atTop atTop := (tendsto_atTop_add_const_right _ _ hs).const_mul_atTop a0
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1).const_mul (4 * Real.exp a / a ^ 4)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => by unfold vbd; positivity) (fun n => ?_) h2
  have t0 : (0:ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
  have t1 : (n : ℝ) + 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    have : n + 1 ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := this
    rw [sq]; exact_mod_cast this
  have t2 : ((n : ℝ) + 1) ^ 2 + 1 ≤ 2 * ((Nat.sqrt n : ℝ) + 1) ^ 4 := by
    have a1 : ((n : ℝ) + 1) ^ 2 ≤ (((Nat.sqrt n : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) t1 2
    have a2 : 1 ≤ ((Nat.sqrt n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    have a3 : (((Nat.sqrt n : ℝ) + 1) ^ 2) ^ 2 = ((Nat.sqrt n : ℝ) + 1) ^ 4 := by ring
    linarith
  have e : 4 * Real.exp a / a ^ 4 * ((a * ((Nat.sqrt n : ℝ) + 1)) ^ 4 * Real.exp (-(a * ((Nat.sqrt n : ℝ) + 1)))) = 2 * ((Nat.sqrt n : ℝ) + 1) ^ 4 * (2 * Real.exp (-(2 * Nat.sqrt n * g ^ 2))) := by
    have : Real.exp (-(2 * Nat.sqrt n * g ^ 2)) = Real.exp a * Real.exp (-(a * ((Nat.sqrt n : ℝ) + 1))) := by rw [← Real.exp_add]; congr 1; rw [ha]; ring
    rw [this]; field_simp; ring
  change vbd n g ≤ 4 * Real.exp a / a ^ 4 * ((a * ((Nat.sqrt n : ℝ) + 1)) ^ 4 * Real.exp (-(a * ((Nat.sqrt n : ℝ) + 1))))
  rw [e, vbd]
  exact mul_le_mul_of_nonneg_right t2 (by positivity)

/-- All candidates are validated with high probability, for the joint law of the direction and the rows. -/
theorem val_all (C : Cls f) [Nontrivial (Ed d)] (hn : 0 < n) (hη : 0 ≤ η) :
    smp dU (U1 f) d n {z | ∃ l ≤ (n + 1) ^ 2, ‖cdl d n l (rws z.2)‖ = 1 ∧ Nat.sqrt n * η ≤ |vsc d n l (rws z.2) - Nat.sqrt n * risk f ⟪cdl d n l (rws z.2), z.1⟫|} ≤ ENNReal.ofReal (vbd n η) := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  let V (l : ℕ) : Set (Ed d × (Fin n → Ed d)) := {q | ‖cdl d n l q.2‖ = 1 ∧ Nat.sqrt n * η ≤ |vsc d n l q.2 - Nat.sqrt n * risk f ⟪cdl d n l q.2, q.1⟫|}
  have mV (l : ℕ) : MeasurableSet (V l) := by
    have m1 : Measurable fun q : Ed d × (Fin n → Ed d) => cdl d n l q.2 := (cdl_meas d n l).comp measurable_snd
    have m2 : Measurable fun q : Ed d × (Fin n → Ed d) => vsc d n l q.2 := (vsc_meas d n l).comp measurable_snd
    have m3 : Measurable fun q : Ed d × (Fin n → Ed d) => risk f ⟪cdl d n l q.2, q.1⟫ := C.risk_cont.measurable.comp (m1.inner measurable_fst)
    exact (measurableSet_eq_fun m1.norm measurable_const).inter (measurableSet_le measurable_const (m2.sub (m3.const_mul _)).abs)
  have hV (l : ℕ) : jm C.dns d n (V l) ≤ ENNReal.ofReal (2 * Real.exp (-(2 * Nat.sqrt n * η ^ 2))) := by
    rw [← lintegral_indicator_one (mV l), jm_lint C.dns n (measurable_one.indicator (mV l))]
    refine (lintegral_mono_ae (hρ.nm.mono fun v hv => ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
    have mv : MeasurableSet (Prod.mk v ⁻¹' V l) := measurable_prodMk_left (mV l)
    have e : ∫⁻ x, (V l).indicator 1 (v, x) ∂(Measure.pi fun _ : Fin n => rlw f v) = (Measure.pi fun _ : Fin n => rlw f v) (Prod.mk v ⁻¹' V l) := by
      rw [← lintegral_indicator_one mv]; rfl
    rw [e]; exact cl_one C hv l hn hη
  have T := smp_jl C.dns C.marg.chan (d := d) n
  have hU : {z : Ed d × (Fin n → Unit × Ed d) | ∃ l ≤ (n + 1) ^ 2, ‖cdl d n l (rws z.2)‖ = 1 ∧ Nat.sqrt n * η ≤ |vsc d n l (rws z.2) - Nat.sqrt n * risk f ⟪cdl d n l (rws z.2), z.1⟫|} ⊆
      ⋃ l ∈ Finset.Iic ((n + 1) ^ 2), (fun q : Ed d × (Fin n → Unit × Ed d) => (q.1, rws q.2)) ⁻¹' V l := by
    rintro z ⟨l, hl, h⟩
    simp only [mem_iUnion]
    exact ⟨l, Finset.mem_Iic.mpr hl, h⟩
  refine (measure_mono hU).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun l _ => (T.measure_preimage (mV l).nullMeasurableSet).trans_le (hV l)).trans ?_
  have e : (((n + 1) ^ 2 + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (((n : ℝ) + 1) ^ 2 + 1) := by rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, e, ← ENNReal.ofReal_mul (by positivity), vbd]
end Full
