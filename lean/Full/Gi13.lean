import Full.Gi12
/-! **Row prediction for the experiment**, `p = 0`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ} {d n : ℕ}

/-- `E[χ(M, G) | M = m]`. -/
def kz (h χ : S → ℝ → ℝ) (m : S) : ℝ := ∫ x, χ m x * h m x ∂g1

/-- Average residual of the rows without a fitted column. -/
def prz (χ : S → ℝ → ℝ) (k : S → ℝ) (c : Fin n → ℝ) (v : Ed d) (ω : Dt S (Ed d) n) : ℝ :=
  (∑ i, c i * (χ (ω.1 i).1 ⟪(ω.1 i).2, v⟫ - k (ω.1 i).1)) / n

variable [Fintype S] [MeasurableSingletonClass S]

theorem kz_bd (M : Margin π h) (bχ : ∀ m x, |χ m x| ≤ K) (m : S) : |kz h χ m| ≤ K := by
  have e : K = ∫ x, K * h m x ∂g1 := by rw [integral_const_mul, M.one m, mul_one]
  conv_rhs => rw [e]
  rw [kz, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((M.h_int m).const_mul K) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (M.nn _ _)]
  exact mul_le_mul_of_nonneg_right (bχ _ _) (M.nn _ _)

theorem kz_nice (M : Margin π h) (bχ : ∀ m x, |χ m x| ≤ K) : Nice (fun m (_ : ℝ) => kz h χ m) K :=
  nice_of (fun _ => measurable_const) (fun m _ => kz_bd M bχ m) fun m η hη => ⟨0, le_rfl, fun y y' => by rw [sub_self, abs_zero, zero_mul, add_zero]; exact hη.le⟩

theorem Lm_zero (M : Margin π h) : Lm π h χ (fun m _ => kz h χ m) 0 = 0 := by
  have a (m : S) (b : ℝ) : sm h 0 m b = 1 := by
    rw [← M.one m]; unfold sm; simp
  have b (m : S) (b : ℝ) : sm (hx h χ) 0 m b = kz h χ m := by
    unfold sm kz hx; simp [mul_comm]
  unfold Lm
  simp [a, b]

theorem prz_meas (mχ : Measurable (Function.uncurry χ)) (k : S → ℝ) {Ξ : Type} [MeasurableSpace Ξ] {c : Dt S (Ed d) n × Ξ → Fin n → ℝ} (mc : Measurable c) :
    Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => prz χ k (c (q.1.2, q.2)) q.1.1 q.1.2 := by
  unfold prz
  have mk : Measurable k := measurable_of_finite k
  have w1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2, q.2) := by fun_prop
  have w3 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => q.1.1 := by fun_prop
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  have a1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => c (q.1.2, q.2) i := (measurable_pi_apply i).comp (mc.comp w1)
  have m1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2.1 i).1 := by fun_prop
  have m2 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2.1 i).2 := by fun_prop
  have a2 := Measurable.comp (g := Function.uncurry χ) (f := fun q : (Ed d × Dt S (Ed d) n) × Ξ => ((q.1.2.1 i).1, ⟪(q.1.2.1 i).2, q.1.1⟫)) mχ (m1.prodMk (m2.inner w3))
  exact a1.mul (a2.sub (mk.comp m1))

/-- **Row prediction for the experiment, `p = 0`.** -/
theorem row_zero (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 < K) (hl : 0 < l) (hU : Uni (Psi π h) l 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in Rg l, ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (c : Dt S (Ed g.1) g.2 × Ξ → Fin g.2 → ℝ), Measurable c →
      (∀ x, ∑ i, c x i ^ 2 ≤ (g.2:ℝ)) → ((jd M.chan (sphU (Ed g.1)) g.2 0).prod κ) {q | ε < |prz χ (kz h χ) (c (q.1.2, q.2)) q.1.1 q.1.2|} ≤ ENNReal.ofReal ε := by
  have pI : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨P, P0, hP⟩ : ∃ P > 0, 2 * K * P = (ε / 2) ^ 2 := ⟨(ε / 2) ^ 2 / (2 * K), by positivity, by field_simp⟩
  have NH := kz_nice M bχ
  obtain ⟨ζ1, z1, N, h1⟩ := fa_bad (p := 0) M mχ bχ hK.le (show 0 < ε / 2 by positivity) (show 0 < ε / 2 by positivity)
  obtain ⟨ζ2, z2, h2⟩ := pf_bad M mχ bχ NH pI (show 0 < ε / 2 by positivity) P0 (by rw [Lm_zero M]; positivity)
  obtain ⟨s, h4⟩ := (ov_lim M.chan hl hU (show 0 < min ζ1 ζ2 by positivity)).exists
  filter_upwards [Rg.pred.eventually h4, (Rg.dim hl).eventually_ge_atTop 1, Rg.rows.eventually_ge_atTop ((N + 1 : ℕ) : ℝ)] with g g4 d1 n1 Ξ _ κ _ c mc hc
  obtain ⟨d, n⟩ := g
  have n1 : N + 1 ≤ n := by exact_mod_cast n1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at g4
  have : Nonempty (Fin d) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed d)
  set t := sst (Ed d) s
  have := jd_prob M.chan hρ (m + 1) t
  have := dl_prob M.chan (m + 1) t hρ
  have mS : MeasurableSet {q : (Ed d × Dt S (Ed d) (m + 1)) × Ξ | ε < |prz χ (kz h χ) (c (q.1.2, q.2)) q.1.1 q.1.2|} := measurableSet_lt measurable_const (prz_meas mχ _ mc).abs
  rw [← (rp_mp M.chan hρ (m + 1) t κ).measure_preimage mS.nullMeasurableSet]
  have f1 : MeasurePreserving (Prod.fst : (Ed d × Dt S (Ed d) (m + 1)) × (Ed d × Ξ) → _) ((jd M.chan (sphU (Ed d)) (m + 1) t).prod ((stdGaussian (Ed d)).prod κ)) (jd M.chan (sphU (Ed d)) (m + 1) t) := measurePreserving_fst
  have fs : MeasurePreserving (Prod.snd : Ed d × Dt S (Ed d) (m + 1) → _) (jd M.chan (sphU (Ed d)) (m + 1) t) (dl M.chan (sphU (Ed d)) (m + 1) t) := ⟨measurable_snd, jd_snd M.chan hρ (m + 1) t⟩
  have f2 := fs.comp f1
  set c' : Dt S (Ed d) (m + 1) × (Ed d × Ξ) → Fin (m + 1) → ℝ := fun x => c (nz (x.1, x.2.1), x.2.2) with hc'
  have mc' : Measurable c' := mc.comp ((nz_meas.comp (by fun_prop : Measurable fun x : Dt S (Ed d) (m + 1) × (Ed d × Ξ) => (x.1, x.2.1))).prodMk (by fun_prop))
  have a1 := h1 (Ed d) (sphU (Ed d)) hρ m t (by omega) (g4.trans (min_le_left _ _)) _ ((stdGaussian (Ed d)).prod κ) c' mc' fun x => hc _
  have a2 := (f2.measure_preimage_le _).trans (h2 (Ed d) (sphU (Ed d)) hρ m t (g4.trans (min_le_right _ _)))
  refine (measure_mono fun x hx => ?_).trans ((ub a1 a2 (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  by_contra hcon
  simp only [Set.mem_union, not_or, Set.mem_preimage, Set.mem_ofPred_eq, not_lt] at hcon
  obtain ⟨y1, y2⟩ := hcon
  have y2 : Pf M.chan (sphU (Ed d)) (m + 1) t χ (fun m _ => kz h χ m) x.1.2 ≤ P := y2
  have e : prz χ (kz h χ) (c (nz (x.1.2, x.2.1), x.2.2)) x.1.1 (nz (x.1.2, x.2.1)) = fa1 M.chan (sphU (Ed d)) (m + 1) t χ (c' (x.1.2, x.2)) x.1.2 x.1.1 +
      (∑ i, c' (x.1.2, x.2) i * (xa M.chan (sphU (Ed d)) (m + 1) t χ x.1.2 i - kz h χ (x.1.2.1 i).1)) / ((m + 1 : ℕ) : ℝ) := by
    rw [prz, fa1, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc', nz, xr]; ring
  have w := wres_bd (K := 2 * K) (W := P) (Nat.succ_pos m) (hc (nz (x.1.2, x.2.1), x.2.2)) (r := fun i => xa M.chan (sphU (Ed d)) (m + 1) t χ x.1.2 i - kz h χ (x.1.2.1 i).1)
    (fun i => (abs_sub _ _).trans (by linarith [xa_bd M.chan hρ (m + 1) t bχ x.1.2 i, kz_bd M bχ (x.1.2.1 i).1])) y2
  rw [hP, Real.sqrt_sq (by positivity)] at w
  have hx : ε < |prz χ (kz h χ) (c (nz (x.1.2, x.2.1), x.2.2)) x.1.1 (nz (x.1.2, x.2.1))| := hx
  rw [e] at hx
  have b1 := abs_le_of_sq_le_sq y1 (by positivity)
  linarith [abs_add_le (fa1 M.chan (sphU (Ed d)) (m + 1) t χ (c' (x.1.2, x.2)) x.1.2 x.1.1) ((∑ i, c' (x.1.2, x.2) i * (xa M.chan (sphU (Ed d)) (m + 1) t χ x.1.2 i - kz h χ (x.1.2.1 i).1)) / ((m + 1 : ℕ) : ℝ))]
end Full
