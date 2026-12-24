import Full.Gi18
/-! **The fitted column**: the empirical law of the marks and the products of the rows with the axis converges in quadratic transport to the law of `(M, ζ)`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l : ℝ} {d n : ℕ}

/-- Law of `(M, ζ)`. -/
def mzl (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measure (S × ℝ) := (scl π h).map fun ω => (ω.1.1, zet π h p ω)

theorem ztv_meas (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) : Measurable (zet π h p) := by
  have a : StronglyMeasurable ((scl π h)[fun ω => ω.1.2 | MeasurableSpace.comap (mbo p) inferInstance]) := stronglyMeasurable_condExp.mono (mbo_meas p).comap_le
  exact a.measurable.div_const _

theorem mzl_eq (ch : Chan π h) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (nv π h p).map (fun t => (t.1, t.2.1)) = mzl π h p := by
  have mz := ztv_meas π h p
  have m1 : Measurable fun ω : (S × ℝ) × ℝ => (ω.1.1, zet π h p ω, p / (1 - p) * (zet π h p ω - (√p * ω.1.2 + √(1 - p) * ω.2))) := by fun_prop
  rw [← trip_eq ch h0 h1, trip, Measure.map_map (by fun_prop) m1]; rfl

theorem mzl_prob (ch : Chan π h) : IsProbabilityMeasure (mzl π h p) := by
  have := scl_prob ch
  have mz := ztv_meas π h p
  exact Measure.isProbabilityMeasure_map (by fun_prop : Measurable fun ω : (S × ℝ) × ℝ => (ω.1.1, zet π h p ω)).aemeasurable

/-- `ζ` has a second moment. -/
theorem mzl_two (ch : Chan π h) : Integrable (fun x : S × ℝ => x.2 ^ 2) (mzl π h p) := by
  have := scl_prob ch
  have := mark_prob ch
  have mz := ztv_meas π h p
  have m1 : Measurable fun ω : (S × ℝ) × ℝ => (ω.1.1, zet π h p ω) := by fun_prop
  have a : Integrable (fun q : S × ℝ => q.2 ^ 2) (markLaw π h) := (mark_intble ch).mpr (ch.m2_int.congr (Eventually.of_forall fun q => mul_comm _ _))
  have b : MemLp (fun ω : (S × ℝ) × ℝ => ω.1.2) 2 (scl π h) := (memLp_two_iff_integrable_sq (by fun_prop : Measurable fun ω : (S × ℝ) × ℝ => ω.1.2).aestronglyMeasurable).mpr (a.comp_fst g1)
  have c := (MemLp.condExp (m := MeasurableSpace.comap (mbo p) inferInstance) one_le_two b).integrable_sq
  rw [mzl, integrable_map_measure (by fun_prop) m1.aemeasurable]
  refine (c.div_const (√p ^ 2)).congr (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, zet, div_pow]

theorem X0_inner {q : Rf S (Ed d) n} (hq : ‖q.1‖ = 1) (i : Fin n) : ⟪X0 q i, q.1⟫ = (q.2.1 i).2.1 := by
  rw [X0, Mt, rwz, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hq]; ring

/-- The columns are close. -/
theorem col_near [Fintype S] {D : Fin n → S × Ed d} {e : Ed d} {q : Rf S (Ed d) n} {ε1 B : ℝ} (H : Ng ε1 D e q) (hq : ‖q.1‖ = 1) (hB : ‖rm fun i => (D i).2‖ ^ 2 ≤ B * n) (B0 : 0 ≤ B) :
    ∑ i, rcost ((D i).1, ⟪(D i).2, e⟫) ((q.2.1 i).1, (q.2.1 i).2.1) ≤ (3 + 2 * B) * ε1 * n := by
  classical
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨N, h1, h2⟩ := H.marks
  have s1 : ∑ i, (if (D i).1 = (q.2.1 i).1 then (0:ℝ) else 1) ≤ ε1 * n := by
    refine le_trans ?_ h2
    have : (N.card : ℝ) = ∑ i, if i ∈ N then (1:ℝ) else 0 := by simp
    rw [this]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ N
    · rw [if_pos hi]; split_ifs <;> norm_num
    · rw [if_neg hi, if_pos (h1 i hi)]
  have pt (i : Fin n) : (⟪(D i).2, e⟫ - (q.2.1 i).2.1) ^ 2 ≤ 2 * ⟪(D i).2, e - q.1⟫ ^ 2 + 2 * ‖(D i).2 - X0 q i‖ ^ 2 := by
    have a : ⟪(D i).2, e⟫ - (q.2.1 i).2.1 = ⟪(D i).2, e - q.1⟫ + ⟪(D i).2 - X0 q i, q.1⟫ := by rw [← X0_inner hq i, inner_sub_right, inner_sub_left]; ring
    have b : ⟪(D i).2 - X0 q i, q.1⟫ ^ 2 ≤ ‖(D i).2 - X0 q i‖ ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [hq, mul_one])) 2
    rw [a]; nlinarith [sq_nonneg (⟪(D i).2, e - q.1⟫ - ⟪(D i).2 - X0 q i, q.1⟫)]
  have s2 : ∑ i, (⟪(D i).2, e⟫ - (q.2.1 i).2.1) ^ 2 ≤ 2 * (B * n * ε1) + 2 * (ε1 * n) := by
    refine (Finset.sum_le_sum fun i _ => pt i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have a := (rm_sum (fun i => (D i).2) (e - q.1)).trans (mul_le_mul hB H.axis (sq_nonneg _) (by positivity))
    linarith [H.rows]
  have e1 : ∑ i, rcost ((D i).1, ⟪(D i).2, e⟫) ((q.2.1 i).1, (q.2.1 i).2.1) = ∑ i, (if (D i).1 = (q.2.1 i).1 then (0:ℝ) else 1) + ∑ i, (⟪(D i).2, e⟫ - (q.2.1 i).2.1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rcost]
  rw [e1]; linarith

theorem ref_list (ν : Measure (S × ℝ × ℝ)) [IsProbabilityMeasure ν] [Nontrivial (Ed d)] : (rl ν (Ed d) n).map (fun q i => ((q.2.1 i).1, (q.2.1 i).2.1)) = Measure.pi fun _ : Fin n => ν.map fun t => (t.1, t.2.1) := by
  have := (sphU_sph (E := Ed d)).prob
  have mp : Measurable fun t : S × ℝ × ℝ => (t.1, t.2.1) := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := ν) mp.aemeasurable
  have a := Measure.pi_map_pi (μ := fun _ : Fin n => ν) (f := fun _ => fun t : S × ℝ × ℝ => (t.1, t.2.1)) fun _ => mp.aemeasurable
  have m1 : Measurable fun (x : Fin n → S × ℝ × ℝ) i => ((x i).1, (x i).2.1) := by fun_prop
  have b : (rl ν (Ed d) n).map (fun q => q.2.1) = Measure.pi fun _ : Fin n => ν := by
    have c : Measurable fun q : Rf S (Ed d) n => q.2 := measurable_snd
    have e : (fun q : Rf S (Ed d) n => q.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map measurable_fst measurable_snd, rl, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← a, ← b, Measure.map_map m1 (by fun_prop)]; rfl

variable [Fintype S] [MeasurableSingletonClass S]

/-- **The fitted column.** -/
theorem emp_row (M : Margin π h) (hl : 0 < l) (hU : Uni (Psi π h) l p) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l, dl M.chan (sphU (Ed k.1)) k.2 0
    {ω | ¬ ∃ Δ : Measure ((S × ℝ) × (S × ℝ)), Coupling (emp fun i => ((ω.1 i).1, ⟪(ω.1 i).2, ax M.chan k.1 k.2 ω⟫)) (mzl π h p) Δ ∧ ∫⁻ x, ENNReal.ofReal (rcost x.1 x.2) ∂Δ ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal ε := by
  classical
  have := M.prob
  have ch := M.chan
  have := nv_prob ch hU.mem.1 hU.mem.2.le
  have := mzl_prob (p := p) ch
  obtain ⟨B0, B00, hB⟩ := op_jd ch hl
  obtain ⟨B, Bp, hB'⟩ : ∃ B > 0, B0 / B ≤ ε / 4 := ⟨(B0 + 1) / (ε / 4), by positivity, by rw [div_le_iff₀ (by positivity)]; field_simp; linarith⟩
  obtain ⟨ε1, e1, h1, h2⟩ : ∃ ε1 > 0, ε1 ≤ ε / 4 ∧ (3 + 2 * B) * ε1 < ε / 4 := by
    refine ⟨min (ε / 4) (ε / (8 * (3 + 2 * B))), by positivity, min_le_left _ _, ?_⟩
    have a := mul_le_mul_of_nonneg_left (min_le_right (ε / 4) (ε / (8 * (3 + 2 * B)))) (show 0 ≤ 3 + 2 * B by positivity)
    have b : (3 + 2 * B) * (ε / (8 * (3 + 2 * B))) = ε / 8 := by field_simp
    linarith
  have rn : Tendsto (fun k : ℕ × ℕ => k.2) (Rg l) atTop := tendsto_natCast_atTop_iff.mp Rg.rows
  have I := rn.eventually ((iid_lim (mzl_two (p := p) ch) (show 0 < ε / 4 by positivity)).eventually (ge_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal (ε / 4) from ENNReal.ofReal_pos.mpr (by positivity))))
  filter_upwards [rep_pos ch hl hU hp e1, hB, I, Rg.pos (l := l), (Rg.dim hl).eventually_ge_atTop 1] with k ⟨⟨Γ, pΓ, a1, a2, a3⟩, _⟩ op iid k0 d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have := hρ.prob
  have := jd_prob ch hρ k.2 0
  have hn : 0 < k.2 := by exact_mod_cast k0
  have mX : Measurable fun ω : Dt S (Ed k.1) k.2 => ax ch k.1 k.2 ω := ax_meas ch
  have mY : Measurable fun (ω : Dt S (Ed k.1) k.2) (i : Fin k.2) => ((ω.1 i).1, ⟪(ω.1 i).2, ax ch k.1 k.2 ω⟫) := by
    refine measurable_pi_lambda _ fun i => ?_
    have m1 : Measurable fun ω : Dt S (Ed k.1) k.2 => (ω.1 i).1 := by fun_prop
    have m2 : Measurable fun ω : Dt S (Ed k.1) k.2 => (ω.1 i).2 := by fun_prop
    exact m1.prodMk (m2.inner mX)
  have my : Measurable fun (q : Rf S (Ed k.1) k.2) (i : Fin k.2) => ((q.2.1 i).1, (q.2.1 i).2.1) := by fun_prop
  have ly := ref_list (d := k.1) (n := k.2) (nv π h p)
  rw [mzl_eq ch hU.mem.1 hU.mem.2.le] at ly
  have c1 : Γ {q | B * k.2 < ‖rm fun i => (q.1.1 i).2‖ ^ 2} ≤ ENNReal.ofReal (ε / 4) := by
    have mS : MeasurableSet {ω : Dt S (Ed k.1) k.2 | B * k.2 < ‖rm fun i => (ω.1 i).2‖ ^ 2} :=
      measurableSet_lt measurable_const ((rm_meas.comp (by fun_prop : Measurable fun (ω : Dt S (Ed k.1) k.2) i => (ω.1 i).2)).pow_const 2)
    refine (Measure.le_map_apply measurable_fst.aemeasurable {ω : Dt S (Ed k.1) k.2 | B * k.2 < ‖rm fun i => (ω.1 i).2‖ ^ 2}).trans ?_
    rw [a1, ← jd_snd ch hρ k.2 0, Measure.map_apply measurable_snd mS]
    refine ((op 0).mk (fun _ => sq_nonneg _) (show 0 < B * k.2 by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_mul_right _ _ k0.ne']; exact hB'
  have c2 : Γ {q | ¬ ‖q.2.1‖ = 1} ≤ ENNReal.ofReal 0 := by
    have mS : MeasurableSet {q : Rf S (Ed k.1) k.2 | ¬ ‖q.1‖ = 1} := (measurableSet_eq_fun (measurable_fst.norm) measurable_const).compl
    refine (Measure.le_map_apply measurable_snd.aemeasurable {q : Rf S (Ed k.1) k.2 | ¬ ‖q.1‖ = 1}).trans ?_
    rw [a2, ENNReal.ofReal_zero, rl]
    exact le_of_eq (ae_iff.mp (Measure.quasiMeasurePreserving_fst.ae hρ.nm))
  have bad : Γ {q | ¬ ∑ i, rcost ((q.1.1 i).1, ⟪(q.1.1 i).2, ax ch k.1 k.2 q.1⟫) ((q.2.2.1 i).1, (q.2.2.1 i).2.1) < ε / 4 * k.2} ≤ ENNReal.ofReal (ε / 4 + ε / 4 + 0) := by
    refine (measure_mono fun q hq => ?_).trans (ub (ub (a3.trans (ENNReal.ofReal_le_ofReal h1)) c1 (by positivity) (by positivity)) c2 (by positivity) le_rfl)
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt] at hcon
    obtain ⟨⟨y1, y2⟩, y3⟩ := hcon
    exact hq ((col_near y1 y3 y2 Bp.le).trans_lt (mul_lt_mul_of_pos_right h2 k0))
  have F := emp_near hn a1 a2 mY my ly hε (show 0 ≤ ε / 4 by positivity) (by positivity) iid bad
  exact F.trans (ENNReal.ofReal_le_ofReal (by linarith))
end Full
