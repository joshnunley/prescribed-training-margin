import Full.Gen2
/-! **Gaussian replacement for general channels with a weak side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {g h h1 h2 f1 f2 f3 : S → ℝ → ℝ} {p c C Λ l ε κ θ M2 M3 : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E}

/-- Coupling of the data of two nearby channels. -/
theorem Dc.cpl [MeasurableEq S] [IsProbabilityMeasure π] (D : Dc π h g θ f1 f2 f3 κ M2 M3) (ch : Chan π h) (cg : Chan π g) (hρ : Sph ρ) (t : ℝ≥0) {e : ℝ} (q0 : |qt ch ρ n t - p| ≤ e) (q1 : |qt cg ρ n t - p| ≤ e)
    (q2 : |qt (fg_chan D.c1 D.c2 D.t0.le D.t1.le) ρ n t - p| ≤ e) (q3 : |qt (fg_chan D.c1 D.c3 D.t0.le D.t1.le) ρ n t - p| ≤ e) (q4 : |qt (fg_chan D.c1 one_chan D.t0.le D.t1.le) ρ n t - p| ≤ e) :
    ∃ Γ : Measure (Dt S E n × Dt S E n), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl ch ρ n t ∧ Γ.map Prod.snd = dl cg ρ n t ∧ Mb Γ (fun q => ‖dm ch ρ n t q.1 - dm cg ρ n t q.2‖ ^ 2) (32 * e) ∧
      Mb Γ (fun q => ∑ i, ‖(q.1.1 i).2 - (q.2.1 i).2‖ ^ 2) (κ * n) ∧ ∫⁻ q, ∑ i, dc (q.1.1 i).1 (q.2.1 i).1 ∂Γ ≤ ENNReal.ofReal (κ * n) := by
  obtain ⟨c1, c2, c3, t0, t1, te, hbe, rfl, rfl, k2, k3, b2, b3, m2, m3, mb⟩ := D
  obtain ⟨Γ, a1, a2, a3, a4, a5, a6⟩ := cmp c1 c2 c3 t0.le t1.le b2 b3 hρ n t
  rw [abs_le] at q0 q1 q2 q3 q4
  refine ⟨Γ, a1, a2, a3, a4.le ?_, a5.le ?_, a6.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · linarith [q0.1, q1.1, q2.2, q3.2, q4.1]
  · exact mul_le_mul_of_nonneg_right mb (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right te (Nat.cast_nonneg _)

/-- Composition of the three comparisons. -/
theorem ng_chain {D D' : Fin n → S × E} {m m' : E} {r r' : Rf S E n} {A τ ε1 : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (H1 : ∑ i, ‖(D i).2 - (D' i).2‖ ^ 2 ≤ A * n) (H2 : ∑ i, dc (D i).1 (D' i).1 ≤ ENNReal.ofReal (A * n))
    (H3 : ‖m - m'‖ ^ 2 ≤ τ) (H4 : |‖m‖ ^ 2 - p| ≤ p / 2) (H5 : Ng ε1 D' (dr m') r') (H6 : Rr ε1 r r') (h1 : 3 * (A + 2 * ε1) ≤ ε) (h2 : 16 * τ / p + 2 * ε1 ≤ ε) (h0 : 0 ≤ ε1) : Ng ε D (dr m) r := by
  classical
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have k (i : Fin n) : ‖(D i).2 - X0 r i‖ ^ 2 ≤ 3 * (‖(D i).2 - (D' i).2‖ ^ 2 + ‖(D' i).2 - X0 r' i‖ ^ 2 + ‖X0 r i - X0 r' i‖ ^ 2) := by
      have e : (D i).2 - X0 r i = ((D i).2 - (D' i).2) + ((D' i).2 - X0 r' i) + (X0 r' i - X0 r i) := by abel
      have t := norm_add₃_le (a := (D i).2 - (D' i).2) (b := (D' i).2 - X0 r' i) (c := X0 r' i - X0 r i)
      rw [← e, norm_sub_rev (X0 r' i)] at t
      refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
      nlinarith [sq_nonneg (‖(D i).2 - (D' i).2‖ - ‖(D' i).2 - X0 r' i‖), sq_nonneg (‖(D' i).2 - X0 r' i‖ - ‖X0 r i - X0 r' i‖), sq_nonneg (‖(D i).2 - (D' i).2‖ - ‖X0 r i - X0 r' i‖)]
    refine (Finset.sum_le_sum fun i _ => k i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := mul_le_mul_of_nonneg_right h1 n0
    linarith [H5.rows, H6.rows]
  · have m0 : m ≠ 0 := by
      rintro rfl
      rw [norm_zero, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_pos hp] at H4; linarith
    have x2 : p / 2 ≤ ‖m‖ ^ 2 := by linarith [(abs_le.mp H4).1]
    have x3 : ‖dr m - dr m'‖ ^ 2 ≤ 8 * τ / p := by
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (unit_sub (y := m') m0) 2
      rw [div_pow, mul_pow] at a1
      refine a1.trans ?_
      have τ0 : 0 ≤ τ := (sq_nonneg _).trans H3
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith [mul_le_mul_of_nonneg_left x2 (by positivity : 0 ≤ 8 * τ), mul_le_mul_of_nonneg_right H3 hp.le]
    have x4 := H5.axis
    rw [← H6.axis] at x4
    have t := norm_sub_le_norm_sub_add_norm_sub (dr m) (dr m') r.1
    have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    have e : 16 * τ / p = 2 * (8 * τ / p) := by ring
    nlinarith [sq_nonneg (‖dr m - dr m'‖ - ‖dr m' - r.1‖)]
  · obtain ⟨N1, a1, b1⟩ := card_dc _ _ (by positivity) H2
    obtain ⟨N2, a2, b2⟩ := H5.marks
    obtain ⟨N3, a3, b3⟩ := H6.marks
    refine ⟨N1 ∪ N2 ∪ N3, fun i hi => ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at hi
      rw [a1 i hi.1.1, a2 i hi.1.2, a3 i hi.2]
    · have c1 : ((N1 ∪ N2 ∪ N3).card : ℝ) ≤ N1.card + N2.card + N3.card := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have := mul_le_mul_of_nonneg_right h1 n0
      have h5 : 0 ≤ (A + 2 * ε1) * n := by positivity
      linarith
end

/-- **Coupling of the data with the reference matrix for a general channel.** -/
theorem gen_cpl [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    ∃ Γ : Measure (Dt S (Ed k.1) k.2 × Rf S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ∧ Γ.map Prod.snd = rl (nv π h p) (Ed k.1) k.2 ∧
      Γ {q | ¬ Ng ε q.1.1 (dr (dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} ≤ ENNReal.ofReal ε := by
  have := ch.prob
  have p1 := hu.mem.2
  set ε1 := ε / 12 with hε1
  have e10 : 0 < ε1 := by positivity
  set τ := ε * p / 32 with hτ
  have τ0 : 0 < τ := by positivity
  have pn := nv_prob ch hp.le p1.le
  obtain ⟨δ, δ0, Hδ⟩ := ref_cpl (nv_ne ch hl hu hp) hl e10
  obtain ⟨κ1, k10, Hκ⟩ := nv_near ch hp p1 δ0
  set e := min (τ * ε1 / 32) (p / 2 * ε1) with he
  have e0 : 0 < e := by positivity
  obtain ⟨η, η0, Hη⟩ := qt_near2 ch hl hu e0
  obtain ⟨g, g1', g2', c, C, Λ, p', θ, f1, f2, f3, M2, M3, T, cg, hp', n1, D⟩ := near_smo ch hl hu (show 0 < min (min κ1 (η / 4)) (ε1 * ε1) by positivity)
  set κ := min (min κ1 (η / 4)) (ε1 * ε1) with hκ
  have z1 : κ ≤ κ1 := (min_le_left _ _).trans (min_le_left _ _)
  have z2 : 4 * κ ≤ η := by have : κ ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have z3 : κ ≤ ε1 * ε1 := min_le_right _ _
  obtain ⟨p0', p1', hC⟩ := Hκ g p' θ f1 f2 f3 M2 M3 ⟨D.c1, D.c2, D.c3, D.t0, D.t1, D.te.trans z1, D.hbe.trans z1, D.e2, D.e3, D.k2.trans z1, D.k3.trans z1, D.b2, D.b3, D.m2, D.m3, D.mb.trans z1⟩ (n1.trans z1)
  have A2 := Hδ _ hC
  obtain ⟨r, hr⟩ := (Ft_iff.mp (T.sm_cpl cg hl hp' p0' e10)).exists
  have Q0 := Hη S π h ch fun q _ => by rw [sub_self, abs_zero]; exact η0.le
  have Q1 := Hη S π g cg fun q hq => (D.psi hq).2.2.2.trans z2
  have Q2 := Hη (S × Bool) (π.prod (bm θ)) (fg f1 f2) (fg_chan D.c1 D.c2 D.t0.le D.t1.le) fun q hq => (D.psi hq).1.trans z2
  have Q3 := Hη (S × Bool) (π.prod (bm θ)) (fg f1 f3) (fg_chan D.c1 D.c3 D.t0.le D.t1.le) fun q hq => (D.psi hq).2.2.1.trans z2
  have Q4 := Hη (S × Bool) (π.prod (bm θ)) (fg f1 fun _ _ => 1) (fg_chan D.c1 one_chan D.t0.le D.t1.le) fun q hq => (D.psi hq).2.1.trans z2
  filter_upwards [hr, Q0, Q1, Q2, Q3, Q4, ov_lim ch hl hu e0] with s B1 B2 B3 B4 B5 B6 B7
  filter_upwards [A2, B1, B2, B3, B4, B5, B6, B7, (Rg.dim hl).eventually_ge_atTop 1, Rg.pos] with k hc hb q0 q1 q2 q3 q4 hov d1 n0
  have d1' : 1 ≤ k.1 := by exact_mod_cast d1
  have : Nonempty (Fin k.1) := ⟨⟨0, d1'⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have := hρ.prob
  obtain ⟨Γa, a1, a2, a3, a4, a5, a6⟩ := D.cpl ch cg hρ (n := k.2) (sst (Ed k.1) s) q0 q1 q2 q3 q4
  obtain ⟨Γb, b1, b2, b3, b4⟩ : ∃ Γ : Measure (Dt S (Ed k.1) k.2 × (Sb S (Ed k.1) k.2 × (Fin k.2 → Ed k.1))), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ∧
      Γ.map Prod.snd = (ar π g g1' g2' p' (Ed k.1) k.2 √(p' / k.1)).prod (be (Ed k.1) k.2) ∧ Γ {q | ¬ Nr g g1' p' ε1 q.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} ≤ ENNReal.ofReal ε1 := hb
  obtain ⟨Γc, c1, c2, c3, c4⟩ := hc
  have mR := T.toR_meas (E := Ed k.1) (n := k.2) p1'
  have mb : Measurable fun q : Dt S (Ed k.1) k.2 × (Sb S (Ed k.1) k.2 × (Fin k.2 → Ed k.1)) => (q.1, toR g g1' p' q.2) := measurable_fst.prodMk (mR.comp measurable_snd)
  have b1' : IsProbabilityMeasure (Γb.map fun q => (q.1, toR g g1' p' q.2)) := Measure.isProbabilityMeasure_map mb.aemeasurable
  have b2' : (Γb.map fun q => (q.1, toR g g1' p' q.2)).map Prod.fst = dl cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) := by rw [Measure.map_map measurable_fst mb]; exact b2
  have b3' : (Γb.map fun q => (q.1, toR g g1' p' q.2)).map Prod.snd = rl (nv π g p') (Ed k.1) k.2 := by
    rw [← T.toR_law cg p0' p1' (Real.sqrt_pos.mpr (div_pos p0' (by exact_mod_cast d1' : (0:ℝ) < k.1))), ← b3, Measure.map_map measurable_snd mb, Measure.map_map mR measurable_snd]; rfl
  have ms : Measurable (Prod.swap : Rf S (Ed k.1) k.2 × Rf S (Ed k.1) k.2 → _) := by fun_prop
  have c1' : IsProbabilityMeasure (Γc.map Prod.swap) := Measure.isProbabilityMeasure_map ms.aemeasurable
  have c2' : (Γc.map Prod.swap).map Prod.fst = rl (nv π g p') (Ed k.1) k.2 := by rw [Measure.map_map measurable_fst ms]; exact c3
  have c3' : (Γc.map Prod.swap).map Prod.snd = rl (nv π h p) (Ed k.1) k.2 := by rw [Measure.map_map measurable_snd ms]; exact c2
  have ne1 : Nonempty (Rf S (Ed k.1) k.2) := by obtain ⟨x⟩ : Nonempty (Rf S (Ed k.1) k.2 × Rf S (Ed k.1) k.2) := nonempty_of_isProbabilityMeasure Γc; exact ⟨x.1⟩
  obtain ⟨Θ1, t1, t2, t3⟩ := glue (a3.trans b2'.symm)
  have mg1 : Measurable fun q : (Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2) × Rf S (Ed k.1) k.2 => (q.1.2, q.2) := by fun_prop
  have t4 : Θ1.map Prod.snd = (Γc.map Prod.swap).map Prod.fst := by rw [c2', ← b3', ← t3, Measure.map_map measurable_snd mg1]; rfl
  obtain ⟨Θ, u1, u2, u3⟩ := glue t4
  have mg2 : Measurable fun q : ((Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2) × Rf S (Ed k.1) k.2) × Rf S (Ed k.1) k.2 => (q.1.2, q.2) := by fun_prop
  have mo : Measurable fun q : ((Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2) × Rf S (Ed k.1) k.2) × Rf S (Ed k.1) k.2 => (q.1.1.1, q.2) := by fun_prop
  have ga : Θ.map (fun q => q.1.1) = Γa := by rw [← t2, ← u2, Measure.map_map measurable_fst measurable_fst]; rfl
  have gb : Θ.map (fun q => (q.1.1.2, q.1.2)) = Γb.map fun q => (q.1, toR g g1' p' q.2) := by rw [← t3, ← u2, Measure.map_map mg1 measurable_fst]; rfl
  refine ⟨Θ.map fun q => (q.1.1.1, q.2), Measure.isProbabilityMeasure_map mo.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mo, ← a2, ← ga, Measure.map_map measurable_fst (by fun_prop)]; rfl
  · rw [Measure.map_map measurable_snd mo, ← c3', ← u3, Measure.map_map measurable_snd mg2]; rfl
  have md := dm_meas ch k.2 (sst (Ed k.1) s) hρ
  have mE : MeasurableSet {q : Dt S (Ed k.1) k.2 × Rf S (Ed k.1) k.2 | ¬ Ng ε q.1.1 (dr (dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} :=
    (Ng_meas ε (by fun_prop) (dr_meas.comp (md.comp measurable_fst)) measurable_snd).compl
  rw [Measure.map_apply mo mE]
  have mga : Measurable fun q : ((Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2) × Rf S (Ed k.1) k.2) × Rf S (Ed k.1) k.2 => q.1.1 := by fun_prop
  have mgb : Measurable fun q : ((Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2) × Rf S (Ed k.1) k.2) × Rf S (Ed k.1) k.2 => (q.1.1.2, q.1.2) := by fun_prop
  have pre {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {f : Z → W} (mf : Measurable f) {ν : Measure W} (hf : μ.map f = ν) (s : Set W) : μ (f ⁻¹' s) ≤ ν s := by
    rw [← hf]; exact Measure.le_map_apply mf.aemeasurable s
  have S1 : Θ {q | ε1 * k.2 < ∑ i, ‖(q.1.1.1.1 i).2 - (q.1.1.2.1 i).2‖ ^ 2} ≤ ENNReal.ofReal ε1 := by
    refine (pre mga ga {q | ε1 * k.2 < ∑ i, ‖(q.1.1 i).2 - (q.2.1 i).2‖ ^ 2}).trans ((a5.mk (fun _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right z3 n0.le; linarith
  have S2 : Θ {q | ¬ ∑ i, dc (q.1.1.1.1 i).1 (q.1.1.2.1 i).1 ≤ ENNReal.ofReal (ε1 * k.2)} ≤ ENNReal.ofReal ε1 := by
    have mc : Measurable fun q : Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2 => ∑ i, dc (q.1.1 i).1 (q.2.1 i).1 := Finset.measurable_fun_sum _ fun i _ => dc_meas.comp (by fun_prop : Measurable fun q : Dt S (Ed k.1) k.2 × Dt S (Ed k.1) k.2 => ((q.1.1 i).1, (q.2.1 i).1))
    refine (pre mga ga {q | ¬ ∑ i, dc (q.1.1 i).1 (q.2.1 i).1 ≤ ENNReal.ofReal (ε1 * k.2)}).trans (mk_lint mc (by positivity) (a6.trans (ENNReal.ofReal_le_ofReal ?_)))
    have := mul_le_mul_of_nonneg_right z3 n0.le; linarith
  have S3 : Θ {q | τ < ‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.1 - dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.2‖ ^ 2} ≤ ENNReal.ofReal ε1 := by
    refine (pre mga ga {q | τ < ‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1 - dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.2‖ ^ 2}).trans ((a4.mk (fun _ => sq_nonneg _) τ0).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ τ0]
    have : e ≤ τ * ε1 / 32 := min_le_left _ _
    linarith
  have S4 : Θ {q | p / 2 < |‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.1‖ ^ 2 - p|} ≤ ENNReal.ofReal ε1 := by
    have m : Mb (dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)) (fun ω => |‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω‖ ^ 2 - p|) e :=
      Mb.mono (G := fun ω => dv (dp ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω) p) ⟨ov_int ch _ _ hρ, hov⟩ (((md.norm.pow_const 2).sub_const p).abs).aestronglyMeasurable (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall fun ω => (dp_sph ch _ _ hρ ω).ball.mn_dv p)
    have := dl_prob ch k.2 (sst (Ed k.1) s) hρ
    have gd : Θ.map (fun q => q.1.1.1) = dl ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) := by rw [← a2, ← ga, Measure.map_map measurable_fst mga]; rfl
    refine (pre (by fun_prop) gd {ω | p / 2 < |‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ω‖ ^ 2 - p|}).trans ((m.mk (fun _ => abs_nonneg _) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by positivity)]
    have : e ≤ p / 2 * ε1 := min_le_right _ _
    linarith
  have S5 : Θ {q | ¬ Ng ε1 q.1.1.2.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.2)) q.1.2} ≤ ENNReal.ofReal ε1 := by
    have md' := dm_meas cg k.2 (sst (Ed k.1) s) hρ
    have mE' : MeasurableSet {q : Dt S (Ed k.1) k.2 × Rf S (Ed k.1) k.2 | ¬ Ng ε1 q.1.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} :=
      (Ng_meas ε1 (by fun_prop) (dr_meas.comp (md'.comp measurable_fst)) measurable_snd).compl
    refine (pre mgb gb {q | ¬ Ng ε1 q.1.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2}).trans ?_
    rw [Measure.map_apply mb mE']
    have sub : (fun q : Dt S (Ed k.1) k.2 × (Sb S (Ed k.1) k.2 × (Fin k.2 → Ed k.1)) => (q.1, toR g g1' p' q.2)) ⁻¹' {q | ¬ Ng ε1 q.1.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} ⊆
        {q | ¬ Nr g g1' p' ε1 q.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1)) q.2} := by
      intro q hq hN
      refine hq ⟨?_, hN.axis, hN.marks⟩
      simp only [Smo.toR_X0 p0']
      exact hN.rows
    exact (measure_mono sub).trans b4
  have S6 : Θ {q | ¬ Rr ε1 q.2 q.1.2} ≤ ENNReal.ofReal ε1 := by
    have mE' : MeasurableSet {q : Rf S (Ed k.1) k.2 × Rf S (Ed k.1) k.2 | ¬ Rr ε1 q.2 q.1} := (ms (Rr_meas ε1)).compl
    refine (pre mg2 u3 {q | ¬ Rr ε1 q.2 q.1}).trans ?_
    rw [Measure.map_apply ms mE']
    exact c4
  refine (measure_mono (t := {q | ε1 * k.2 < ∑ i, ‖(q.1.1.1.1 i).2 - (q.1.1.2.1 i).2‖ ^ 2} ∪ {q | ¬ ∑ i, dc (q.1.1.1.1 i).1 (q.1.1.2.1 i).1 ≤ ENNReal.ofReal (ε1 * k.2)} ∪
    {q | τ < ‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.1 - dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.2‖ ^ 2} ∪ {q | p / 2 < |‖dm ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.1‖ ^ 2 - p|} ∪
    {q | ¬ Ng ε1 q.1.1.2.1 (dr (dm cg (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) q.1.1.2)) q.1.2} ∪ {q | ¬ Rr ε1 q.2 q.1.2}) ?_).trans ?_
  · intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hc
    obtain ⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩ := hc
    refine hq ?_
    refine ng_chain hp e10.le x1 x2 x3 x4 x5 x6 ?_ ?_ e10.le
    · linarith
    · have : 16 * τ / p = ε / 2 := by rw [hτ]; field_simp; ring
      rw [this]; linarith
  · have E := ENNReal.ofReal_add (p := 5 * ε1) (q := ε1) (by positivity) e10.le
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add S1 S2)) S3)) S4)) S5)) S6).trans ?_)
    rw [← ENNReal.ofReal_add e10.le e10.le, ← ENNReal.ofReal_add (by positivity) e10.le, ← ENNReal.ofReal_add (by positivity) e10.le, ← ENNReal.ofReal_add (by positivity) e10.le, ← ENNReal.ofReal_add (by positivity) e10.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
end Full
