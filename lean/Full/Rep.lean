import Full.Axl
/-! **Gaussian replacement and prediction** for `p > 0`, without side observation. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ}

open Classical in
/-- The direction, reversed for a symmetric channel if it has negative product with the axis. -/
def og (π : Measure S) (h : S → ℝ → ℝ) (e v : Ed d) : Ed d := if Sy π h ∧ ⟪e, v⟫ < 0 then -v else v

theorem og_or (e v : Ed d) : og π h e v = v ∨ og π h e v = -v := by
  unfold og; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
theorem og_inner (hS : Sy π h) (e v : Ed d) : ⟪e, og π h e v⟫ = |⟪e, v⟫| := by
  unfold og
  by_cases hc : ⟪e, v⟫ < 0
  · rw [if_pos ⟨hS, hc⟩, inner_neg_right, abs_of_neg hc]
  · rw [if_neg fun hh => hc hh.2, abs_of_nonneg (not_lt.mp hc)]
theorem og_asym (hS : ¬ Sy π h) (e v : Ed d) : og π h e v = v := by unfold og; rw [if_neg fun hh => hS hh.1]

theorem sga_abs (ch : Chan π h) (t : ℝ≥0) (b0 : Ed d) (x : Dt S (Ed d) n × Ed d) : |sga ch d n t b0 x| = 1 := by
  unfold sga; split_ifs <;> simp

/-- The good events. -/
structure Gb (ch : Chan π h) (p ε : ℝ) (q : Ed d × Dt S (Ed d) n) : Prop where
  one : ‖ax ch d n q.2‖ = 1
  mom : fr p (dp ch (sphU (Ed d)) n 0 q.2) (ax ch d n q.2) ≤ ε
  al : |⟪ax ch d n q.2, og π h (ax ch d n q.2) q.1⟫ - √p| ≤ ε

theorem Ga.gb {ch : Chan π h} {t : ℝ≥0} {b0 : Ed d} {ε1 ε2 : ℝ} {x : Dt S (Ed d) n × Ed d} (H : Ga ch p t b0 ε1 x) {v : Ed d} (hv : ‖v‖ = 1) (H2 : |⟪v, es ch d n t x.1⟫ - √p| ≤ ε2) (h1 : ε1 ≤ ε) (h2 : √ε1 + ε2 ≤ ε) : Gb ch p ε (v, nz x) := by
  refine ⟨H.one, H.mom.trans h1, ?_⟩
  simp only
  set a := ax ch d n (nz x)
  set s := sga ch d n t b0 x with hs
  have s1 : |s| = 1 := sga_abs ch t b0 x
  have k1 : |⟪a, v⟫ - s * √p| ≤ √ε1 + ε2 := by
    have e : ⟪a, v⟫ - s * √p = ⟪a - s • es ch d n t x.1, v⟫ + s * (⟪v, es ch d n t x.1⟫ - √p) := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm v (es ch d n t x.1)]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hv, mul_one]; exact Real.le_sqrt_of_sq_le H.near
    · rw [abs_mul, s1, one_mul]; exact H2
  refine le_trans ?_ h2
  by_cases hS : Sy π h
  · rw [og_inner hS]
    have e : √p = |s * √p| := by rw [abs_mul, s1, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [e]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans k1
  · have : s = 1 := by rw [hs, sga, if_neg hS]
    rw [this, one_mul] at k1
    rw [og_asym hS]; exact k1

theorem Ng.mv {ε1 : ℝ} {D : Fin n → S × Ed d} {e e' : Ed d} {q : Rf S (Ed d) n} (H : Ng ε1 D e q) (h : ‖e' - e‖ ^ 2 ≤ ε1) (h0 : 0 ≤ ε1) (h4 : 4 * ε1 ≤ ε) : Ng ε D e' q := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨H.rows.trans (mul_le_mul_of_nonneg_right (by linarith) n0), ?_, ?_⟩
  · have e1 : e' - q.1 = (e' - e) + (e - q.1) := by abel
    have a := norm_add_le (e' - e) (e - q.1)
    rw [← e1] at a
    have b := pow_le_pow_left₀ (norm_nonneg _) a 2
    have := H.axis
    nlinarith [sq_nonneg (‖e' - e‖ - ‖e - q.1‖)]
  · obtain ⟨N, a, b⟩ := H.marks
    exact ⟨N, a, b.trans (mul_le_mul_of_nonneg_right (by linarith) n0)⟩

open Classical in
/-- Transfer of a coupling with side observation to the data without it. -/
theorem rm_cpl [Nontrivial (Ed d)] [MeasurableEq S] (ch : Chan π h) (p1 : p < 1) (p0 : 0 ≤ p) {t : ℝ≥0} {b0 : Ed d} (hb : b0 ≠ 0) {ε1 : ℝ} (e0 : 0 ≤ ε1) (h4 : 4 * ε1 ≤ ε)
    {Γ : Measure (Dt S (Ed d) n × Rf S (Ed d) n)} [IsProbabilityMeasure Γ] (g1 : Γ.map Prod.fst = dl ch (sphU (Ed d)) n t) (g2 : Γ.map Prod.snd = rl (nv π h p) (Ed d) n)
    (g3 : Γ {q | ¬ Ng ε1 q.1.1 (es ch d n t q.1) q.2} ≤ ENNReal.ofReal ε1) (g4 : ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε1 x} ≤ ENNReal.ofReal ε1) :
    ∃ Θ : Measure (Dt S (Ed d) n × Rf S (Ed d) n), IsProbabilityMeasure Θ ∧ Θ.map Prod.fst = dl ch (sphU (Ed d)) n 0 ∧ Θ.map Prod.snd = rl (nv π h p) (Ed d) n ∧
      Θ {q | ¬ Ng ε q.1.1 (ax ch d n q.1) q.2} ≤ ENNReal.ofReal ε := by
  have := ch.prob
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := nv_prob ch p0 p1.le
  have ma : Measurable fun x : (Dt S (Ed d) n × Rf S (Ed d) n) × Ed d => (x.1.1, x.2) := by fun_prop
  have la : (Γ.prod (stdGaussian (Ed d))).map (fun x => (x.1.1, x.2)) = (dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d)) := by
    have := Measure.map_prod_map Γ (stdGaussian (Ed d)) (f := Prod.fst) (g := id) measurable_fst measurable_id
    rw [Measure.map_id, g1] at this
    exact this.symm
  -- the reference with its orientation
  obtain ⟨T, mT, lT, hT⟩ : ∃ T : (Dt S (Ed d) n × Rf S (Ed d) n) × Ed d → Rf S (Ed d) n, Measurable T ∧ (Γ.prod (stdGaussian (Ed d))).map T = rl (nv π h p) (Ed d) n ∧
      ∀ x, (sga ch d n t b0 (x.1.1, x.2) = 1 ∧ T x = x.1.2) ∨ (sga ch d n t b0 (x.1.1, x.2) = -1 ∧ T x = fl x.1.2) := by
    by_cases hS : Sy π h
    · obtain ⟨a, b⟩ := fair (μ := Γ) (b := fun q => bv ch d n t b0 q.1) ((bv_meas ch t b0).comp measurable_fst) (fun q => bv_ne ch t hb q.1) measurable_snd g2 (rl_fl (nv_sym ch hS p1))
      refine ⟨_, a, b, fun x => ?_⟩
      unfold sga; rw [if_pos hS]
      simp only
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨fun x => x.1.2, by fun_prop, ?_, fun x => Or.inl ⟨by rw [sga, if_neg hS], rfl⟩⟩
      have e : (Γ.prod (stdGaussian (Ed d))).map Prod.fst = Γ := by rw [Measure.map_fst_prod]; simp
      rw [← g2, ← e, Measure.map_map measurable_snd measurable_fst, e]; rfl
  have mz : Measurable fun x : (Dt S (Ed d) n × Rf S (Ed d) n) × Ed d => nz (x.1.1, x.2) := nz_meas.comp ma
  have mΦ : Measurable fun x : (Dt S (Ed d) n × Rf S (Ed d) n) × Ed d => (nz (x.1.1, x.2), T x) := mz.prodMk mT
  refine ⟨(Γ.prod (stdGaussian (Ed d))).map fun x => (nz (x.1.1, x.2), T x), Measure.isProbabilityMeasure_map mΦ.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mΦ, ← rem_dl ch hρ n t, ← la, Measure.map_map nz_meas ma]; rfl
  · rw [Measure.map_map measurable_snd mΦ]; exact lT
  have mE : MeasurableSet {q : Dt S (Ed d) n × Rf S (Ed d) n | ¬ Ng ε q.1.1 (ax ch d n q.1) q.2} :=
    (Ng_meas ε (by fun_prop) ((ax_meas ch).comp measurable_fst) measurable_snd).compl
  rw [Measure.map_apply mΦ mE]
  have E1 : (Γ.prod (stdGaussian (Ed d))) {x | ¬ Ng ε1 x.1.1.1 (es ch d n t x.1.1) x.1.2} ≤ ENNReal.ofReal ε1 := by
    have e : (Γ.prod (stdGaussian (Ed d))).map Prod.fst = Γ := by rw [Measure.map_fst_prod]; simp
    refine (Measure.le_map_apply measurable_fst.aemeasurable {q : Dt S (Ed d) n × Rf S (Ed d) n | ¬ Ng ε1 q.1.1 (es ch d n t q.1) q.2}).trans ?_
    rw [e]; exact g3
  have E2 : (Γ.prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε1 (x.1.1, x.2)} ≤ ENNReal.ofReal ε1 := by
    refine (Measure.le_map_apply ma.aemeasurable {x | ¬ Ga ch p t b0 ε1 x}).trans ?_
    rw [la]; exact g4
  refine (measure_mono (t := {x | ¬ Ng ε1 x.1.1.1 (es ch d n t x.1.1) x.1.2} ∪ {x | ¬ Ga ch p t b0 ε1 (x.1.1, x.2)}) ?_).trans ((measure_union_le _ _).trans ((add_le_add E1 E2).trans ?_))
  · intro x hx
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    obtain ⟨c1, c2⟩ := hc
    refine hx ?_
    change Ng ε x.1.1.1 (ax ch d n (nz (x.1.1, x.2))) (T x)
    have nr := c2.near
    rcases hT x with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s1, one_smul] at nr
      rw [s2]; exact c1.mv nr e0 h4
    · rw [s1, neg_one_smul] at nr
      rw [s2]; exact c1.flip.mv nr e0 h4
  · rw [← ENNReal.ofReal_add e0 e0]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem fr_meas [Nontrivial (Ed d)] (ch : Chan π h) : Measurable fun ω : Dt S (Ed d) n => fr p (dp ch (sphU (Ed d)) n 0 ω) (ax ch d n ω) := by
  have hρ := sphU_sph (E := Ed d)
  have ma := ax_meas (d := d) (n := n) ch
  unfold fr
  refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
  have a : Measurable fun ω : Dt S (Ed d) n => mo (dp ch (sphU (Ed d)) n 0 ω) i j := pe_meas ch hρ (f := fun v => v i * v j) (by fun_prop)
  have b (i : Fin d) : Measurable fun ω : Dt S (Ed d) n => ax ch d n ω i := (by fun_prop : Measurable fun x : Ed d => x i).comp ma
  exact ((a.sub (((b i).mul (b j)).const_mul p)).pow_const 2)

/-- Transfer of the good events. -/
theorem rm_gb [Nontrivial (Ed d)] (ch : Chan π h) {t : ℝ≥0} {b0 : Ed d} {ε1 ε2 : ℝ} (e0 : 0 ≤ ε1) (e0' : 0 ≤ ε2) (h1 : ε1 + ε2 ≤ ε) (h2 : √ε1 + ε2 ≤ ε)
    (g3 : jd ch (sphU (Ed d)) n t {q | ε2 < |⟪q.1, es ch d n t q.2⟫ - √p|} ≤ ENNReal.ofReal ε2) (g4 : ((dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {x | ¬ Ga ch p t b0 ε1 x} ≤ ENNReal.ofReal ε1) :
    ∃ G : Set (Ed d × Dt S (Ed d) n), MeasurableSet G ∧ (∀ q ∈ Gᶜ, Gb ch p ε q) ∧ jd ch (sphU (Ed d)) n 0 G ≤ ENNReal.ofReal ε := by
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := jd_prob ch hρ n t
  have := kp_mk ch hρ n 0
  have ma := ax_meas (d := d) (n := n) ch
  have mo' : Measurable fun q : Ed d × Dt S (Ed d) n => fr p (dp ch (sphU (Ed d)) n 0 q.2) (ax ch d n q.2) := (fr_meas ch).comp measurable_snd
  have mi : Measurable fun q : Ed d × Dt S (Ed d) n => ⟪ax ch d n q.2, q.1⟫ := (ma.comp measurable_snd).inner measurable_fst
  have mg : Measurable fun q : Ed d × Dt S (Ed d) n => |⟪ax ch d n q.2, og π h (ax ch d n q.2) q.1⟫ - √p| := by
    refine Measurable.abs (Measurable.sub_const ?_ _)
    by_cases hS : Sy π h
    · simp_rw [og_inner hS]; exact mi.abs
    · simp_rw [og_asym hS]; exact mi
  have m1 : Measurable fun q : Ed d × Dt S (Ed d) n => ‖ax ch d n q.2‖ := (ma.comp measurable_snd).norm
  have mG : MeasurableSet {q : Ed d × Dt S (Ed d) n | ¬ Gb ch p ε q} := by
    have e : {q : Ed d × Dt S (Ed d) n | Gb ch p ε q} = ({q | ‖ax ch d n q.2‖ = 1} ∩ {q | fr p (dp ch (sphU (Ed d)) n 0 q.2) (ax ch d n q.2) ≤ ε}) ∩ {q | |⟪ax ch d n q.2, og π h (ax ch d n q.2) q.1⟫ - √p| ≤ ε} := by
      ext q; exact ⟨fun H => ⟨⟨H.one, H.mom⟩, H.al⟩, fun H => ⟨H.1.1, H.1.2, H.2⟩⟩
    have : MeasurableSet {q : Ed d × Dt S (Ed d) n | Gb ch p ε q} := by
      rw [e]; exact ((measurableSet_eq_fun m1 measurable_const).inter (measurableSet_le mo' measurable_const)).inter (measurableSet_le mg measurable_const)
    exact this.compl
  refine ⟨_, mG, fun q hq => not_not.mp hq, ?_⟩
  have m5 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ed d => (q.1.1, nz (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) (nz_meas.comp (by fun_prop))
  rw [← rem_jl ch hρ n t, Measure.map_apply m5 mG]
  have E0 : ((jd ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {q | ¬ ‖q.1.1‖ = 1} = 0 :=
    ae_iff.mp (Measure.quasiMeasurePreserving_fst.ae (jd_nm ch hρ n t))
  have E1 : ((jd ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {q | ε2 < |⟪q.1.1, es ch d n t q.1.2⟫ - √p|} ≤ ENNReal.ofReal ε2 := by
    have e : ((jd ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))).map Prod.fst = jd ch (sphU (Ed d)) n t := by rw [Measure.map_fst_prod]; simp
    refine (Measure.le_map_apply measurable_fst.aemeasurable {q : Ed d × Dt S (Ed d) n | ε2 < |⟪q.1, es ch d n t q.2⟫ - √p|}).trans ?_
    rw [e]; exact g3
  have E2 : ((jd ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))) {q | ¬ Ga ch p t b0 ε1 (q.1.2, q.2)} ≤ ENNReal.ofReal ε1 := by
    have mb : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ed d => (q.1.2, q.2) := by fun_prop
    have la : ((jd ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d))).map (fun q => (q.1.2, q.2)) = (dl ch (sphU (Ed d)) n t).prod (stdGaussian (Ed d)) := by
      have := Measure.map_prod_map (jd ch (sphU (Ed d)) n t) (stdGaussian (Ed d)) (f := Prod.snd) (g := id) measurable_snd measurable_id
      rw [Measure.map_id, jd_snd ch hρ n t] at this
      exact this.symm
    refine (Measure.le_map_apply mb.aemeasurable {x | ¬ Ga ch p t b0 ε1 x}).trans ?_
    rw [la]; exact g4
  refine (measure_mono (t := ({q | ¬ Ga ch p t b0 ε1 (q.1.2, q.2)} ∪ {q | ε2 < |⟪q.1.1, es ch d n t q.1.2⟫ - √p|}) ∪ {q | ¬ ‖q.1.1‖ = 1}) ?_).trans ?_
  · intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hc
    exact hq (hc.1.1.gb hc.2 hc.1.2 (by linarith) h2)
  · refine (measure_union_le _ _).trans ?_
    rw [E0, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add E2 E1).trans ?_)
    rw [← ENNReal.ofReal_add e0 e0']; exact ENNReal.ofReal_le_ofReal h1

/-- The part of a unit vector off the axis has a small product with the direction. -/
theorem off_bd {σ : Measure (Ed d)} (hs : Sph σ) {e w : Ed d} {ε1 : ℝ} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (h : fr p σ e ≤ ε1) : ∫⁻ v, ENNReal.ofReal (⟪v, w - ⟪w, e⟫ • e⟫ ^ 2) ∂σ ≤ ENNReal.ofReal √ε1 := by
  have := hs.prob
  set r := w - ⟪w, e⟫ • e with er
  have o : ⟪r, e⟫ = 0 := by rw [er, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have nn : ‖r‖ ^ 2 ≤ 1 := by
    have : ‖r‖ ^ 2 = 1 - ⟪w, e⟫ ^ 2 := by
      rw [er, norm_sub_sq_real, hw, real_inner_smul_right, norm_smul, mul_pow, he, Real.norm_eq_abs, sq_abs]; ring
    rw [this]; linarith [sq_nonneg ⟪w, e⟫]
  have a := (abs_le.mp (fr_quad hs p e r)).2
  rw [o] at a
  have i : Integrable (fun v : Ed d => ⟪v, r⟫ ^ 2) σ := Integrable.of_bound (by fun_prop) (‖r‖ ^ 2) (hs.nm.mono fun v hv => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul])) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a2 : √(fr p σ e) * ‖r‖ ^ 2 ≤ √ε1 * 1 := mul_le_mul (Real.sqrt_le_sqrt h) nn (sq_nonneg _) (Real.sqrt_nonneg _)
  linarith

theorem off_mb {ρ : Measure (Ed d)} (ch : Chan π h) (hρ : Sph ρ) {Ξ : Type} [MeasurableSpace Ξ] {κ : Measure Ξ} [IsProbabilityMeasure κ] {r : Dt S (Ed d) n × Ξ → Ed d} (mr : Measurable r) {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ ω ξ, ∫⁻ v, ENNReal.ofReal (⟪v, r (ω, ξ)⟫ ^ 2) ∂(dp ch ρ n 0 ω) ≤ ENNReal.ofReal C) : Mb ((jd ch ρ n 0).prod κ) (fun q => ⟪q.1.1, r (q.1.2, q.2)⟫ ^ 2) C := by
  have := jd_prob ch hρ n 0
  have := dl_prob ch n 0 hρ
  have mF : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => ⟪q.1.1, r (q.1.2, q.2)⟫ ^ 2 := by
    have m0 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => (q.1.2, q.2) := by fun_prop
    have m1 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => r (q.1.2, q.2) := mr.comp m0
    have m3 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => q.1.1 := by fun_prop
    have m2 : Measurable fun q : (Ed d × Dt S (Ed d) n) × Ξ => ⟪q.1.1, r (q.1.2, q.2)⟫ := m3.inner m1
    exact m2.pow_const 2
  refine Mb.of_lint mF (fun _ => sq_nonneg _) hC ?_
  rw [lintegral_prod_symm _ mF.ennreal_ofReal.aemeasurable]
  have b (ξ : Ξ) : ∫⁻ q, ENNReal.ofReal (⟪q.1, r (q.2, ξ)⟫ ^ 2) ∂(jd ch ρ n 0) ≤ ENNReal.ofReal C := by
    have mq : Measurable fun q : Ed d × Dt S (Ed d) n => ENNReal.ofReal (⟪q.1, r (q.2, ξ)⟫ ^ 2) := by
      have m1 : Measurable fun q : Ed d × Dt S (Ed d) n => r (q.2, ξ) := mr.comp (measurable_snd.prodMk measurable_const)
      have m2 : Measurable fun q : Ed d × Dt S (Ed d) n => ⟪q.1, r (q.2, ξ)⟫ := measurable_fst.inner m1
      exact (m2.pow_const 2).ennreal_ofReal
    rw [jd_po ch hρ n 0 mq]
    exact (lintegral_mono fun ω => H ω ξ).trans (by simp)
  exact (lintegral_mono b).trans (by simp)

/-- **Prediction by data-based directions.** -/
theorem pred [Nontrivial (Ed d)] (ch : Chan π h) {ε1 : ℝ} (e0 : 0 < ε1) (hε : 0 < ε) (h1 : 2 * ε1 ≤ ε) (h2 : ε1 + 4 * √ε1 / ε ^ 2 ≤ ε) {G : Set (Ed d × Dt S (Ed d) n)} (mG : MeasurableSet G) (hG : ∀ q ∈ Gᶜ, Gb ch p ε1 q)
    (g : jd ch (sphU (Ed d)) n 0 G ≤ ENNReal.ofReal ε1) {Ξ : Type} [MeasurableSpace Ξ] {κ : Measure Ξ} [IsProbabilityMeasure κ] {w : Dt S (Ed d) n × Ξ → Ed d} (mw : Measurable w) (hw : ∀ x, ‖w x‖ = 1) :
    ((jd ch (sphU (Ed d)) n 0).prod κ) {q | ε < |⟪w (q.1.2, q.2), og π h (ax ch d n q.1.2) q.1.1⟫ - √p * ⟪w (q.1.2, q.2), ax ch d n q.1.2⟫|} ≤ ENNReal.ofReal ε := by
  classical
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := jd_prob ch hρ n 0
  have := dl_prob ch n 0 hρ
  have ma := ax_meas (d := d) (n := n) ch
  -- the part of the rule off the axis, on the good event
  have mR : Measurable fun x : Dt S (Ed d) n × Ξ => w x - ⟪w x, ax ch d n x.1⟫ • ax ch d n x.1 := by
    have mb : Measurable fun x : Dt S (Ed d) n × Ξ => ax ch d n x.1 := ma.comp measurable_fst
    have mi : Measurable fun x : Dt S (Ed d) n × Ξ => ⟪w x, ax ch d n x.1⟫ := mw.inner mb
    exact mw.sub (mi.smul mb)
  have mo' := fr_meas (d := d) (n := n) (p := p) ch
  set B : Set (Dt S (Ed d) n) := {ω | ‖ax ch d n ω‖ = 1} ∩ {ω | fr p (dp ch (sphU (Ed d)) n 0 ω) (ax ch d n ω) ≤ ε1} with hB
  have mB : MeasurableSet B := (measurableSet_eq_fun ma.norm measurable_const).inter (measurableSet_le mo' measurable_const)
  set r : Dt S (Ed d) n × Ξ → Ed d := fun x => if x.1 ∈ B then w x - ⟪w x, ax ch d n x.1⟫ • ax ch d n x.1 else 0 with hr
  have mr : Measurable r := Measurable.ite (measurable_fst mB) mR measurable_const
  have M := off_mb (κ := κ) ch hρ (n := n) mr (Real.sqrt_nonneg ε1) fun ω ξ => by
    by_cases hω : ω ∈ B
    · have er : r (ω, ξ) = w (ω, ξ) - ⟪w (ω, ξ), ax ch d n ω⟫ • ax ch d n ω := if_pos hω
      rw [er]; exact off_bd (dp_sph ch n 0 hρ ω) hω.1 (hw _) hω.2
    · have er : r (ω, ξ) = 0 := if_neg hω
      simp [er]
  have E1 := M.mk (fun _ => sq_nonneg _) (show 0 < (ε / 2) ^ 2 by positivity)
  have E2 : ((jd ch (sphU (Ed d)) n 0).prod κ) (Prod.fst ⁻¹' G) ≤ ENNReal.ofReal ε1 := by
    have e : ((jd ch (sphU (Ed d)) n 0).prod κ).map Prod.fst = jd ch (sphU (Ed d)) n 0 := by rw [Measure.map_fst_prod]; simp
    rw [← Measure.map_apply measurable_fst mG, e]; exact g
  refine (measure_mono (t := (Prod.fst ⁻¹' G) ∪ {q | (ε / 2) ^ 2 < ⟪q.1.1, r (q.1.2, q.2)⟫ ^ 2}) ?_).trans ((measure_union_le _ _).trans ((add_le_add E2 E1).trans ?_))
  · intro q hq
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨o1, o2, o3⟩ := hG q.1 c1
    refine not_lt.mpr ?_ (show ε < |⟪w (q.1.2, q.2), og π h (ax ch d n q.1.2) q.1.1⟫ - √p * ⟪w (q.1.2, q.2), ax ch d n q.1.2⟫| from hq)
    have er : r (q.1.2, q.2) = w (q.1.2, q.2) - ⟪w (q.1.2, q.2), ax ch d n q.1.2⟫ • ax ch d n q.1.2 := if_pos ⟨o1, o2⟩
    set a := ax ch d n q.1.2
    set W := w (q.1.2, q.2) with hW
    have w1 : |⟪W, a⟫| ≤ 1 := inner_le_one (hw _).le o1.le
    have c3 : |⟪q.1.1, r (q.1.2, q.2)⟫| ≤ ε / 2 := abs_le_of_sq_le_sq c2 (by positivity)
    have c4 : |⟪r (q.1.2, q.2), og π h a q.1.1⟫| = |⟪q.1.1, r (q.1.2, q.2)⟫| := by
      rcases og_or (π := π) (h := h) a q.1.1 with e | e
      · rw [e, real_inner_comm]
      · rw [e, inner_neg_right, abs_neg, real_inner_comm]
    have e : ⟪W, og π h a q.1.1⟫ - √p * ⟪W, a⟫ = ⟪W, a⟫ * (⟪a, og π h a q.1.1⟫ - √p) + ⟪r (q.1.2, q.2), og π h a q.1.1⟫ := by
      rw [er, inner_sub_left, real_inner_smul_left]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, c4]
    have := mul_le_mul w1 o3 (abs_nonneg _) zero_le_one
    linarith
  · rw [← ENNReal.ofReal_add e0.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h2)
    field_simp; ring

/-- **Gaussian replacement and prediction, `p > 0`.** -/
theorem rep_pos [MeasurableEq S] [StandardBorelSpace S] (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (∃ Γ : Measure (Dt S (Ed k.1) k.2 × Rf S (Ed k.1) k.2), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl ch (sphU (Ed k.1)) k.2 0 ∧ Γ.map Prod.snd = rl (nv π h p) (Ed k.1) k.2 ∧
      Γ {q | ¬ Ng ε q.1.1 (ax ch k.1 k.2 q.1) q.2} ≤ ENNReal.ofReal ε) ∧
    (∃ G : Set (Ed k.1 × Dt S (Ed k.1) k.2), MeasurableSet G ∧ (∀ q ∈ Gᶜ, Gb ch p ε q) ∧ jd ch (sphU (Ed k.1)) k.2 0 G ≤ ENNReal.ofReal ε) ∧
    ∀ (Ξ : Type) [MeasurableSpace Ξ] (κ : Measure Ξ) [IsProbabilityMeasure κ] (w : Dt S (Ed k.1) k.2 × Ξ → Ed k.1), Measurable w → (∀ x, ‖w x‖ = 1) →
      ((jd ch (sphU (Ed k.1)) k.2 0).prod κ) {q | ε < |⟪w (q.1.2, q.2), og π h (ax ch k.1 k.2 q.1.2) q.1.1⟫ - √p * ⟪w (q.1.2, q.2), ax ch k.1 k.2 q.1.2⟫|} ≤ ENNReal.ofReal ε := by
  -- constants
  obtain ⟨δ, δ0, δ1, δ2, δ3⟩ : ∃ δ > 0, δ ≤ 1 ∧ 2 * δ ≤ ε ∧ δ + 4 * √δ / ε ^ 2 ≤ ε := by
    set a := min 1 (min (ε / 2) ((ε ^ 3 / 8) ^ 2)) with ha
    have a0 : 0 < a := by positivity
    have a2 : a ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have a3 : a ≤ (ε ^ 3 / 8) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨a, a0, min_le_left _ _, by linarith, ?_⟩
    have a4 : √a ≤ ε ^ 3 / 8 := Real.sqrt_le_iff.mpr ⟨by positivity, a3⟩
    have a5 : 4 * √a / ε ^ 2 ≤ ε / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [show ε / 2 * ε ^ 2 = 4 * (ε ^ 3 / 8) by ring]
    linarith
  have r0 : 0 < (δ / 2) ^ 2 := by positivity
  have r1 : √((δ / 2) ^ 2) = δ / 2 := Real.sqrt_sq (by positivity)
  have r2 : 4 * (δ / 2) ^ 2 ≤ δ := by nlinarith
  obtain ⟨s, ⟨H1, H2⟩, H3⟩ := (((gen_cpl ch hl hu hp r0).and (ga_lim ch hl hu hp r0)).and (al_lim ch hl hu hp (show 0 < δ / 2 by positivity))).exists
  filter_upwards [H1, H2, H3, (Rg.dim hl).eventually_ge_atTop 1] with k h1 h2 h3 d1
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  obtain ⟨b0, hb⟩ := exists_ne (0 : Ed k.1)
  obtain ⟨Γ, g0, g1, g2, g3⟩ := h1
  obtain ⟨G, mG, hG, gG⟩ := rm_gb (ε := δ) ch r0.le (by positivity : 0 ≤ δ / 2) (by linarith) (by rw [r1]; linarith) h3 (h2 b0 hb)
  refine ⟨rm_cpl ch hu.mem.2 hp.le hb r0.le (by linarith) g1 g2 g3 (h2 b0 hb), ⟨G, mG, fun q hq => ?_, gG.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩, fun Ξ _ κ _ w mw hw => pred ch δ0 hε δ2 δ3 mG hG gG mw hw⟩
  obtain ⟨a, b, c⟩ := hG q hq
  exact ⟨a, b.trans (by linarith), c.trans (by linarith)⟩
end Full
