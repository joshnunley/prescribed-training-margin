import Full.Cm
/-! **Theorem 1 of the paper**, for finitely many marks and in the paper's own terms. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ}

/-- Every conditional law of the scalar is symmetric. -/
def Symm (h : S → ℝ → ℝ) : Prop :=
  ∀ m, (g1.withDensity fun x => ENNReal.ofReal (h m x)).map (fun x => -x) = g1.withDensity fun x => ENNReal.ofReal (h m x)

/-- Likelihood of a direction: `∏ h_{M_i}(⟪X_i, v⟫)`. -/
def lik (h : S → ℝ → ℝ) (x : Fin n → S × Ed d) (v : Ed d) : ℝ := ∏ i, h (x i).1 ⟪(x i).2, v⟫

/-- **The posterior law of the direction**, the uniform law reweighted by the likelihood (the uniform law itself if the averaged likelihood is not positive). -/
def post (h : S → ℝ → ℝ) (d n : ℕ) (x : Fin n → S × Ed d) : Measure (Ed d) :=
  if 0 < ∫ v, lik h x v ∂(sphU (Ed d)) then (sphU (Ed d)).withDensity fun v => ENNReal.ofReal ((∫ v, lik h x v ∂(sphU (Ed d)))⁻¹ * lik h x v) else sphU (Ed d)

open Classical in
/-- **The fitted axis `e`.** It is the normalized posterior mean unless every conditional law of the scalar is symmetric. In the symmetric case it is uniform on the unit sphere of the top
eigenspace of the posterior second moment. The vector `g` is standard Gaussian and independent of the data. Its normalized projection on the eigenspace gives the uniform law, and its
own direction is used if the posterior mean is zero. -/
def fitAxis (h : S → ℝ → ℝ) (d n : ℕ) (x : Fin n → S × Ed d) (g : Ed d) : Ed d :=
  if Symm h then dr (Pt (Am (post h d n x)) g) else if ∫ v, v ∂(post h d n x) = 0 then dr g else dr (∫ v, v ∂(post h d n x))

open Classical in
/-- The direction as used for evaluation: in the symmetric case it is replaced by its negative if its product with the axis is negative. -/
def orient (h : S → ℝ → ℝ) (e v : Ed d) : Ed d := if Symm h ∧ ⟪e, v⟫ < 0 then -v else v

/-- Rows of the reference matrix `z eᵀ + P_f^⊥ W P_e^⊥`. -/
def refRow (e : Ed d) (z f : Fin n → ℝ) (W : Fin n → Ed d) (i : Fin n) : Ed d :=
  z i • e + ((W i - ⟪W i, e⟫ • e) - (f i / ∑ j, f j ^ 2) • ∑ j, f j • (W j - ⟪W j, e⟫ • e))

/-- **Law of the reference variables**: a uniform unit vector `e₀`, independent triples `(M_i⁰, z_i, f_i)` with the law of `(M, ζ, F)` and a Gaussian matrix `W`. -/
def refLaw (π : Measure S) (h : S → ℝ → ℝ) (p : ℝ) (d n : ℕ) : Measure (Ed d × (Fin n → S × ℝ × ℝ) × (Fin n → Ed d)) :=
  (sphU (Ed d)).prod ((Measure.pi fun _ : Fin n => trip π h p).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d)))

open Classical in
/-- `‖X - X₀‖_F / √n + ‖e - e₀‖ + #{i | M_i ≠ M_i⁰} / n`. -/
def gap (D : Fin n → S × Ed d) (e : Ed d) (q : Ed d × (Fin n → S × ℝ × ℝ) × (Fin n → Ed d)) : ℝ :=
  √(∑ i, ‖(D i).2 - refRow q.1 (fun i => (q.2.1 i).2.1) (fun i => (q.2.1 i).2.2) q.2.2 i‖ ^ 2) / √n + ‖e - q.1‖ + (Finset.univ.filter fun i => (D i).1 ≠ (q.2.1 i).1).card / n

open Classical in
/-- `‖X - W‖_F / √n + #{i | M_i ≠ M_i⁰} / n`. -/
def gap0 (D D' : Fin n → S × Ed d) : ℝ := √(∑ i, ‖(D i).2 - (D' i).2‖ ^ 2) / √n + (Finset.univ.filter fun i => (D i).1 ≠ (D' i).1).card / n

/-! ### Comparison with the definitions used in the proofs -/

theorem Symm.iff [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) : Sy π h ↔ Symm h := by
  classical
  have := M.prob
  have ch := M.chan
  have mm (m : S) : Measurable fun x => ENNReal.ofReal (h m x) := (M.meas m).ennreal_ofReal
  have mu : Measurable fun q : S × ℝ => ENNReal.ofReal (h q.1 q.2) := ch.meas.ennreal_ofReal
  have K (F : S × ℝ → ℝ≥0∞) (mF : Measurable F) : ∫⁻ q, F q ∂(markLaw π h) = ∑ m, (∫⁻ x, F (m, x) ∂(g1.withDensity fun x => ENNReal.ofReal (h m x))) * π {m} := by
    rw [mark_lint ch mF, lintegral_prod (fun q : S × ℝ => ENNReal.ofReal (h q.1 q.2) * F q) (mu.mul mF).aemeasurable, lintegral_fintype]
    refine Finset.sum_congr rfl fun m _ => ?_
    have mG : Measurable fun x : ℝ => F (m, x) := mF.comp measurable_prodMk_left
    rw [lintegral_withDensity_eq_lintegral_mul _ (mm m) mG]; rfl
  have mn : Measurable fun q : S × ℝ => (q.1, -q.2) := by fun_prop
  constructor
  · intro H m
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have mG : Measurable (({m} ×ˢ univ : Set (S × ℝ)).indicator fun q => F q.2) := (mF.comp measurable_snd).indicator ((measurableSet_singleton m).prod MeasurableSet.univ)
    have a := congrArg (fun μ => ∫⁻ q, ({m} ×ˢ univ : Set (S × ℝ)).indicator (fun q => F q.2) q ∂μ) H
    beta_reduce at a
    rw [lintegral_map mG mn, K (fun q => ({m} ×ˢ univ : Set (S × ℝ)).indicator (fun q => F q.2) (q.1, -q.2)) (mG.comp mn), K _ mG] at a
    have e1 (m' : S) (x : ℝ) : ({m} ×ˢ univ : Set (S × ℝ)).indicator (fun q => F q.2) (m', x) = if m' = m then F x else 0 := by
      by_cases c : m' = m <;> simp [c]
    simp only [e1] at a
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp), Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)] at a
    simp only [if_true] at a
    rw [lintegral_map mF measurable_neg]
    exact (ENNReal.mul_left_inj (M.full m).ne' (measure_ne_top _ _)).mp a
  · intro H
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    rw [lintegral_map mF mn, K (fun q => F (q.1, -q.2)) (mF.comp mn), K _ mF]
    refine Finset.sum_congr rfl fun m _ => ?_
    have mG : Measurable fun x : ℝ => F (m, x) := mF.comp measurable_prodMk_left
    conv_rhs => rw [← H m]
    rw [lintegral_map mG measurable_neg]

theorem Ex.po_lik {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : Ex E) {ρ : Measure E} {ω : e.Ω} {L : E → ℝ} (h : e.L ω = L) :
    e.po ρ ω = if 0 < ∫ v, L v ∂ρ then ρ.withDensity fun v => ENNReal.ofReal ((∫ v, L v ∂ρ)⁻¹ * L v) else ρ := by
  subst h; rfl

theorem post_eq (ch : Chan π h) (x : Fin n → S × Ed d) : pst ch d n x = post h d n x := by
  have a : (dat ch (Ed d) n 0).L (x, (0 : Ed d)) = lik h x := by
    funext v
    change (∏ i, h (x i).1 ⟪(x i).2, v⟫) * Real.exp (en ((0:ℝ≥0):ℝ) (√((0:ℝ≥0):ℝ) • (0 : Ed d)) v) = _
    simp [en, lik]
  exact Ex.po_lik _ a

theorem fit_axis [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) {x : Fin n → S × Ed d} {g : Ed d} (H : ‖axis M.chan d n x g‖ = 1) : fitAxis h d n x g = axis M.chan d n x g := by
  unfold axis at H ⊢
  unfold fitAxis
  rw [post_eq] at H ⊢
  by_cases c : Symm h
  · rw [if_pos c, if_pos ((Symm.iff M).mpr c)]
  · have c' : ¬ Sy π h := fun hh => c ((Symm.iff M).mp hh)
    rw [if_neg c'] at H
    rw [if_neg c, if_neg c', if_neg]
    intro h0
    rw [h0, dr, smul_zero, norm_zero] at H
    exact zero_ne_one H

theorem orient_eq [Fintype S] [MeasurableSingletonClass S] (M : Margin π h) (e v : Ed d) : og π h e v = orient h e v := by
  unfold og orient; rw [Symm.iff M]

theorem ref_row (q : Rf S (Ed d) n) (hq : ‖q.1‖ = 1) (i : Fin n) : X0 q i = refRow q.1 (fun i => (q.2.1 i).2.1) (fun i => (q.2.1 i).2.2) q.2.2 i := by
  have s0 : 0 ≤ ∑ j, (q.2.1 j).2.2 ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have a : gv q.1 (unv fun i => (q.2.1 i).2.2) q.2.2 = (√(∑ j, (q.2.1 j).2.2 ^ 2))⁻¹ • ∑ j, (q.2.1 j).2.2 • (q.2.2 j - ⟪q.2.2 j, q.1⟫ • q.1) := by
    simp only [gv, unv, sum_inner, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, real_inner_smul_left, smul_sub, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
  rw [X0, Mt_eq hq, a, refRow, smul_smul, unv]
  have b : (1 - 0) * ((√(∑ j, (q.2.1 j).2.2 ^ 2))⁻¹ * (q.2.1 i).2.2) * (√(∑ j, (q.2.1 j).2.2 ^ 2))⁻¹ = (q.2.1 i).2.2 / ∑ j, (q.2.1 j).2.2 ^ 2 := by
    have : (√(∑ j, (q.2.1 j).2.2 ^ 2))⁻¹ * (√(∑ j, (q.2.1 j).2.2 ^ 2))⁻¹ = (∑ j, (q.2.1 j).2.2 ^ 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt s0]
    rw [div_eq_mul_inv, ← this]; ring
  rw [b, add_sub_assoc]

open Classical in
theorem card_le {X : Type} {a b : Fin n → X} (hn : 0 < n) (H : ∃ N : Finset (Fin n), (∀ i, i ∉ N → a i = b i) ∧ (N.card : ℝ) ≤ ε * n) : ((Finset.univ.filter fun i => a i ≠ b i).card : ℝ) / n ≤ ε := by
  obtain ⟨N, h1, h2⟩ := H
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ n0]
  refine le_trans ?_ h2
  exact_mod_cast Finset.card_le_card fun i hi => by
    by_contra hc
    exact (Finset.mem_filter.mp hi).2 (h1 i hc)

theorem frob_le {s : ℝ} (hn : 0 < n) (h : s ≤ ε * n) : √s / √n ≤ √ε := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (Real.sqrt_pos.mpr n0), ← Real.sqrt_mul' _ n0.le]
  exact Real.sqrt_le_sqrt h

theorem rgap_le {D : Fin n → S × Ed d} {e : Ed d} {q : Rf S (Ed d) n} (hn : 0 < n) (hq : ‖q.1‖ = 1) (H : Ng ε D e q) : gap D e q ≤ 2 * √ε + ε := by
  have a := H.rows
  simp only [ref_row q hq] at a
  have b : ‖e - q.1‖ ≤ √ε := Real.le_sqrt_of_sq_le H.axis
  have c := card_le hn H.marks
  have := frob_le hn a
  unfold gap
  linarith

/-! ### Convergence in probability and one sequence of couplings -/

theorem tend_prob {α : ℕ → Type} [∀ k, MeasurableSpace (α k)] {P : ∀ k, Measure (α k)} {f : ∀ k, α k → ℝ} (H : ∀ ε > 0, ∀ᶠ k in atTop, P k {x | ε < f k x} ≤ ENNReal.ofReal ε) :
    ∀ ε > 0, Tendsto (fun k => P k {x | ε < f k x}) atTop (𝓝 0) := by
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have t : min δ 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have t0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' t
  filter_upwards [H (min ε (min δ 1).toReal) (lt_min hε t0)] with k hk
  refine ((measure_mono fun x (hx : ε < f k x) => (min_le_left _ _).trans_lt hx).trans hk).trans ?_
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  rw [ENNReal.ofReal_toReal t]; exact min_le_left _ _

/-- Laws on a product with given marginals. -/
def Coupling {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) (Γ : Measure (A × B)) : Prop := IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = μ ∧ Γ.map Prod.snd = ν

theorem one_cpl {A B : ℕ → Type} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)] {μ : ∀ k, Measure (A k)} {ν : ∀ k, Measure (B k)} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    {f : ∀ k, A k × B k → ℝ} (H : ∀ ε > 0, ∀ᶠ k in atTop, ∃ Γ, Coupling (μ k) (ν k) Γ ∧ Γ {q | ε < f k q} ≤ ENNReal.ofReal ε) :
    ∃ Γ : ∀ k, Measure (A k × B k), (∀ k, Coupling (μ k) (ν k) (Γ k)) ∧ ∀ ε > 0, Tendsto (fun k => Γ k {q | ε < f k q}) atTop (𝓝 0) := by
  classical
  let P (k m : ℕ) : Prop := ∃ Γ, Coupling (μ k) (ν k) Γ ∧ Γ {q | 1 / ((m:ℝ) + 1) < f k q} ≤ ENNReal.ofReal (1 / ((m:ℝ) + 1))
  have c0 (k : ℕ) : Coupling (μ k) (ν k) ((μ k).prod (ν k)) := ⟨inferInstance, by rw [Measure.map_fst_prod]; simp, by rw [Measure.map_snd_prod]; simp⟩
  have J (k : ℕ) : ∃ Γ, Coupling (μ k) (ν k) Γ ∧ ∀ m ≤ k, P k m → Γ {q | 1 / ((m:ℝ) + 1) < f k q} ≤ ENNReal.ofReal (1 / ((m:ℝ) + 1)) := by
    by_cases c : ∃ m ≤ k, P k m
    · obtain ⟨m, hm, hP⟩ := c
      obtain ⟨Γ, a, b⟩ := Nat.findGreatest_spec (P := P k) hm hP
      refine ⟨Γ, a, fun m' hm' hP' => ?_⟩
      have le : 1 / (((Nat.findGreatest (P k) k : ℕ) : ℝ) + 1) ≤ 1 / ((m':ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by have : (m' : ℝ) ≤ (Nat.findGreatest (P k) k : ℕ) := by exact_mod_cast Nat.le_findGreatest hm' hP'
                                                     linarith)
      exact ((measure_mono fun q (hq : 1 / ((m':ℝ) + 1) < f k q) => le.trans_lt hq).trans b).trans (ENNReal.ofReal_le_ofReal le)
    · exact ⟨_, c0 k, fun m hm hP => (c ⟨m, hm, hP⟩).elim⟩
  choose Γ h1 h2 using J
  refine ⟨Γ, h1, tend_prob fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [H (1 / ((m:ℝ) + 1)) (by positivity), eventually_ge_atTop m] with k hk km
  exact ((measure_mono fun q (hq : ε < f k q) => hm.trans hq).trans (h2 k m km hk)).trans (ENNReal.ofReal_le_ofReal hm.le)
end Full
