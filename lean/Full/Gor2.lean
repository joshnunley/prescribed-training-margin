import Full.Gor1
/-! **Gaussian comparison for minima of maxima**, second part: interpolation between two Gaussian processes. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
namespace Gor

variable {I J ρ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype ρ] [DecidableEq ρ]

/-- Linear function with coefficients `a`. -/
def lc (a ω : ρ → ℝ) : ℝ := ∑ r, a r * ω r
theorem lc_meas (a : ρ → ℝ) : Measurable (lc a) := by unfold lc; fun_prop
theorem lc_abs (a ω : ρ → ℝ) : |lc a ω| ≤ ∑ r, |a r| * |ω r| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (abs_mul _ _).le)

/-- The interpolating process. -/
def Z (a b : I × J → ρ → ℝ) (c : I × J → ℝ) (θ : ℝ) (ω : ρ → ℝ) (i : I) (j : J) : ℝ := Real.cos θ * lc (a (i, j)) ω + Real.sin θ * lc (b (i, j)) ω + c (i, j)

/-- Coefficients of the process and of its derivative. -/
def cz (a b : I × J → ρ → ℝ) (θ : ℝ) (p : I × J) (r : ρ) : ℝ := Real.cos θ * a p r + Real.sin θ * b p r
def dz (a b : I × J → ρ → ℝ) (θ : ℝ) (p : I × J) (r : ρ) : ℝ := -Real.sin θ * a p r + Real.cos θ * b p r

variable {a b : I × J → ρ → ℝ} {c : I × J → ℝ}

theorem Z_eq (θ : ℝ) (ω : ρ → ℝ) (i : I) (j : J) : Z a b c θ ω i j = lc (cz a b θ (i, j)) ω + c (i, j) := by
  unfold Z lc cz
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun r _ => by ring

theorem Z_meas (θ : ℝ) (i : I) (j : J) : Measurable fun ω => Z a b c θ ω i j := by
  simp only [Z_eq]; exact (lc_meas _).add_const _

theorem Z_d (θ : ℝ) (ω : ρ → ℝ) (i : I) (j : J) : HasDerivAt (fun θ => Z a b c θ ω i j) (lc (dz a b θ (i, j)) ω) θ := by
  have := (((Real.hasDerivAt_cos θ).mul_const (lc (a (i, j)) ω)).add ((Real.hasDerivAt_sin θ).mul_const (lc (b (i, j)) ω))).add_const (c (i, j))
  refine this.congr_deriv ?_
  unfold lc dz
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem lc_upd (e ω : ρ → ℝ) (r : ρ) (s : ℝ) : HasDerivAt (fun s => lc e (Function.update ω r s)) (e r) s := by
  have h (s : ℝ) : lc e (Function.update ω r s) = e r * s + ∑ i ∈ Finset.univ.erase r, e i * ω i := by
    unfold lc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [h]
  simpa using ((hasDerivAt_id s).const_mul (e r)).add_const (∑ i ∈ Finset.univ.erase r, e i * ω i)

/-- The Gaussian law on the coordinates. -/
abbrev G (ρ : Type) [Fintype ρ] : Measure (ρ → ℝ) := Measure.pi fun _ : ρ => g1

/-- Integration by parts for a linear function times a first derivative. -/
theorem ibp1 {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) (p : I × J) (e : ρ → ℝ) :
    ∫ ω, f1 β p (Z a b c θ ω) * lc e ω ∂(G ρ) = ∑ q : I × J, (∑ r, e r * cz a b θ q r) * ∫ ω, f2 β p q (Z a b c θ ω) ∂(G ρ) := by
  have m1 : Measurable fun ω : ρ → ℝ => f1 β p (Z a b c θ ω) := f1_meas β (Z_meas θ) p
  have m2 (q : I × J) : Measurable fun ω : ρ → ℝ => f2 β p q (Z a b c θ ω) := f2_meas β (Z_meas θ) p q
  have i2 (q : I × J) : Integrable (fun ω : ρ → ℝ => f2 β p q (Z a b c θ ω)) (G ρ) := Integrable.of_bound (m2 q).aestronglyMeasurable _ (Eventually.of_forall fun ω => f2_bd β p q _)
  have key (r : ρ) : ∫ ω, ω r * f1 β p (Z a b c θ ω) ∂(G ρ) = ∑ q : I × J, cz a b θ q r * ∫ ω, f2 β p q (Z a b c θ ω) ∂(G ρ) := by
    have := pi_ibp r (F := fun ω => f1 β p (Z a b c θ ω)) (F' := fun ω => ∑ q : I × J, f2 β p q (Z a b c θ ω) * cz a b θ q r) (K := β) (K' := ∑ q : I × J, 2 * β ^ 2 * |cz a b θ q r|) m1
      (Finset.measurable_fun_sum _ fun q _ => (m2 q).mul_const _) (fun ω => f1_bd hβ _ _)
      (fun ω => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (f2_bd β p q _) (abs_nonneg _))) fun ω s => by
        refine f1_d β (z := fun s => Z a b c θ (Function.update ω r s)) (z' := fun i j => cz a b θ (i, j) r) (fun i j => ?_) p
        simp only [Z_eq]
        exact (lc_upd _ ω r s).add_const _
    rw [this, integral_finsetSum _ fun q _ => (i2 q).mul_const _]
    exact Finset.sum_congr rfl fun q _ => by rw [integral_mul_const]; ring
  have ir (r : ρ) : Integrable (fun ω : ρ → ℝ => e r * (ω r * f1 β p (Z a b c θ ω))) (G ρ) := ((coord_int r).mul_bdd (c := β) m1.aestronglyMeasurable (Eventually.of_forall fun ω => f1_bd hβ _ _)).const_mul _
  have h1 (ω : ρ → ℝ) : f1 β p (Z a b c θ ω) * lc e ω = ∑ r, e r * (ω r * f1 β p (Z a b c θ ω)) := by
    unfold lc; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun r _ => ir r]
  simp only [integral_const_mul, key, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring

/-- Mean of the test function along the interpolation. -/
def ph' (β : ℝ) (a b : I × J → ρ → ℝ) (c : I × J → ℝ) (θ : ℝ) : ℝ := ∫ ω, Q β Finset.univ (Z a b c θ ω) ∂(G ρ)

theorem ph_d {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) : HasDerivAt (ph' β a b c) (∫ ω, ∑ p : I × J, f1 β p (Z a b c θ ω) * lc (dz a b θ p) ω ∂(G ρ)) θ := by
  have mQ (θ : ℝ) : Measurable fun ω : ρ → ℝ => Q β Finset.univ (Z a b c θ ω) := Q_meas β (Z_meas θ) _
  have md : Measurable fun ω : ρ → ℝ => ∑ p : I × J, f1 β p (Z a b c θ ω) * lc (dz a b θ p) ω :=
    Finset.measurable_fun_sum _ fun p _ => (f1_meas β (Z_meas θ) p).mul (lc_meas _)
  let bd : (ρ → ℝ) → ℝ := fun ω => ∑ p : I × J, β * ∑ r, (|a p r| + |b p r|) * |ω r|
  have ib : Integrable bd (G ρ) := integrable_finsetSum _ fun p _ => (integrable_finsetSum _ fun r _ => ((coord_int r).abs.const_mul _)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bd) (F' := fun θ ω => ∑ p : I × J, f1 β p (Z a b c θ ω) * lc (dz a b θ p) ω) (Metric.ball_mem_nhds θ one_pos)
    (Eventually.of_forall fun θ => (mQ θ).aestronglyMeasurable) (Integrable.of_bound (mQ θ).aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)) md.aestronglyMeasurable
    (Eventually.of_forall fun ω θ _ => ?_) ib (Eventually.of_forall fun ω θ _ => ?_)).2
  · rw [Real.norm_of_nonneg (Q_0 _ _ _)]; exact Q_1 _ _ _
  · rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (f1_bd hβ _ _) ((lc_abs _ _).trans (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) (abs_nonneg _) hβ
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact Q_d1 β (z := fun θ => Z a b c θ ω) (z' := fun i j => lc (dz a b θ (i, j)) ω) fun i j => Z_d θ ω i j

/-- **Comparison of the smooth test functions.** The two processes have orthogonal coefficients, equal covariances for equal minimizing index, and the covariances of `a` are larger for
different minimizing indices. -/
theorem smooth_cmp {β : ℝ} (hβ : 0 ≤ β) (o : ∀ p q, ∑ r, a p r * b q r = 0) (same : ∀ i j j', ∑ r, a (i, j) r * a (i, j') r = ∑ r, b (i, j) r * b (i, j') r)
    (diff : ∀ p q, ∑ r, b p r * b q r ≤ ∑ r, a p r * a q r) :
    ∫ ω, Q β Finset.univ (fun i j => lc (b (i, j)) ω + c (i, j)) ∂(G ρ) ≤ ∫ ω, Q β Finset.univ (fun i j => lc (a (i, j)) ω + c (i, j)) ∂(G ρ) := by
  have e (θ : ℝ) : ∫ ω, ∑ p : I × J, f1 β p (Z a b c θ ω) * lc (dz a b θ p) ω ∂(G ρ) = ∑ p : I × J, ∑ q : I × J, (∑ r, dz a b θ p r * cz a b θ q r) * ∫ ω, f2 β p q (Z a b c θ ω) ∂(G ρ) := by
    have il (e : ρ → ℝ) : Integrable (lc e) (G ρ) := integrable_finsetSum _ fun r _ => (coord_int r).const_mul _
    rw [integral_finsetSum _ fun p _ => (il _).bdd_mul (c := β) (f1_meas β (Z_meas θ) p).aestronglyMeasurable (Eventually.of_forall fun ω => f1_bd hβ _ _)]
    exact Finset.sum_congr rfl fun p _ => ibp1 hβ θ p _
  have cov (θ : ℝ) (p q : I × J) : ∑ r, dz a b θ p r * cz a b θ q r = Real.sin θ * Real.cos θ * (∑ r, b p r * b q r - ∑ r, a p r * a q r) := by
    have : ∑ r, dz a b θ p r * cz a b θ q r = Real.sin θ * Real.cos θ * (∑ r, b p r * b q r - ∑ r, a p r * a q r) - Real.sin θ ^ 2 * ∑ r, a p r * b q r + Real.cos θ ^ 2 * ∑ r, a q r * b p r := by
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by unfold dz cz; ring
    rw [this, o, o]; ring
  have anti : AntitoneOn (ph' β a b c) (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun θ _ => (ph_d hβ θ).continuousAt.continuousWithinAt) (fun θ _ => (ph_d hβ θ).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(ph_d hβ θ).deriv, e]
    refine Finset.sum_nonpos fun p _ => Finset.sum_nonpos fun q _ => ?_
    rw [cov]
    by_cases hpq : q.1 = p.1
    · have := same p.1 p.2 q.2
      have e2 : ((p.1, q.2) : I × J) = q := by rw [← hpq]
      rw [e2] at this
      rw [show ((p.1, p.2) : I × J) = p from rfl] at this
      rw [this, sub_self, mul_zero, zero_mul]
    · have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
      have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg s0 c0) (sub_nonpos.mpr (diff p q))) (integral_nonneg fun ω => f2_nn hβ hpq _)
  have := anti (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity : (0:ℝ) ≤ Real.pi / 2)
  have z0 (ω : ρ → ℝ) : Z a b c 0 ω = fun i j => lc (a (i, j)) ω + c (i, j) := by funext i j; simp [Z]
  have z1 (ω : ρ → ℝ) : Z a b c (Real.pi / 2) ω = fun i j => lc (b (i, j)) ω + c (i, j) := by funext i j; simp [Z]
  simpa only [ph', z0, z1] using this

/-- Lower bound for the smooth function on the event that every list has a value above `η`. -/
theorem Q_low {β η : ℝ} (hβ : 0 ≤ β) {z : I → J → ℝ} (h : ∀ i, ∃ j, η ≤ z i j) : (1 - sf β η) ^ Fintype.card I ≤ Q β Finset.univ z := by
  have mono {x : ℝ} (hx : η ≤ x) : sf β x ≤ sf β η := Real.sigmoid_strictMono.monotone (by nlinarith)
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (sf_1 _ _)) fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  have : U β z i ≤ sf β (z i j) := by
    rw [U, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (sf_0 _ _) (Finset.prod_le_one (fun _ _ => sf_0 _ _) fun _ _ => sf_1 _ _)
  linarith [mono hj]

/-- Upper bound on the event that some list has all values below `-η`. -/
theorem Q_up {β η : ℝ} (hβ : 0 ≤ β) {z : I → J → ℝ} (h : ∃ i, ∀ j, z i j ≤ -η) : Q β Finset.univ z ≤ 1 - sf β (-η) ^ Fintype.card J := by
  have mono {x : ℝ} (hx : x ≤ -η) : sf β (-η) ≤ sf β x := Real.sigmoid_strictMono.monotone (by nlinarith)
  obtain ⟨i, hi⟩ := h
  have : sf β (-η) ^ Fintype.card J ≤ U β z i := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun j _ => sf_0 _ _) fun j _ => mono (hi j)
  rw [Q, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (U_1 _ _ _)) (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (U_1 β z i)) fun i _ => by linarith [U_0 β z i])).trans ?_
  linarith

/-- **Gordon's inequality** for finite index sets, in terms of probabilities. -/
theorem gordon (o : ∀ p q, ∑ r, a p r * b q r = 0) (same : ∀ i j j', ∑ r, a (i, j) r * a (i, j') r = ∑ r, b (i, j) r * b (i, j') r)
    (diff : ∀ p q, ∑ r, b p r * b q r ≤ ∑ r, a p r * a q r) {η : ℝ} (hη : 0 < η) :
    (G ρ).real {ω | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)} ≤ (G ρ).real {ω | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} := by
  have mZ (a : I × J → ρ → ℝ) (i : I) (j : J) : Measurable fun ω => lc (a (i, j)) ω + c (i, j) := (lc_meas _).add_const _
  have mB : MeasurableSet {ω : ρ → ℝ | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)} := by
    have : {ω : ρ → ℝ | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)} = ⋂ i, ⋃ j, {ω | η ≤ lc (b (i, j)) ω + c (i, j)} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_le measurable_const (mZ b i j)
  have mA : MeasurableSet {ω : ρ → ℝ | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} := by
    have : {ω : ρ → ℝ | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} = ⋂ i, ⋃ j, {ω | -η < lc (a (i, j)) ω + c (i, j)} := by ext; simp
    rw [this]; exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (mZ a i j)
  have key {β : ℝ} (hβ : 0 ≤ β) : (1 - sf β η) ^ Fintype.card I * (G ρ).real {ω | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)} ≤
      (G ρ).real {ω | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} + (1 - sf β (-η) ^ Fintype.card J) := by
    have iQ (a : I × J → ρ → ℝ) : Integrable (fun ω => Q β Finset.univ (fun i j => lc (a (i, j)) ω + c (i, j))) (G ρ) :=
      Integrable.of_bound (Q_meas β (mZ a) _).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Q_0 _ _ _)]; exact Q_1 _ _ _)
    have h1 : (1 - sf β η) ^ Fintype.card I * (G ρ).real {ω | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)} ≤ ∫ ω, Q β Finset.univ (fun i j => lc (b (i, j)) ω + c (i, j)) ∂(G ρ) := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ mB]
      refine integral_mono ((integrable_const _).indicator mB) (iQ b) fun ω => ?_
      by_cases hω : ω ∈ {ω : ρ → ℝ | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)}
      · rw [indicator_of_mem hω]; exact Q_low hβ hω
      · rw [indicator_of_notMem hω]; exact Q_0 _ _ _
    have h2 : ∫ ω, Q β Finset.univ (fun i j => lc (a (i, j)) ω + c (i, j)) ∂(G ρ) ≤ (G ρ).real {ω | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} + (1 - sf β (-η) ^ Fintype.card J) := by
      have e : (G ρ).real {ω | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)} + (1 - sf β (-η) ^ Fintype.card J) =
          ∫ ω, ({ω : ρ → ℝ | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)}.indicator (fun _ => (1:ℝ)) ω + (1 - sf β (-η) ^ Fintype.card J)) ∂(G ρ) := by
        rw [integral_add ((integrable_const _).indicator mA) (integrable_const _), integral_indicator_const _ mA]; simp
      rw [e]
      refine integral_mono (iQ a) (((integrable_const _).indicator mA).add (integrable_const _)) fun ω => ?_
      have s1 : sf β (-η) ^ Fintype.card J ≤ 1 := pow_le_one₀ (sf_0 _ _) (sf_1 _ _)
      simp only
      by_cases hω : ω ∈ {ω : ρ → ℝ | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)}
      · rw [indicator_of_mem hω]; linarith [Q_1 β Finset.univ (fun i j => lc (a (i, j)) ω + c (i, j))]
      · rw [indicator_of_notMem hω, zero_add]
        refine Q_up hβ ?_
        simpa using hω
    exact h1.trans ((smooth_cmp hβ o same diff).trans h2)
  have t1 : Tendsto (fun β : ℝ => sf β η) atTop (𝓝 0) := Real.tendsto_sigmoid_atBot.comp ((tendsto_neg_atTop_atBot).atBot_mul_const hη)
  have t2 : Tendsto (fun β : ℝ => sf β (-η)) atTop (𝓝 1) := by
    refine Real.tendsto_sigmoid_atTop.comp ?_
    simp only [neg_mul_neg]
    exact tendsto_id.atTop_mul_const hη
  have l1 := ((t1.const_sub 1).pow (Fintype.card I)).mul_const ((G ρ).real {ω | ∀ i, ∃ j, η ≤ lc (b (i, j)) ω + c (i, j)})
  have l2 := ((t2.pow (Fintype.card J)).const_sub 1).const_add ((G ρ).real {ω | ∀ i, ∃ j, -η < lc (a (i, j)) ω + c (i, j)})
  have := le_of_tendsto_of_tendsto l1 l2 ((eventually_ge_atTop 0).mono fun β hβ => key hβ)
  simpa using this
end Gor
end Full
