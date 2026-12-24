import Full.Fin5
/-! **Gaussian replacement for smooth channels with a weak side observation.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

theorem un_two {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {s t : Set Z} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : μ s ≤ ENNReal.ofReal a) (h2 : μ t ≤ ENNReal.ofReal b) : μ (s ∪ t) ≤ ENNReal.ofReal (a + b) :=
  (measure_union_le s t).trans (by rw [ENNReal.ofReal_add ha hb]; exact add_le_add h1 h2)

theorem un_eight {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {η : ℝ} {s : Fin 8 → Set Z} (h : ∀ i, μ (s i) ≤ ENNReal.ofReal η) : μ (⋃ i, s i) ≤ ENNReal.ofReal (8 * η) := by
  refine (measure_iUnion_fintype_le μ s).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Markov's inequality for a transport cost. -/
theorem mk_lint {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ≥0∞} (mF : Measurable F) {A η : ℝ} (hA : 0 < A) (h : ∫⁻ z, F z ∂μ ≤ ENNReal.ofReal (A * η)) : μ {z | ¬ F z ≤ ENNReal.ofReal A} ≤ ENNReal.ofReal η := by
  have a0 : ENNReal.ofReal A ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hA
  have h3 : μ {z | ¬ F z ≤ ENNReal.ofReal A} ≤ μ {z | ENNReal.ofReal A ≤ F z} := measure_mono fun z (hz : ¬ F z ≤ ENNReal.ofReal A) => (not_le.mp hz).le
  refine h3.trans ?_
  have h4 := (mul_meas_ge_le_lintegral mF (ENNReal.ofReal A)).trans h
  rw [ENNReal.ofReal_mul hA.le] at h4
  exact (ENNReal.mul_le_mul_iff_right a0 ENNReal.ofReal_ne_top).mp h4

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Numerical conditions for the good event. -/
structure Nm (p l K a σ θ a0 τ δ T B d ε : ℝ) (n : ℕ) : Prop where
  p0 : 0 < p
  l0 : 0 < l
  n0 : 0 < n
  d0 : 0 < d
  low : l / 2 * n ≤ d
  a0' : 0 < a
  a2 : a ^ 2 = p / d
  s0 : 0 ≤ σ
  s1 : σ ≤ 1
  s2 : σ ^ 2 ≤ τ
  th : 1 / 2 ≤ θ
  th1 : θ < 1
  aa : 0 < a0
  τ0 : 0 < τ
  τp : τ ≤ p / 2
  τl : τ < l / 4
  B0 : 0 ≤ B
  δ0 : 0 < δ
  rows : 800 * δ / p + Qc p l T B K a0 * τ ≤ ε
  axis : 16 * τ / p + 32 * τ / l ≤ ε
  marks : τ ≤ ε

theorem near_of {K a σ θ a0 τ δ T B d ε : ℝ} (N : Nm p l K a σ θ a0 τ δ T B d ε n) (hk : ∀ m, BL (ks h h1 p m) K K)
    {q q' : Sb S E n × (Fin n → E)} {m : E} (H1 : cb a q q' ≤ ENNReal.ofReal (τ * n)) (H2 : |‖q.1.1‖ ^ 2 - p| ≤ τ) (H3 : θ * a0 * n ≤ ∑ i, kvb h h1 p q.1 i ^ 2) (H4 : ‖rm q'.2‖ ^ 2 ≤ B * n)
    (H5 : ∑ i, (q'.1.2.1 i).2 ^ 2 ≤ B * n) (H6 : ∑ i, tsq T (√p * (q.1.2.1 i).2) ≤ δ * n) (H7 : ∑ i, tsq T (√p * (q'.1.2.1 i).2) ≤ δ * n) (H8 : ‖q.1.1 - m‖ ^ 2 ≤ τ) :
    Nr h h1 p ε (Sp (Tb h h1 p (θ * a0 * n) σ q)).1 (dr m) q' := by
  have p0 := N.p0
  have l0 := N.l0
  have τ0 := N.τ0
  have τp := N.τp
  have x2 : p / 2 ≤ ‖q.1.1‖ ^ 2 := by linarith [(abs_le.mp H2).1]
  have hx : q.1.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at x2; linarith
  obtain ⟨r1, r2, M, r3, r4⟩ := good_near hk p0 l0 N.n0 N.d0 N.low N.a0' N.a2 N.s0 N.s1 N.s2 N.th N.aa τ0 τp N.τl N.B0 H1 H2 ⟨hx, H3⟩ H4 H5 H6 H7
  refine ⟨r1.trans (mul_le_mul_of_nonneg_right N.rows (Nat.cast_nonneg n)), ?_, M, r3, r4.trans (mul_le_mul_of_nonneg_right N.marks (Nat.cast_nonneg n))⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (unit_sub (y := m) hx) 2
  rw [div_pow, mul_pow] at h1
  have h2 : ‖dr q.1.1 - dr m‖ ^ 2 ≤ 8 * τ / p := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    calc 2 ^ 2 * ‖q.1.1 - m‖ ^ 2 ≤ 2 ^ 2 * τ := mul_le_mul_of_nonneg_left H8 (by norm_num)
      _ = 8 * τ / p * (p / 2) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left x2 (by positivity)
  have h3 : ‖dr m - dr q'.1.1‖ ^ 2 ≤ 2 * ‖dr q.1.1 - dr m‖ ^ 2 + 2 * ‖dr q.1.1 - dr q'.1.1‖ ^ 2 := by
    have e : dr m - dr q'.1.1 = (dr q.1.1 - dr q'.1.1) - (dr q.1.1 - dr m) := by abel
    rw [e]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (dr q.1.1 - dr q'.1.1) (dr q.1.1 - dr m)) 2
    nlinarith [sq_nonneg (‖dr q.1.1 - dr q'.1.1‖ - ‖dr q.1.1 - dr m‖)]
  refine h3.trans (le_trans ?_ N.axis)
  have e : 16 * τ / p + 32 * τ / l = 2 * (8 * τ / p) + 2 * (16 * τ / l) := by ring
  rw [e]; linarith

theorem Smo.near_prob [MeasurableEq S] (T' : Smo h h1 h2 c C Λ) (p1 : p < 1) {K a σ θ a0 τ δ T B d ε η L0 : ℝ} (N : Nm p l K a σ θ a0 τ δ T B d ε n) (hη : 0 < η) (hk : ∀ m, BL (ks h h1 p m) K K) (hL : L0 ≤ δ / 2)
    {Γ : Measure ((Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)))} [IsProbabilityMeasure Γ] {P : Measure (Dt S E n × E)} {R : Measure (Sb S E n × (Fin n → E))} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hD : Γ.map (fun q => Sp (Tb h h1 p (θ * a0 * n) σ q.1)) = P) (hR : Γ.map Prod.snd = R) {f : Dt S E n → E}
    (c1 : ∫⁻ q, cb a q.1 q.2 ∂Γ ≤ ENNReal.ofReal (τ * n * η)) (c2 : Mb P (fun q => |‖q.2‖ ^ 2 - p|) (τ * η)) (c3 : Mb P (fun q => |av (fun m w => ks h h1 p m w ^ 2) q.1 q.2 - a0|) ((1 - θ) * a0 * η))
    (c4 : Mb R (fun q => ‖rm q.2‖ ^ 2) (B * n * η)) (c5 : Mb R (fun q => ∑ i, (q.1.2.1 i).2 ^ 2) (B * n * η)) (c6 : Mb P (fun q => |av (fun _ => tsq T) q.1 (√p • dr q.2) - L0|) (δ / 2 * η))
    (c7 : Mb R (fun q => ∑ i, tsq T (√p * (q.1.2.1 i).2)) (δ * n * η)) (c8 : Mb P (fun q => ‖q.2 - f q.1‖ ^ 2) (τ * η)) (Bp : 0 < B) :
    Γ {q | ¬ Nr h h1 p ε (Sp (Tb h h1 p (θ * a0 * n) σ q.1)).1 (dr (f (Sp (Tb h h1 p (θ * a0 * n) σ q.1)).1)) q.2} ≤ ENNReal.ofReal (8 * η) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast N.n0
  have p0 := N.p0
  have τ0 := N.τ0
  have δ0 := N.δ0
  have aa := N.aa
  have t1 : 0 < 1 - θ := by linarith [N.th1]
  have mD : Measurable fun q : (Sb S E n × (Fin n → E)) × (Sb S E n × (Fin n → E)) => Sp (Tb h h1 p (θ * a0 * n) σ q.1) := Sp_meas.comp ((T'.Tb_meas p1 _ _).comp measurable_fst)
  have e (A : ℝ) (hA : 0 < A) : A * η / A = η := by field_simp
  have k1 := mk_lint (cb_meas (S := S) (E := E) (n := n) a) (by positivity : 0 < τ * n) c1
  have k2 := (c2.map mD hD).mk (fun q => abs_nonneg _) τ0
  have k3 := (c3.map mD hD).mk (fun q => abs_nonneg _) (by positivity : 0 < (1 - θ) * a0)
  have k4 := (c4.map measurable_snd hR).mk (fun q => sq_nonneg _) (by positivity : 0 < B * n)
  have k5 := (c5.map measurable_snd hR).mk (fun q => Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity : 0 < B * n)
  have k6 := (c6.map mD hD).mk (fun q => abs_nonneg _) (by positivity : 0 < δ / 2)
  have k7 := (c7.map measurable_snd hR).mk (fun q => Finset.sum_nonneg fun i _ => tsq_nn _ _) (by positivity : 0 < δ * n)
  have k8 := (c8.map mD hD).mk (fun q => sq_nonneg _) τ0
  rw [e _ (by positivity)] at k2 k3 k4 k5 k6 k7 k8
  refine le_trans (measure_mono ?_) (un_eight (s := ![_, _, _, _, _, _, _, _]) (Fin.forall_fin_succ.mpr ⟨k1, Fin.forall_fin_succ.mpr ⟨k2, Fin.forall_fin_succ.mpr ⟨k3, Fin.forall_fin_succ.mpr ⟨k4, Fin.forall_fin_succ.mpr ⟨k5,
    Fin.forall_fin_succ.mpr ⟨k6, Fin.forall_fin_succ.mpr ⟨k7, Fin.forall_fin_succ.mpr ⟨k8, fun i => i.elim0⟩⟩⟩⟩⟩⟩⟩⟩))
  intro q hq
  by_contra hc
  simp only [mem_iUnion, not_exists] at hc
  have g1 := hc 0
  have g2 := hc 1
  have g3 := hc 2
  have g4 := hc 3
  have g5 := hc 4
  have g6 := hc 5
  have g7 := hc 6
  have g8 := hc 7
  change ¬ ¬ _ at g1
  change ¬ (τ < _) at g2 g8
  change ¬ ((1 - θ) * a0 < _) at g3
  change ¬ (B * n < _) at g4 g5
  change ¬ (δ / 2 < _) at g6
  change ¬ (δ * n < _) at g7
  rw [not_not] at g1
  rw [not_lt] at g2 g3 g4 g5 g6 g7 g8
  have x2 : p / 2 ≤ ‖q.1.1.1‖ ^ 2 := by
    have : |‖q.1.1.1‖ ^ 2 - p| ≤ τ := g2
    linarith [(abs_le.mp this).1, N.τp]
  have hx : q.1.1.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at x2; linarith
  refine hq (near_of N hk g1 g2 ?_ g4 g5 ?_ g7 g8)
  · rw [Tb_ks N.n0 (θ * a0 * n) σ q.1]
    have := (abs_le.mp g3).1
    have := mul_le_mul_of_nonneg_right (by linarith : θ * a0 ≤ av (fun m w => ks h h1 p m w ^ 2) (Sp (Tb h h1 p (θ * a0 * n) σ q.1)).1 (Sp (Tb h h1 p (θ * a0 * n) σ q.1)).2) n0.le
    linarith
  · rw [Tb_tsq N.n0 (θ * a0 * n) σ √p T q.1 hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp g6).2]) n0.le
end
end Full
