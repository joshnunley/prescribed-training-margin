import Full.Apx4
/-! **Approximation by smooth channels with a unique scalar maximizer.** -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {ε c C Λ l : ℝ}

/-- Moving averages of a Lipschitz channel give a smooth channel. -/
theorem smo_near (ch : Chan π h) (T : Tam h c C Λ) (hc : c ≤ C) (hε : 0 < ε) : ∃ g g1' g2' Λ', Smo g g1' g2' (c / 2) (2 * C) Λ' ∧ Chan π g ∧ (∀ m x, 0 ≤ g m x) ∧ (∀ m x, g m x ≤ 2 * C) ∧ ∀ m x, |h m x - g m x| ≤ ε := by
  have := ch.prob
  have c0 := T.pos
  have C0 : 0 < C := c0.trans_le hc
  by_cases hS : Nonempty S
  swap
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have := ch.one
    rw [show (π.prod (gaussianReal 0 1)) = 0 from Measure.eq_zero_of_isEmpty _, integral_zero_measure] at this
    exact absurd this zero_ne_one
  obtain ⟨m0⟩ := hS
  have L0 : 0 ≤ Λ := (T.bl m0).nn'
  set e := min 1 (min (ε / (4 * (Λ + 1))) (c / (8 * (Λ + 1)))) with he
  have e0 : 0 < e := by positivity
  have e1 : (Λ + 1) * e ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) : e ≤ ε / (4 * (Λ + 1))) (by positivity : 0 ≤ Λ + 1)
    refine this.trans (le_of_eq ?_); field_simp
  have e2 : (Λ + 1) * e ≤ c / 8 := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) : e ≤ c / (8 * (Λ + 1))) (by positivity : 0 ≤ Λ + 1)
    refine this.trans (le_of_eq ?_); field_simp
  have e3 : Λ * e ≤ (Λ + 1) * e := mul_le_mul_of_nonneg_right (by linarith) e0.le
  have m1 := mv_meas ch.meas e
  have m2 := mv_meas m1 e
  set f : S → ℝ → ℝ := fun m => mv e (mv e (h m)) with hf
  have b1 (m : S) : BL (mv e (h m)) C Λ := mv_bl (T.bl m) e
  have b2 (m : S) : BL (f m) C Λ := mv_bl (b1 m) e
  have nf (m : S) (x : ℝ) : |f m x - h m x| ≤ 2 * (Λ * e) := by
    have a1 := mv_near (b1 m) e0 x
    have a2 := mv_near (T.bl m) e0 x
    have := abs_sub_le (f m x) (mv e (h m) x) (h m x)
    simp only [hf] at this ⊢; linarith
  have if' : Integrable (fun p : S × ℝ => f p.1 p.2) (π.prod g1) := Integrable.of_bound m2.aestronglyMeasurable C (Eventually.of_forall fun p => (b2 p.1).bd _)
  set κ := 1 - ∫ p : S × ℝ, f p.1 p.2 ∂(π.prod g1) with hκ
  have kb : |κ| ≤ 2 * (Λ * e) := by
    have a : κ = ∫ p : S × ℝ, (h p.1 p.2 - f p.1 p.2) ∂(π.prod g1) := by rw [integral_sub ch.int if', show ∫ p : S × ℝ, h p.1 p.2 ∂(π.prod g1) = 1 from ch.one]
    rw [a]
    exact avg_bd fun p => by rw [abs_sub_comm]; exact nf _ _
  have ng (m : S) (x : ℝ) : |h m x - (f m x + κ)| ≤ 4 * (Λ * e) := by
    have a1 := abs_le.mp (nf m x)
    have a2 := abs_le.mp kb
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have lo (m : S) (x : ℝ) : c / 2 ≤ f m x + κ := by linarith [(abs_le.mp (ng m x)).2, T.lo m x]
  have hi (m : S) (x : ℝ) : f m x + κ ≤ 2 * C := by linarith [(abs_le.mp (ng m x)).1, (abs_le.mp ((T.bl m).bd x)).2]
  have mg : Measurable (Function.uncurry fun m x => f m x + κ) := m2.add_const κ
  have B1 (m : S) : BL (dq e (mv e (h m))) Λ (2 * Λ / e) := dq_bl (b1 m) e0
  have B2 (m : S) : BL (dq e (dq e (h m))) (2 * Λ / e) (2 * (2 * Λ / e) / e) := dq_bl (dq_bl (T.bl m) e0) e0
  set M := max Λ (max (2 * Λ / e) (2 * (2 * Λ / e) / e)) with hM
  have M1 : Λ ≤ M := le_max_left _ _
  have M2 : 2 * Λ / e ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have M3 : 2 * (2 * Λ / e) / e ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun m x => f m x + κ, fun m => dq e (mv e (h m)), fun m => dq e (dq e (h m)), M,
    ⟨⟨by positivity, lo, fun m => ⟨fun x => ?_, fun x y => ?_⟩⟩, fun m x => ?_, fun m x => ?_, fun m => (B1 m).mono M1 M2, fun m => (B2 m).mono M2 M3, mg, dq_meas m1 e, dq_meas (dq_meas ch.meas e) e⟩, ?_,
    fun m x => le_trans (by positivity) (lo m x), hi, fun m x => (ng m x).trans (by linarith)⟩
  · rw [abs_le]; constructor
    · linarith [lo m x]
    · exact hi m x
  · rw [add_sub_add_right_eq_sub]; exact ((b2 m).lip x y).trans (mul_le_mul_of_nonneg_right M1 (abs_nonneg _))
  · exact (mv_deriv (b1 m).cont e0 x).add_const κ
  · exact dq_deriv (fun y => mv_deriv (T.bl m).cont e0 y) x
  · refine chan_bd ch.prob mg (fun m x => le_trans (by positivity) (lo m x)) hi ?_
    rw [integral_add if' (integrable_const κ)]; simp [hκ]

theorem sm_gm (h : S → ℝ → ℝ) (s : ℝ) (m : S) (x : ℝ) : sm h s m x = gm (h m) s (√s * x) := rfl

/-- Smoothing keeps a smooth channel smooth. -/
theorem Smo.sm (T : Smo h h1 h2 c C Λ) (ch : Chan π h) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Smo (sm h s) (fun m x => √s * gm (h1 m) s (√s * x)) (fun m x => √s * (√s * gm (h2 m) s (√s * x))) c C Λ := by
  have r1 : √s ≤ 1 := Real.sqrt_le_one.mpr s1
  have r0 := Real.sqrt_nonneg s
  have bl {f : ℝ → ℝ} {A B : ℝ} (hf : BL f A B) : BL (fun x => gm f s (√s * x)) A B := by
    have g := gm_bl hf s
    refine ⟨fun x => g.bd _, fun x y => (g.lip _ _).trans ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg r0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) r1) hf.nn'
  have sc {f : ℝ → ℝ} {A B : ℝ} (hf : BL f A B) : BL (fun x => √s * f x) A B := by
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [abs_mul, abs_of_nonneg r0]; exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans (hf.bd x)
    · rw [← mul_sub, abs_mul, abs_of_nonneg r0]; exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans (hf.lip x y)
  have ds {f f' : ℝ → ℝ} (hd : ∀ u, HasDerivAt (gm f s) (gm f' s u) u) (x : ℝ) : HasDerivAt (fun x => gm f s (√s * x)) (√s * gm f' s (√s * x)) x := by
    have := (hd (√s * x)).comp x ((hasDerivAt_id x).const_mul √s)
    convert! this using 1; simp; ring
  have ms {f : S → ℝ → ℝ} (mf : Measurable (Function.uncurry f)) : Measurable (Function.uncurry fun m x => gm (f m) s (√s * x)) := by
    have : StronglyMeasurable fun q : (S × ℝ) × ℝ => f q.1.1 (√s * q.1.2 + √(1 - s) * q.2) :=
      (mf.comp (by fun_prop : Measurable fun q : (S × ℝ) × ℝ => (q.1.1, √s * q.1.2 + √(1 - s) * q.2))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have cS := sm_chan ch T.pos.le T.lo (fun m x => (le_abs_self _).trans ((T.bl m).bd x)) s0 s1
  exact ⟨⟨T.pos, cS.2.1, fun m => bl (T.bl m)⟩, fun m => ds fun u => gm_deriv (T.bl m) (T.d1 m) (T.b1 m) s u, fun m x => (ds (fun u => gm_deriv (T.b1 m) (T.d2 m) (T.b2 m) s u) x).const_mul _,
    fun m => sc (bl (T.b1 m)), fun m => sc (sc (bl (T.b2 m))), sm_meas T.m0 s, (ms T.m1).const_mul _, ((ms T.m2).const_mul _).const_mul _⟩

/-- **Scaling of the entropy function under smoothing.** -/
theorem sm_psi (hm : Measurable (Function.uncurry h)) (ab : ∀ m x, |h m x| ≤ C) {s q : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) : Psi π (sm h s) q = Psi π h (s * q) := by
  have key (m : S) (b : ℝ) : gm (sm h s m) q (√q * b) = gm (h m) (s * q) (√(s * q) * b) := by
    have sq1 : s * q ≤ 1 := mul_le_one₀ s1 q0 q1
    have a : (√s * √(1 - q)) ^ 2 + √(1 - s) ^ 2 = √(1 - s * q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt s0, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have mf : Measurable fun x => h m (√(s * q) * b + x) := hm.comp (by fun_prop : Measurable fun x : ℝ => (m, √(s * q) * b + x))
    have := g1_sum a mf (B := C) fun x => ab _ _
    unfold gm sm
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun z' => ?_))
    simp only
    congr 1; rw [Real.sqrt_mul s0]; ring
  unfold Psi
  simp_rw [key]
end Full
