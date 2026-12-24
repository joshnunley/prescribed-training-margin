import Full.Gi3
import Full.Flag
/-! **The posterior after one more row.** For a law `σ` on the sphere with nearly constant inner products, and the posterior `τ` after one further row `(m, x)`: the average of `χ(m, ⟪x, v⟫)` under `τ`
is close to a function of `m` and `⟪x, mean of τ⟫`, and `χ(m, ⟪x, v⟫)` is nearly uncorrelated with every bounded function of `v`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H : S → ℝ → ℝ} {p η K : ℝ}

/-- Bounded functions with a uniform modulus of continuity. -/
structure Nice (H : S → ℝ → ℝ) (K : ℝ) : Prop where
  meas : Measurable (Function.uncurry H)
  bd : ∀ m y, |H m y| ≤ K
  mod : ∀ η > 0, ∃ A, 0 ≤ A ∧ ∀ m y y', |H m y - H m y'| ≤ η + A * |y - y'|

/-- Product with the density. -/
def hx (h χ : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => h m x * χ m x

/-- Scalar comparison of `E[χ(M, G) | M, B]` with `H(M, E[G | M, B])`. -/
def Lm (π : Measure S) (h χ H : S → ℝ → ℝ) (p : ℝ) : ℝ := ∫ q : S × ℝ, |sm (hx h χ) p q.1 q.2 - sm h p q.1 q.2 * H q.1 (Rc h p q.1 q.2)| ∂(π.prod g1)

theorem cmp_int {X : Type} [MeasurableSpace X] {μ : Measure X} {a c t : X → ℝ} {g : X → S} (hH : Nice H K) (mg : Measurable g) (ia : Integrable a μ) (ic : Integrable c μ) (mt : AEMeasurable t μ) :
    Integrable (fun x => |a x - c x * H (g x) (t x / c x)|) μ := by
  refine (ia.sub ?_).abs
  have m1 : AEMeasurable (fun x => H (g x) (t x / c x)) μ := hH.meas.comp_aemeasurable (mg.aemeasurable.prodMk (mt.div ic.aemeasurable))
  have := ic.bdd_mul m1.aestronglyMeasurable (Eventually.of_forall fun x => hH.bd _ _)
  exact this.congr (Eventually.of_forall fun x => mul_comm _ _)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : Measure E}

theorem dv_q (hσ : Sph σ) (p : ℝ) : ‖mn σ‖ ^ 2 ∈ Icc (0:ℝ) 1 ∧ dv σ (‖mn σ‖ ^ 2) ≤ 2 * dv σ p ∧ |‖mn σ‖ ^ 2 - p| ≤ dv σ p := by
  have a := hσ.ball.mn_dv p
  have b := hσ.ball.dv_tri (‖mn σ‖ ^ 2) p
  rw [abs_sub_comm] at b
  exact ⟨⟨by positivity, pow_le_one₀ (norm_nonneg _) (mn_norm hσ.ball)⟩, by linarith, a⟩

theorem ev_avg (ch : Chan π h) {y : S × E} (hy : Integrable ((rw1 E ch).L y) σ) (f : E → ℝ) : (rw1 E ch).ev σ y * ∫ v, f v ∂((rw1 E ch).po σ y) = ∫ v, h y.1 ⟪y.2, v⟫ * f v ∂σ :=
  (rw1 E ch).po_smul hy f

end

variable [Fintype S] [MeasurableSingletonClass S]

theorem Margin.h_int (M : Margin π h) (m : S) : Integrable (h m) g1 := by
  by_contra hc
  have := M.one m
  rw [integral_undef hc] at this
  exact zero_ne_one this

theorem hx_int (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) : Measurable (Function.uncurry (hx h χ)) ∧ ∀ m, Integrable (hx h χ m) g1 := by
  have mh := M.chan.meas
  refine ⟨mh.mul mχ, fun m => ?_⟩
  have := (M.h_int m).bdd_mul (mχ.comp (measurable_prodMk_left (x := m))).aestronglyMeasurable (Eventually.of_forall fun x => bχ m x)
  exact this.congr (Eventually.of_forall fun x => mul_comm _ _)

theorem Margin.m1_int (M : Margin π h) (m : S) : Integrable (m1f h m) g1 := by
  have := M.prob
  have a := (integrable_prod_iff (f := fun q : S × ℝ => m1f h q.1 q.2) (m1f_meas M.chan.meas).aestronglyMeasurable).mp M.chan.m1_int
  have b := a.1
  rw [ae_iff_of_countable] at b
  exact b m (M.full m).ne'

/-- **Prediction of one row** from the posterior mean which includes that row. -/
theorem one_pred (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hH : Nice H K) (hp : p ∈ Icc (0:ℝ) 1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (σ : Measure E), Sph σ →
      ∫ y, |∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y) - H y.1 ⟪y.2, mn ((rw1 E M.chan).po σ y)⟫| ∂((rw1 E M.chan).law σ) ≤ Lm π h χ H p + η + A * dv σ p := by
  classical
  have := M.prob
  have ch := M.chan
  have mh := ch.meas
  obtain ⟨m0, -⟩ : ∃ m : S, True := by
    by_contra hc
    push Not at hc
    have : IsEmpty S := ⟨fun m => hc m⟩
    have h1 : π univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr this, measure_empty] at h1
    exact zero_ne_one h1
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hH.bd m0 0)
  obtain ⟨mF, iF⟩ := hx_int M mχ bχ
  have mt := m1f_meas mh
  set T := ∑ m, ∫ x, |m1f h m x| ∂g1 with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun m _ => integral_nonneg fun _ => abs_nonneg _
  set R := 20 * (K + 1) * (T + 1) / η with hR
  have R0 : 0 < R := by positivity
  have hRT : 2 * K / R * T ≤ η / 10 := by
    have e : 2 * K / R * T = (K * T) / ((K + 1) * (T + 1)) * (η / 10) := by rw [hR]; field_simp; ring
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨A, A0, hA⟩ := hH.mod (η / 10) (by positivity)
  set D := 3 * K + A * R + η / 10 with hD
  have D0 : 0 ≤ D := by positivity
  obtain ⟨A1, a1, w1⟩ := wgS (π := π) mF iF (show 0 < η / 10 by positivity)
  obtain ⟨A2, a2, w2⟩ := wgS (π := π) mh M.h_int (show 0 < η / (10 * (D + 1)) by positivity)
  obtain ⟨A3, a3, w3⟩ := wgS (π := π) mt M.m1_int (show 0 < η / (10 * (A + 1)) by positivity)
  obtain ⟨B1, b1, z1⟩ := gqS (π := π) mF iF (show 0 < η / 10 by positivity)
  obtain ⟨B2, b2, z2⟩ := gqS (π := π) mh M.h_int (show 0 < η / (10 * (D + 1)) by positivity)
  obtain ⟨B3, b3, z3⟩ := gqS (π := π) mt M.m1_int (show 0 < η / (10 * (A + 1)) by positivity)
  have eD : D * (η / (10 * (D + 1))) ≤ η / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have eA : A * (η / (10 * (A + 1))) ≤ η / 10 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨2 * (A1 + D * A2 + A * A3) + (B1 + D * B2 + A * B3), by positivity, fun E _ _ _ _ _ σ hσ => ?_⟩
  have := hσ.prob
  obtain ⟨hq, dq, dp⟩ := dv_q hσ p
  set d := dv σ p
  have d0 : 0 ≤ d := dv_nonneg _ _
  have sq : √(‖mn σ‖ ^ 2) = ‖mn σ‖ := Real.sqrt_sq (norm_nonneg _)
  have c1 : ∫ _v : E, (1:ℝ) ∂σ = 1 := by simp
  have W1 := w1 E σ hσ (fun _ => 1) measurable_const (fun _ => by simp)
  have W2 := w2 E σ hσ (fun _ => 1) measurable_const (fun _ => by simp)
  have W3 := w3 E σ hσ (fun _ => 1) measurable_const (fun _ => by simp)
  simp only [one_mul, c1] at W1 W2 W3
  set q := ‖mn σ‖ ^ 2 with hqd
  -- the scalar functions at `q`
  have tr {F : S → ℝ → ℝ} (mF : Measurable (Function.uncurry F)) (iF : ∀ m, Integrable (F m) g1) : Integrable (fun y : S × E => gm (F y.1) q ⟪y.2, mn σ⟫) (π.prod (stdGaussian E)) ∧
      ∫ y : S × E, |gm (F y.1) q ⟪y.2, mn σ⟫| ∂(π.prod (stdGaussian E)) ≤ ∑ m, ∫ x, |F m x| ∂g1 := by
    have g := gmS_int (π := π) mF iF hq.1 hq.2
    have m1 := gm_unc mF q
    rw [sq] at g
    exact ⟨(mk_mp (π := π) (mn σ) m1).1.mpr g.1, ((mk_mp (π := π) (mn σ) m1.abs).2).le.trans g.2⟩
  have G := gm_int ch hq
  rw [sq] at G
  have tc1 : ∫ y : S × E, gm (h y.1) q ⟪y.2, mn σ⟫ ∂(π.prod (stdGaussian E)) = 1 := ((mk_mp (π := π) (mn σ) (gm_unc mh q)).2).trans G.2
  have gn (q u : ℝ) (m : S) : 0 ≤ gm (h m) q u := integral_nonneg fun _ => ch.nn _ _
  have ta := tr mF iF
  have tc := tr mh M.h_int
  have tt := tr mt M.m1_int
  have S1 := nf_int (μ := π.prod (stdGaussian E)) (H := fun y : S × E => H y.1) (a := fun y => ∫ v, hx h χ y.1 ⟪y.2, v⟫ ∂σ) (c := fun y => ∫ v, h y.1 ⟪y.2, v⟫ ∂σ) (t := fun y => ∫ v, m1f h y.1 ⟪y.2, v⟫ ∂σ)
    (a' := fun y => gm (hx h χ y.1) q ⟪y.2, mn σ⟫) (c' := fun y => gm (h y.1) q ⟪y.2, mn σ⟫) (t' := fun y => gm (m1f h y.1) q ⟪y.2, mn σ⟫) (T := T) (fun y => hH.bd y.1) (fun y => hA y.1) K0 A0 (by positivity) R0
    (fun y => integral_nonneg fun _ => ch.nn _ _) (fun y => gn _ _ _) W1.1 W2.1 W3.1 tc.1 tc1.le tt.1 tt.2 (cmp_int hH measurable_fst ta.1 tc.1 tt.1.aemeasurable)
  have ga := gmS_int (π := π) mF iF hq.1 hq.2
  have gc := gmS_int (π := π) mh M.h_int hq.1 hq.2
  have gt := gmS_int (π := π) mt M.m1_int hq.1 hq.2
  have pa := gmS_int (π := π) mF iF hp.1 hp.2
  have pc := gmS_int (π := π) mh M.h_int hp.1 hp.2
  have pt := gmS_int (π := π) mt M.m1_int hp.1 hp.2
  have S2 := nf_int (μ := π.prod g1) (H := fun y : S × ℝ => H y.1) (a := fun y => gm (hx h χ y.1) q (√q * y.2)) (c := fun y => gm (h y.1) q (√q * y.2)) (t := fun y => gm (m1f h y.1) q (√q * y.2))
    (a' := fun y => gm (hx h χ y.1) p (√p * y.2)) (c' := fun y => gm (h y.1) p (√p * y.2)) (t' := fun y => gm (m1f h y.1) p (√p * y.2)) (T := T) (fun y => hH.bd y.1) (fun y => hA y.1) K0 A0 (by positivity) R0
    (fun y => gn _ _ _) (fun y => gn _ _ _) (int_sub ga.1 pa.1) (int_sub gc.1 pc.1) (int_sub gt.1 pt.1) pc.1 (gm_int ch hp).2.le pt.1 pt.2 (cmp_int hH measurable_fst pa.1 pc.1 pt.1.aemeasurable)
  have e2 : ∫ y : S × ℝ, |gm (hx h χ y.1) p (√p * y.2) - gm (h y.1) p (√p * y.2) * H y.1 (gm (m1f h y.1) p (√p * y.2) / gm (h y.1) p (√p * y.2))| ∂(π.prod g1) = Lm π h χ H p := rfl
  have mP : Measurable fun y : S × ℝ => |gm (hx h χ y.1) q y.2 - gm (h y.1) q y.2 * H y.1 (gm (m1f h y.1) q y.2 / gm (h y.1) q y.2)| :=
    ((gm_unc mF q).sub ((gm_unc mh q).mul (hH.meas.comp (measurable_fst.prodMk ((gm_unc mt q).div (gm_unc mh q)))))).abs
  have e3 := (mk_mp (π := π) (mn σ) mP).2
  rw [← sq] at e3
  have Z1 := z1 q p hq.1 hq.2 hp.1 hp.2
  have Z2 := z2 q p hq.1 hq.2 hp.1 hp.2
  have Z3 := z3 q p hq.1 hq.2 hp.1 hp.2
  have e1 : ∫ y, |∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y) - H y.1 ⟪y.2, mn ((rw1 E M.chan).po σ y)⟫| ∂((rw1 E M.chan).law σ) =
      ∫ y : S × E, |∫ v, hx h χ y.1 ⟪y.2, v⟫ ∂σ - (∫ v, h y.1 ⟪y.2, v⟫ ∂σ) * H y.1 ((∫ v, m1f h y.1 ⟪y.2, v⟫ ∂σ) / ∫ v, h y.1 ⟪y.2, v⟫ ∂σ)| ∂(π.prod (stdGaussian E)) := by
    refine ((rw1 E M.chan).law_int hσ _).trans (integral_congr_ae (((rw1 E M.chan).good hσ).mono fun y hy => ?_))
    have x1 := ev_avg M.chan hy fun v => χ y.1 ⟪y.2, v⟫
    have x2 := ev_avg M.chan hy fun v => ⟪y.2, v⟫
    rw [mn_inner ((rw1 E M.chan).po_sph hσ y).ball] at x2
    have ec : ∫ v, h y.1 ⟪y.2, v⟫ ∂σ = (rw1 E M.chan).ev σ y := rfl
    have ea : ∫ v, hx h χ y.1 ⟪y.2, v⟫ ∂σ = ∫ v, h y.1 ⟪y.2, v⟫ * χ y.1 ⟪y.2, v⟫ ∂σ := rfl
    have et : ∫ v, m1f h y.1 ⟪y.2, v⟫ ∂σ = ∫ v, h y.1 ⟪y.2, v⟫ * ⟪y.2, v⟫ ∂σ := integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    simp only
    rw [ec, ea, et, ← x1, ← x2]
    have n0 := (rw1 E M.chan).ev_nn σ y
    rcases n0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [mul_div_cancel_left₀ _ h0.ne', ← mul_sub, abs_mul, abs_of_pos h0]
  rw [e1]
  rw [e2] at S2
  rw [← hD] at S1 S2
  have r1 := mul_le_mul_of_nonneg_left (W2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a2))) D0
  have r2 := mul_le_mul_of_nonneg_left (W3.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a3))) A0
  have r3 := W1.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a1))
  have r4 := mul_le_mul_of_nonneg_left (Z2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dp b2))) D0
  have r5 := mul_le_mul_of_nonneg_left (Z3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dp b3))) A0
  have r6 := Z1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dp b1))
  have e3' := e3.symm.ge
  rw [mul_add] at r1 r2 r4 r5
  have fin : (2 * (A1 + D * A2 + A * A3) + (B1 + D * B2 + A * B3)) * d = A1 * (2 * d) + D * (A2 * (2 * d)) + A * (A3 * (2 * d)) + B1 * d + D * (B2 * d) + A * (B3 * d) := by ring
  rw [fin]
  linarith
end Full
