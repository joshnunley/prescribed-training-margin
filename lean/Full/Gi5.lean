import Full.Gi4
import Full.Emp3
/-! **Rows of the data.** For the posterior law given `n + 1` rows and a side observation: averages of `χ(M_i, ⟪X_i, v⟫)` are close to functions of `M_i` and `⟪X_i, posterior mean⟫`, and two different rows
are nearly uncorrelated, both in mean and up to a multiple of the average deviation of the overlap for `n` rows. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H : S → ℝ → ℝ} {p η K : ℝ}

section
variable [Fintype S] [MeasurableSingletonClass S]

/-- **One further row is nearly uncorrelated** with every bounded function of the direction. -/
theorem one_cov (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (σ : Measure E), Sph σ → ∀ w : E → ℝ, Measurable w → (∀ v, |w v| ≤ 1) →
      ∫ y, |∫ v, w v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y) - (∫ v, w v ∂((rw1 E M.chan).po σ y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y)| ∂((rw1 E M.chan).law σ) ≤ η + A * dv σ p := by
  have := M.prob
  have ch := M.chan
  have mh := ch.meas
  obtain ⟨mF, iF⟩ := hx_int M mχ bχ
  obtain ⟨A1, a1, w1⟩ := wgS (π := π) mF iF (show 0 < η / 4 by positivity)
  obtain ⟨A2, a2, w2⟩ := wgS (π := π) mh M.h_int (show 0 < η / (4 * (K + 1)) by positivity)
  have eK : K * (η / (4 * (K + 1))) ≤ η / 4 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ⟨4 * A1 + 4 * (K * A2), by positivity, fun E _ _ _ _ _ σ hσ w mw bw => ?_⟩
  have := hσ.prob
  obtain ⟨-, dq, -⟩ := dv_q hσ p
  have c1 : ∫ _v : E, (1:ℝ) ∂σ = 1 := by simp
  have U1 := w1 E σ hσ (fun _ => 1) measurable_const (fun _ => by simp)
  have U2 := w2 E σ hσ (fun _ => 1) measurable_const (fun _ => by simp)
  simp only [one_mul, c1] at U1 U2
  have V1 := w1 E σ hσ w mw bw
  have V2 := w2 E σ hσ w mw bw
  have wb : |∫ v, w v ∂σ| ≤ 1 := avg_bd bw
  have i := (V1.1.abs.fun_add U1.1.abs).fun_add ((U2.1.abs.fun_add V2.1.abs).const_mul K)
  have b := integral_mono_of_nonneg (μ := π.prod (stdGaussian E)) (f := fun y : S × E => (rw1 E M.chan).ev σ y *
      |∫ v, w v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y) - (∫ v, w v ∂((rw1 E M.chan).po σ y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y)|)
    (Eventually.of_forall fun y => mul_nonneg ((rw1 E M.chan).ev_nn σ y) (abs_nonneg _)) i (((rw1 E M.chan).good hσ).mono fun y hy => ?_)
  · rw [integral_add (V1.1.abs.fun_add U1.1.abs) ((U2.1.abs.fun_add V2.1.abs).const_mul K), integral_add V1.1.abs U1.1.abs, integral_const_mul, integral_add U2.1.abs V2.1.abs] at b
    refine ((rw1 E M.chan).law_int hσ _).le.trans (b.trans ?_)
    have r1 := V1.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a1))
    have r2 := U1.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a1))
    have r3 := mul_le_mul_of_nonneg_left (V2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a2))) hK
    have r4 := mul_le_mul_of_nonneg_left (U2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left dq a2))) hK
    rw [mul_add] at r3 r4 ⊢
    have e : (4 * A1 + 4 * (K * A2)) * dv σ p = A1 * (2 * dv σ p) + A1 * (2 * dv σ p) + K * (A2 * (2 * dv σ p)) + K * (A2 * (2 * dv σ p)) := by ring
    rw [e]
    linarith
  · have pp := ((rw1 E M.chan).po_sph hσ y).prob
    have x1 := ev_avg M.chan hy fun v => w v * χ y.1 ⟪y.2, v⟫
    have x2 := ev_avg M.chan hy w
    have x3 := ev_avg M.chan hy fun v => χ y.1 ⟪y.2, v⟫
    have y1 : ∫ v, w v * hx h χ y.1 ⟪y.2, v⟫ ∂σ = ∫ v, h y.1 ⟪y.2, v⟫ * (w v * χ y.1 ⟪y.2, v⟫) ∂σ := integral_congr_ae (Eventually.of_forall fun v => by simp only [hx]; ring)
    have y2 : ∫ v, w v * h y.1 ⟪y.2, v⟫ ∂σ = ∫ v, h y.1 ⟪y.2, v⟫ * w v ∂σ := integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
    have y3 : ∫ v, hx h χ y.1 ⟪y.2, v⟫ ∂σ = ∫ v, h y.1 ⟪y.2, v⟫ * χ y.1 ⟪y.2, v⟫ ∂σ := rfl
    have y4 : ∫ v, h y.1 ⟪y.2, v⟫ ∂σ = (rw1 E M.chan).ev σ y := rfl
    simp only
    rw [y1, y2, y3, y4, ← x1, ← x2, ← x3]
    have xb : |∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y)| ≤ K := avg_bd fun v => bχ _ _
    have n0 := (rw1 E M.chan).ev_nn σ y
    set c := (rw1 E M.chan).ev σ y
    set X := ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y)
    set W := ∫ v, w v ∂((rw1 E M.chan).po σ y)
    set Z := ∫ v, w v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po σ y)
    set a' := gm (hx h χ y.1) (‖mn σ‖ ^ 2) ⟪y.2, mn σ⟫
    set c' := gm (h y.1) (‖mn σ‖ ^ 2) ⟪y.2, mn σ⟫
    set wt := ∫ v, w v ∂σ
    have e : c * |Z - W * X| = |((c * Z - wt * a') - wt * (c * X - a')) + X * (wt * (c - c') - (c * W - wt * c'))| := by
      rw [← abs_of_nonneg n0, ← abs_mul, abs_of_nonneg n0]; congr 1; ring
    rw [e]
    have k1 : |wt * (c * X - a')| ≤ |c * X - a'| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) wb
    have k2 : |wt * (c - c')| ≤ |c - c'| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) wb
    have k3 : |X * (wt * (c - c') - (c * W - wt * c'))| ≤ K * (|c - c'| + |c * W - wt * c'|) := by
      rw [abs_mul]; exact mul_le_mul xb ((abs_sub _ _).trans (add_le_add k2 le_rfl)) (abs_nonneg _) hK
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl k1)) k3)

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ}

/-- Posterior averages are measurable functions of the data. -/
theorem dp_avg (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) {Φ : Dt S E n × E → ℝ} (mΦ : Measurable Φ) : Measurable fun ω => ∫ v, Φ (ω, v) ∂(dp ch ρ n t ω) := by
  have := hρ.prob
  have := (dat ch E n t).pk_markov hρ
  have h1 := (mΦ.stronglyMeasurable).integral_kernel_prod_right' (κ := (dat ch E n t).pk ρ)
  exact h1.measurable

/-- Value of the test function at a row. -/
def xr (χ : S → ℝ → ℝ) (ω : Dt S E n) (i : Fin n) (v : E) : ℝ := χ (ω.1 i).1 ⟪(ω.1 i).2, v⟫

theorem xr_meas (mχ : Measurable (Function.uncurry χ)) (i : Fin n) : Measurable fun q : Dt S E n × E => xr χ q.1 i q.2 :=
  mχ.comp (by fun_prop : Measurable fun q : Dt S E n × E => ((q.1.1 i).1, ⟪(q.1.1 i).2, q.2⟫))

theorem xr_meas' (mχ : Measurable (Function.uncurry χ)) (i : Fin n) (ω : Dt S E n) : Measurable (xr χ ω i) :=
  mχ.comp (by fun_prop : Measurable fun v : E => ((ω.1 i).1, ⟪(ω.1 i).2, v⟫))

/-- Posterior average at a row. -/
def xa (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ : S → ℝ → ℝ) (ω : Dt S E n) (i : Fin n) : ℝ := ∫ v, xr χ ω i v ∂(dp ch ρ n t ω)

theorem xa_meas (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) (i : Fin n) : Measurable fun ω => xa ch ρ n t χ ω i := dp_avg ch hρ n t (xr_meas mχ i)

theorem xa_bd (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (bχ : ∀ m x, |χ m x| ≤ K) (ω : Dt S E n) (i : Fin n) : |xa ch ρ n t χ ω i| ≤ K := by
  have := (dp_sph ch n t hρ ω).prob
  exact avg_bd fun v => bχ _ _

/-- Posterior covariance of two rows. -/
def xc (ch : Chan π h) (ρ : Measure E) (n : ℕ) (t : ℝ≥0) (χ : S → ℝ → ℝ) (ω : Dt S E n) (i j : Fin n) : ℝ :=
  ∫ v, xr χ ω j v * xr χ ω i v ∂(dp ch ρ n t ω) - xa ch ρ n t χ ω j * xa ch ρ n t χ ω i

theorem xc_meas (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (mχ : Measurable (Function.uncurry χ)) (i j : Fin n) : Measurable fun ω => xc ch ρ n t χ ω i j :=
  (dp_avg ch hρ n t ((xr_meas mχ j).mul (xr_meas mχ i))).sub ((xa_meas ch hρ n t mχ j).mul (xa_meas ch hρ n t mχ i))

theorem xc_bd (ch : Chan π h) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) (bχ : ∀ m x, |χ m x| ≤ K) (ω : Dt S E n) (i j : Fin n) : |xc ch ρ n t χ ω i j| ≤ K * K + K * K := by
  have := (dp_sph ch n t hρ ω).prob
  have b1 := xa_bd (χ := χ) ch hρ n t bχ ω
  have K0 : 0 ≤ K := (abs_nonneg _).trans (b1 i)
  refine (abs_sub _ _).trans (add_le_add (avg_bd fun v => ?_) ?_)
  · rw [abs_mul]; exact mul_le_mul (bχ _ _) (bχ _ _) (abs_nonneg _) K0
  · rw [abs_mul]; exact mul_le_mul (b1 _) (b1 _) (abs_nonneg _) K0

end

variable [Fintype S] [MeasurableSingletonClass S]

/-- **Prediction of a row of the data.** -/
theorem row_pred (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hH : Nice H K) (hp : p ∈ Icc (0:ℝ) 1) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0) (i : Fin (n + 1)),
      ∫ ω, |xa M.chan ρ (n + 1) t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫| ∂(dl M.chan ρ (n + 1) t) ≤ Lm π h χ H p + η + A * ov M.chan ρ n t p := by
  obtain ⟨A, A0, hA⟩ := one_pred M mχ bχ hH hp hη
  refine ⟨A, A0, fun E _ _ _ _ _ ρ hρ n t i => ?_⟩
  have pd := dl_prob M.chan n t hρ
  have pd' := dl_prob M.chan (n + 1) t hρ
  have mG : Measurable fun ω : Dt S E (n + 1) => |xa M.chan ρ (n + 1) t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫| := by
    have m1 := dm_meas M.chan (n + 1) t hρ
    exact ((xa_meas M.chan hρ (n + 1) t mχ i).sub (hH.meas.comp (by fun_prop : Measurable fun ω : Dt S E (n + 1) => ((ω.1 i).1, ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫)))).abs
  have iG : Integrable (fun ω : Dt S E (n + 1) => |xa M.chan ρ (n + 1) t χ ω i - H (ω.1 i).1 ⟪(ω.1 i).2, dm M.chan ρ (n + 1) t ω⟫|) (dl M.chan ρ (n + 1) t) :=
    Integrable.of_bound mG.aestronglyMeasurable (K + K) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (xa_bd M.chan hρ _ t bχ ω i) (hH.bd _ _)))
  obtain ⟨j1, j2⟩ := one_row M.chan n t hρ i iG
    (G' := fun ω y => |∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y) - H y.1 ⟪y.2, mn ((rw1 E M.chan).po (dp M.chan ρ n t ω) y)⟫|)
    ((ins_po M.chan n t hρ i).mono fun q hq => by simp only [xa, xr, dm]; rw [ins_same, hq])
  rw [j2]
  have k := ov_int (p := p) M.chan n t hρ
  refine (integral_mono j1 ((integrable_const (Lm π h χ H p + η)).fun_add (k.const_mul A)) fun ω => hA E _ (dp_sph M.chan n t hρ ω)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (k.const_mul A), integral_const_mul]
  simp [ov]

/-- **Two rows of the data are nearly uncorrelated** under the posterior law. -/
theorem row_cov (M : Margin π h) (mχ : Measurable (Function.uncurry χ)) (bχ : ∀ m x, |χ m x| ≤ K) (hK : 0 ≤ K) (hη : 0 < η) : ∃ A, 0 ≤ A ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ : Measure E), Sph ρ → ∀ (n : ℕ) (t : ℝ≥0) (i j : Fin (n + 1)), i ≠ j →
      ∫ ω, |xc M.chan ρ (n + 1) t χ ω i j| ∂(dl M.chan ρ (n + 1) t) ≤ η + A * ov M.chan ρ n t p := by
  obtain ⟨A, A0, hA⟩ := one_cov (p := p) M mχ bχ hK (show 0 < η / (K + 1) by positivity)
  refine ⟨(K + 1) * A, by positivity, fun E _ _ _ _ _ ρ hρ n t i j hij => ?_⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have pd := dl_prob M.chan n t hρ
  have pd' := dl_prob M.chan (n + 1) t hρ
  have iG : Integrable (fun ω : Dt S E (n + 1) => |xc M.chan ρ (n + 1) t χ ω i (i.succAbove j')|) (dl M.chan ρ (n + 1) t) :=
    Integrable.of_bound (xc_meas M.chan hρ (n + 1) t mχ i _).abs.aestronglyMeasurable (K * K + K * K) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact xc_bd M.chan hρ _ t bχ ω _ _)
  obtain ⟨j1, j2⟩ := one_row M.chan n t hρ i iG
    (G' := fun ω y => |∫ v, xr χ ω j' v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y) - (∫ v, xr χ ω j' v ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)|)
    ((ins_po M.chan n t hρ i).mono fun q hq => by simp only [xc, xa, xr]; rw [ins_same, ins_other, hq])
  rw [j2]
  have k := ov_int (p := p) M.chan n t hρ
  have K1 : 0 < K + 1 := by linarith
  have P (ω : Dt S E n) : ∫ y, |∫ v, xr χ ω j' v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y) - (∫ v, xr χ ω j' v ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)|
      ∂(rk M.chan hρ n t ω) ≤ η + (K + 1) * A * dv (dp M.chan ρ n t ω) p := by
    have a := hA E _ (dp_sph M.chan n t hρ ω) (fun v => (K + 1)⁻¹ * xr χ ω j' v) ((xr_meas' mχ j' ω).const_mul _) fun v => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr K1), inv_mul_le_iff₀ K1]
      exact (bχ _ _).trans (by linarith)
    have e : ∫ y, |∫ v, (K + 1)⁻¹ * xr χ ω j' v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y) - (∫ v, (K + 1)⁻¹ * xr χ ω j' v ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)|
        ∂((rw1 E M.chan).law (dp M.chan ρ n t ω)) = (K + 1)⁻¹ * ∫ y, |∫ v, xr χ ω j' v * χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y) - (∫ v, xr χ ω j' v ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)) * ∫ v, χ y.1 ⟪y.2, v⟫ ∂((rw1 E M.chan).po (dp M.chan ρ n t ω) y)|
        ∂((rw1 E M.chan).law (dp M.chan ρ n t ω)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [mul_assoc]
      rw [integral_const_mul, integral_const_mul, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr K1)]
    rw [e, inv_mul_le_iff₀ K1] at a
    refine a.trans (le_of_eq ?_)
    field_simp
  refine (integral_mono j1 ((integrable_const η).fun_add (k.const_mul ((K + 1) * A))) P).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (k.const_mul _), integral_const_mul]
  simp [ov]
end Full
