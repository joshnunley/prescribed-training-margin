import Full.Gi9
/-! **Row prediction for the experiment**, `p > 0`: the weighted average of `χ(M_i, G_i) - k(M_i, z_{e,i})` vanishes in probability. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h χ H k θ : S → ℝ → ℝ} {p l η K : ℝ} {d n : ℕ}

/-- On the good events the orientation is the sign of the axis. -/
theorem og_sg (ch : Chan π h) {t : ℝ≥0} {b0 : Ed d} {ε1 ε2 : ℝ} {x : Dt S (Ed d) n × Ed d} (H : Ga ch p t b0 ε1 x) {v : Ed d} (hv : ‖v‖ = 1) (H2 : |⟪v, es ch d n t x.1⟫ - √p| ≤ ε2) (h2 : √ε1 + ε2 < √p) :
    og π h (ax ch d n (nz x)) v = sga ch d n t b0 x • v := by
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
  have k2 := abs_le.mp k1
  by_cases hS : Sy π h
  · rcases eq_or_eq_neg_of_abs_eq s1 with h1 | h1
    · rw [h1, one_mul] at k2
      rw [h1, one_smul, og, if_neg fun hh => by linarith [hh.2]]
    · rw [h1, neg_one_mul] at k2
      rw [h1, neg_one_smul, og, if_pos ⟨hS, by linarith⟩]
  · have : s = 1 := by rw [hs, sga, if_neg hS]
    rw [this, one_smul, og_asym hS]

/-- Distance between the signed posterior mean and the multiple `√p` of the axis. -/
theorem ax_dist (ch : Chan π h) [Nontrivial (Ed d)] (hp : 0 < p) (p1 : p ≤ 1) {t : ℝ≥0} {b0 : Ed d} {ε1 D : ℝ} {x : Dt S (Ed d) n × Ed d} (H : Ga ch p t b0 ε1 x) (hD : dv (dp ch (sphU (Ed d)) n t x.1) p ≤ D) :
    ‖sga ch d n t b0 x • dm ch (sphU (Ed d)) n t x.1 - √p • ax ch d n (nz x)‖ ≤ D / √p + √ε1 := by
  have hρ := sphU_sph (E := Ed d)
  have s0 := Real.sqrt_pos.mpr hp
  set a := ax ch d n (nz x)
  set s := sga ch d n t b0 x
  set y := dm ch (sphU (Ed d)) n t x.1 with hy
  have s1 : |s| = 1 := sga_abs ch t b0 x
  have ey : y = ‖y‖ • es ch d n t x.1 := by
    rw [es, dr, ← hy]
    by_cases h0 : y = 0
    · simp [h0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
  have ne : ‖es ch d n t x.1‖ ≤ 1 := dr_le _
  have n1 : |‖y‖ - √p| ≤ D / √p := by
    have h1 := ((dp_sph ch n t hρ x.1).ball.mn_dv p).trans hD
    have e : ‖y‖ ^ 2 - p = (‖y‖ - √p) * (‖y‖ + √p) := by
      have := Real.sq_sqrt hp.le
      ring_nf; rw [this]
    have h2 : |‖y‖ ^ 2 - p| ≤ D := h1
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ‖y‖ + √p)] at h2
    rw [le_div_iff₀ s0]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (abs_nonneg _)).trans h2
  have e : s • y - √p • a = (s * (‖y‖ - √p)) • es ch d n t x.1 + √p • (s • es ch d n t x.1 - a) := by
    conv_lhs => rw [ey]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, s1, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ne).trans n1
  · rw [norm_smul, Real.norm_of_nonneg s0.le, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr p1)).trans (Real.le_sqrt_of_sq_le H.near)

/-- The reflected test for a negative sign. -/
def sgf (s : ℝ) (χ : S → ℝ → ℝ) : S → ℝ → ℝ := fun m x => χ m (s * x)

theorem sgf_one (χ : S → ℝ → ℝ) : sgf 1 χ = χ := by funext m x; rw [sgf, one_mul]
theorem sgf_neg (χ : S → ℝ → ℝ) : sgf (-1) χ = ngf χ := by funext m x; rw [sgf, neg_one_mul]; rfl

/-- **The row prediction on the good events.** -/
theorem det_row (ch : Chan π h) [Nontrivial (Ed d)] (hn : 0 < n) (hp : 0 < p) (p1 : p ≤ 1) (hK : 0 ≤ K) (bχ : ∀ m x, |χ m x| ≤ K) (bk : ∀ m y, |k m y| ≤ K) {A A' η P B D ε ε1 ε2 : ℝ}
    (hA : ∀ m y y', |H m y - H m y'| ≤ η + A * |y - y'|) (hA' : ∀ m y y', |θ m y - θ m y'| ≤ η + A' * |y - y'|) (A0 : 0 ≤ A) (A0' : 0 ≤ A') (near : ∀ m y, |H m y - k m (y / √p)| ≤ 2 * K * θ m y)
    {t : ℝ≥0} {b0 : Ed d} {x : Dt S (Ed d) n × Ed d} {v : Ed d} {c : Fin n → ℝ} (hc : ∑ i, c i ^ 2 ≤ n) (g1 : Ga ch p t b0 ε1 x) (hv : ‖v‖ = 1) (g2 : |⟪v, es ch d n t x.1⟫ - √p| ≤ ε2) (h2 : √ε1 + ε2 < √p)
    (g3 : dv (dp ch (sphU (Ed d)) n t x.1) p ≤ D) (g4 : ‖rm fun i => (x.1.1 i).2‖ ^ 2 ≤ B * n)
    (g5 : fa1 ch (sphU (Ed d)) n t (sgf (sga ch d n t b0 x) χ) c x.1 v ^ 2 ≤ ε ^ 2) (hε : 0 ≤ ε)
    (g6 : Pf ch (sphU (Ed d)) n t (sgf (sga ch d n t b0 x) χ) (sgf (sga ch d n t b0 x) H) x.1 ≤ P) (g7 : Pf ch (sphU (Ed d)) n t (fun _ _ => 0) (sgf (sga ch d n t b0 x) θ) x.1 ≤ P) :
    |(∑ i, c i * (χ (x.1.1 i).1 ⟪(x.1.1 i).2, og π h (ax ch d n (nz x)) v⟫ - k (x.1.1 i).1 ⟪(x.1.1 i).2, ax ch d n (nz x)⟫)) / n| ≤
      ε + √(2 * K * (P + (η + A * (√B * (D / √p + √ε1))) + 2 * K * (P + (η + A' * (√B * (D / √p + √ε1)))))) := by
  have hρ := sphU_sph (E := Ed d)
  have hD := ax_dist ch hp p1 g1 g3
  rw [og_sg ch g1 hv g2 h2]
  set a := ax ch d n (nz x)
  set s := sga ch d n t b0 x
  have bχ' : ∀ m x, |sgf s χ m x| ≤ K := fun m x => bχ _ _
  have e : (∑ i, c i * (χ (x.1.1 i).1 ⟪(x.1.1 i).2, s • v⟫ - k (x.1.1 i).1 ⟪(x.1.1 i).2, a⟫)) / n =
      fa1 ch (sphU (Ed d)) n t (sgf s χ) c x.1 v + (∑ i, c i * (xa ch (sphU (Ed d)) n t (sgf s χ) x.1 i - k (x.1.1 i).1 ⟪(x.1.1 i).2, a⟫)) / n := by
    rw [fa1, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, xr, sgf]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (abs_le_of_sq_le_sq g5 hε) ?_)
  have z0 (i : Fin n) : xa ch (sphU (Ed d)) n t (fun _ _ => 0) x.1 i = 0 := by simp [xa, xr]
  have g7' : (∑ i, |0 - θ (x.1.1 i).1 (s * ⟪(x.1.1 i).2, dm ch (sphU (Ed d)) n t x.1⟫)|) / n ≤ P := by
    have := g7; unfold Pf at this; simp only [z0] at this; exact this
  have W := f3_bd (H := H) (k := k) (θ := θ) hn g4 (w := a) (s := s) hK hA hA' A0 A0' near hp g6 g7'
  refine wres_bd hn hc (fun i => (abs_sub _ _).trans ?_) (W.trans ?_)
  · linarith [xa_bd ch hρ n t bχ' x.1 i, bk (x.1.1 i).1 ⟪(x.1.1 i).2, a⟫]
  · gcongr
end Full
