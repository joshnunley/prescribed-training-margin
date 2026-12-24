import Full.Ref4
/-! Coupling with the reference law, and comparison of the two matrices. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Points of the source space. -/
abbrev Xs (S : Type) (z : ℝ × ℝ × (ℕ × ℕ)) := Sb S (Ed z.2.2.1) z.2.2.2 × (Fin z.2.2.2 → Ed z.2.2.1)

/-- **The data are close to an image of the reference law.** -/
theorem Smo.cpl_lim [MeasurableEq S] (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) : ∃ b θ : ℝ, 0 < b ∧ 1 / 2 ≤ θ ∧ θ < 1 ∧ ∀ᶠ z in Ft l,
    ∃ Γ : Measure (Xs S z × Xs S z), IsProbabilityMeasure Γ ∧
      Γ.map (fun q => Sp (Tb h h1 p (θ * (l * p / (1 - p)) * z.2.2.2) (sg l p z) q.1)) = Pz h1 h2 p ch (l + ∫ x, x ∂(tau π h h1 h2 p)) b z ∧
      Γ.map Prod.snd = (ar π h h1 h2 p (Ed z.2.2.1) z.2.2.2 √(p / z.2.2.1)).prod (be (Ed z.2.2.1) z.2.2.2) ∧
      ∫⁻ q, cb √(p / z.2.2.1) q.1 q.2 ∂Γ ≤ ENNReal.ofReal (ε * z.2.2.2) := by
  have p1 := hu.mem.2
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨η, η0, η1, hη⟩ : ∃ x > 0, x ≤ 1 ∧ 8 * x ≤ ε := by
    refine ⟨min 1 (ε / 8), by positivity, min_le_left _ _, ?_⟩
    linarith [min_le_right 1 (ε / 8)]
  obtain ⟨b, θ, hb, θ0, θ1, H⟩ := T.g2_z ch hl hu hp (by positivity : 0 < ε * η / 6)
  refine ⟨b, θ, hb, θ0, θ1, ?_⟩
  filter_upwards [H, Zg_ev hl] with z a g
  have := g.nt
  have n0 := g.n0
  have d0 := g.d0
  have r0 := g.r0
  have n1 : (1:ℝ) ≤ z.2.2.2 := by exact_mod_cast g.n1
  have hσ : 0 < sg l p z := div_pos r0 (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨Γ, a1, a2, a3, a4⟩ := T.cpl_ref ch g.sph g.n1 p1 hp hb g.R0 (Real.sqrt_pos.mpr (by positivity : 0 < p / z.2.2.1)) hσ (by linarith) θ1 (by positivity) η0 η1 (by positivity) a
  refine ⟨Γ, a1, a2, a3, a4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have e : 3 * η⁻¹ * (ε * η / 6 * z.2.2.2) = ε / 2 * z.2.2.2 := by field_simp; ring
  rw [e]
  have : η * (z.2.2.2 + 3) ≤ η * (4 * z.2.2.2) := mul_le_mul_of_nonneg_left (by linarith) η0.le
  nlinarith

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem unit_sub {x y : E} (hx : x ≠ 0) : ‖dr x - dr y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : dr x - dr y = ‖x‖⁻¹ • ((x - y) + (‖y‖ - ‖x‖) • dr y) := by
    have h1 := norm_dr y
    rw [sub_smul, h1, sub_add_sub_cancel, smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]; rfl
  rw [e, norm_smul, norm_inv, norm_norm, mul_comm, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr h0.le)
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le y x
  have h3 := mul_le_mul h2 (dr_le y) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- Difference of two projections. -/
theorem prj_sub {u v : E} (hu : ‖u‖ ≤ 1) (w : E) : ‖(w - ⟪w, u⟫ • u) - (w - ⟪w, v⟫ • v)‖ ^ 2 ≤ 2 * ⟪w, u - v⟫ ^ 2 + 2 * (⟪w, v⟫ ^ 2 * ‖u - v‖ ^ 2) := by
  have e : (w - ⟪w, u⟫ • u) - (w - ⟪w, v⟫ • v) = -(⟪w, u - v⟫ • u) - ⟪w, v⟫ • (u - v) := by rw [inner_sub_right]; module
  have h1 := norm_sub_le (-(⟪w, u - v⟫ • u)) (⟪w, v⟫ • (u - v))
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 := mul_le_of_le_one_right (abs_nonneg ⟪w, u - v⟫) hu
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add h2 le_rfl)) 2
  rw [e]
  refine h3.trans ?_
  have h4 : (|⟪w, v⟫| * ‖u - v‖) ^ 2 = ⟪w, v⟫ ^ 2 * ‖u - v‖ ^ 2 := by rw [mul_pow, sq_abs]
  rw [← h4, ← sq_abs ⟪w, u - v⟫]
  nlinarith [sq_nonneg (|⟪w, u - v⟫| - |⟪w, v⟫| * ‖u - v‖)]

theorem prj_le {u : E} (hu : ‖u‖ ≤ 1) (w : E) : ‖w - ⟪w, u⟫ • u‖ ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h1 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ⟪w, u⟫), sq_nonneg ⟪w, u⟫]

theorem prj_rows {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (w : Fin n → E) : ∑ i, ‖(w i - ⟪w i, u⟫ • u) - (w i - ⟪w i, v⟫ • v)‖ ^ 2 ≤ 4 * (‖rm w‖ ^ 2 * ‖u - v‖ ^ 2) := by
  refine (Finset.sum_le_sum fun i _ => prj_sub hu (w i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := rm_sum w (u - v)
  have h2 := (rm_sum w v).trans (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv))
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u - v‖)
  linarith

/-- Matrix with margins `z` along `u` and the combination `f` of the other part scaled by `s`. -/
def Mt (u : E) (z f : Fin n → ℝ) (s : ℝ) (w : Fin n → E) (i : Fin n) : E := rwz u (z i) (Th s u f w i)

theorem Mt_eq {u : E} (hu : ‖u‖ = 1) (z f : Fin n → ℝ) (s : ℝ) (w : Fin n → E) (i : Fin n) : Mt u z f s w i = z i • u + (w i - ⟪w i, u⟫ • u) - ((1 - s) * f i) • gv u f w := by
  have e : ⟪gv u f w, u⟫ = 0 := by
    rw [gv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  rw [Mt, rwz, Th, inner_sub_left, real_inner_smul_left, e]; module

theorem five_sq (a b c d e : E) : ‖a + b + c + d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have h1 : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖b‖ - ‖e‖),
    sq_nonneg (‖c‖ - ‖d‖), sq_nonneg (‖c‖ - ‖e‖), sq_nonneg (‖d‖ - ‖e‖)]

/-- The combination `f` of the part orthogonal to `u`, for two matrices, directions and combinations. -/
theorem gv_sub {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (f g : Fin n → ℝ) (hg : ∑ i, g i ^ 2 ≤ 1) (hf : ∑ i, f i ^ 2 ≤ 1) (w w' : Fin n → E) :
    ‖gv u f w - gv v g w'‖ ^ 2 ≤ 3 * (∑ i, ‖w i - w' i‖ ^ 2 + ‖rm w'‖ ^ 2 * ∑ i, (f i - g i) ^ 2 + 4 * (‖rm w'‖ ^ 2 * ‖u - v‖ ^ 2)) := by
  have hl (a b : E) : (a + b) - ⟪a + b, u⟫ • u = (a - ⟪a, u⟫ • u) + (b - ⟪b, u⟫ • u) := by rw [inner_add_left]; module
  set a := ∑ i, f i • (w i - w' i) with ha
  set b := ∑ i, (f i - g i) • w' i with hb
  set d := ∑ i, g i • w' i with hd
  have e1 : ∑ i, f i • w i = a + (b + d) := by
    rw [ha, hb, hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by module
  have e2 : gv u f w - gv v g w' = (a - ⟪a, u⟫ • u) + (b - ⟪b, u⟫ • u) + ((d - ⟪d, u⟫ • u) - (d - ⟪d, v⟫ • v)) := by
    rw [gv, gv, e1, hl, hl]; abel
  have n1 : ‖a - ⟪a, u⟫ • u‖ ^ 2 ≤ ∑ i, ‖w i - w' i‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (prj_le hu a) 2).trans ?_
    have h1 : ‖a‖ ≤ ∑ i, |f i| * ‖w i - w' i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |f i|) fun i => ‖w i - w' i‖
    simp only [sq_abs] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) hf))
  have n2 : ‖b - ⟪b, u⟫ • u‖ ^ 2 ≤ ‖rm w'‖ ^ 2 * ∑ i, (f i - g i) ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (prj_le hu b) 2).trans (comb_norm _ _)
  have n3 : ‖d‖ ^ 2 ≤ ‖rm w'‖ ^ 2 := (comb_norm _ _).trans (mul_le_of_le_one_right (sq_nonneg _) hg)
  have n4 : ‖(d - ⟪d, u⟫ • u) - (d - ⟪d, v⟫ • v)‖ ^ 2 ≤ 4 * (‖rm w'‖ ^ 2 * ‖u - v‖ ^ 2) := by
    refine (prj_sub hu d).trans ?_
    have a1 : ⟪d, u - v⟫ ^ 2 ≤ ‖d‖ ^ 2 * ‖u - v‖ ^ 2 := by rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have a2 : ⟪d, v⟫ ^ 2 ≤ ‖d‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)) 2
    have a3 := mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖u - v‖)
    have a4 := mul_le_mul_of_nonneg_right n3 (sq_nonneg ‖u - v‖)
    linarith
  rw [e2]
  have h5 := (norm_add_le ((a - ⟪a, u⟫ • u) + (b - ⟪b, u⟫ • u)) ((d - ⟪d, u⟫ • u) - (d - ⟪d, v⟫ • v))).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
  have h6 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  refine (h6 _ _ _).trans ?_
  linarith

/-- **Distance of two such matrices.** -/
theorem Mt_sub {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z z' f g : Fin n → ℝ) (hf : ∑ i, f i ^ 2 ≤ 1) (hg : ∑ i, g i ^ 2 ≤ 1) (w w' : Fin n → E) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∑ i, ‖Mt u z f s w i - Mt v z' g 0 w' i‖ ^ 2 ≤ 100 * (∑ i, (z i - z' i) ^ 2 + ‖u - v‖ ^ 2 * ∑ i, z' i ^ 2 + ∑ i, ‖w i - w' i‖ ^ 2 +
      ‖rm w'‖ ^ 2 * (s ^ 2 + ‖u - v‖ ^ 2 + ∑ i, (f i - g i) ^ 2)) := by
  set G := gv u f w with hG
  set G' := gv v g w' with hG'
  set O := ‖rm w'‖ ^ 2 with hO
  have O0 : 0 ≤ O := sq_nonneg _
  set D := ∑ i, ‖w i - w' i‖ ^ 2 with hD
  set F := ∑ i, (f i - g i) ^ 2 with hF
  have k1 := gv_sub hu.le hv.le f g hg hf w w'
  have k2 : ‖G'‖ ^ 2 ≤ O := (pow_le_pow_left₀ (norm_nonneg _) (prj_le hv.le _) 2).trans ((comb_norm _ _).trans (mul_le_of_le_one_right (sq_nonneg _) hg))
  have k3 := prj_rows hu.le hv.le w'
  have e (i : Fin n) : Mt u z f s w i - Mt v z' g 0 w' i = (z i • u - z' i • v) + ((w i - w' i) - ⟪w i - w' i, u⟫ • u) + ((w' i - ⟪w' i, u⟫ • u) - (w' i - ⟪w' i, v⟫ • v))
      + (-(1 - s) * f i) • (G - G') + (s * f i - (f i - g i)) • G' := by
    rw [Mt_eq hu, Mt_eq hv, inner_sub_left, ← hG, ← hG']; module
  have b1 (i : Fin n) : ‖z i • u - z' i • v‖ ^ 2 ≤ 2 * (z i - z' i) ^ 2 + 2 * (z' i ^ 2 * ‖u - v‖ ^ 2) := by
    have e1 : z i • u - z' i • v = (z i - z' i) • u + z' i • (u - v) := by module
    have h1 := norm_add_le ((z i - z' i) • u) (z' i • (u - v))
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    rw [e1, ← sq_abs (z i - z' i), ← sq_abs (z' i), ← mul_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (|z i - z' i| - |z' i| * ‖u - v‖)]
  have b4 (i : Fin n) : ‖(-(1 - s) * f i) • (G - G')‖ ^ 2 ≤ f i ^ 2 * ‖G - G'‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have b5 (i : Fin n) : ‖(s * f i - (f i - g i)) • G'‖ ^ 2 ≤ (2 * s ^ 2 * f i ^ 2 + 2 * (f i - g i) ^ 2) * O := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul ?_ k2 (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (s * f i + (f i - g i))]
  have tot : ∑ i, ‖Mt u z f s w i - Mt v z' g 0 w' i‖ ^ 2 ≤ ∑ i, 5 * ((2 * (z i - z' i) ^ 2 + 2 * (z' i ^ 2 * ‖u - v‖ ^ 2)) + ‖w i - w' i‖ ^ 2 + ‖(w' i - ⟪w' i, u⟫ • u) - (w' i - ⟪w' i, v⟫ • v)‖ ^ 2
      + f i ^ 2 * ‖G - G'‖ ^ 2 + (2 * s ^ 2 * f i ^ 2 + 2 * (f i - g i) ^ 2) * O) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e i]
    refine (five_sq _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have b2 := pow_le_pow_left₀ (norm_nonneg _) (prj_le hu.le (w i - w' i)) 2
    exact add_le_add (add_le_add (add_le_add (add_le_add (b1 i) b2) le_rfl) (b4 i)) (b5 i)
  refine tot.trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have F0 : 0 ≤ F := Finset.sum_nonneg fun i _ => sq_nonneg _
  have D0 : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  have f0 : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have c1 : (∑ i, f i ^ 2) * ‖G - G'‖ ^ 2 ≤ 3 * (D + O * F + 4 * (O * ‖u - v‖ ^ 2)) := (mul_le_of_le_one_left (sq_nonneg _) hf).trans k1
  have c2 : (2 * s ^ 2 * ∑ i, f i ^ 2 + 2 * F) * O ≤ (2 * s ^ 2 + 2 * F) * O := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_of_le_one_right (sq_nonneg s) hf]) O0
  have z0 : 0 ≤ ∑ i, (z i - z' i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have z1 : 0 ≤ ‖u - v‖ ^ 2 * ∑ i, z' i ^ 2 := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have o1 : 0 ≤ O * ‖u - v‖ ^ 2 := by positivity
  have o2 : 0 ≤ O * F := by positivity
  have o3 : 0 ≤ O * s ^ 2 := by positivity
  linarith
end
end Full
