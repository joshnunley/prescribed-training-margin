import Full.Fin2
/-! The data and the reference matrix on the good event. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Pieces of the cost. -/
theorem cb_pieces {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) {q q' : Sb S E n × (Fin n → E)} (H : cb a q q' ≤ ENNReal.ofReal A) :
    ‖q.1.1 - q'.1.1‖ ^ 2 ≤ a ^ 2 * A ∧ ∑ i, dc (q.1.2.1 i) (q'.1.2.1 i) ≤ ENNReal.ofReal A ∧ ∑ i, ‖q.2 i - q'.2 i‖ ^ 2 ≤ A := by
  unfold cb at H
  refine ⟨?_, (le_self_add.trans le_add_self).trans (le_self_add.trans H), ?_⟩
  · have h1 : sqE (a⁻¹ • q.1.1) (a⁻¹ • q'.1.1) ≤ ENNReal.ofReal A := le_self_add.trans (le_self_add.trans H)
    rw [sqE, ENNReal.ofReal_le_ofReal_iff hA, ← smul_sub, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg ha.le, inv_pow, inv_mul_le_iff₀ (by positivity)] at h1
    exact h1
  · have h1 : sqM q.2 q'.2 ≤ ENNReal.ofReal A := le_add_self.trans H
    simp only [sqM, sqE] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ENNReal.ofReal_le_ofReal_iff hA] at h1
    exact h1

/-- Rows of the reference matrix. -/
def Xr (h h1 : S → ℝ → ℝ) (p : ℝ) (q : Sb S E n × (Fin n → E)) (i : Fin n) : E :=
  Mt (dr q.1.1) (fun i => (q.1.2.1 i).2) (unv fun i => ks h h1 p (q.1.2.1 i).1 (√p * (q.1.2.1 i).2)) 0 q.2 i

/-- The data are close to the reference: rows, axis and marks. -/
structure Nr (h h1 : S → ℝ → ℝ) (p ε : ℝ) (ω : Dt S E n) (e : E) (q : Sb S E n × (Fin n → E)) : Prop where
  rows : ∑ i, ‖(ω.1 i).2 - Xr h h1 p q i‖ ^ 2 ≤ ε * n
  axis : ‖e - dr q.1.1‖ ^ 2 ≤ ε
  marks : ∃ N : Finset (Fin n), (∀ i, i ∉ N → (ω.1 i).1 = (q.1.2.1 i).1) ∧ (N.card : ℝ) ≤ ε * n

theorem Tb_rows {a σ : ℝ} {b : Sb S E n} (hb : b ∈ Gd h h1 p a) (w : Fin n → E) (i : Fin n) :
    (((Sp (Tb h h1 p a σ (b, w))).1.1 i).2) = Mt (dr b.1) (fun i => (b.2.1 i).2) (unv (kvb h h1 p b)) σ w i := by
  classical
  simp only [Sp, Tb, if_pos hb]; rfl

/-- Constant in the distance bound. -/
def Qc (p l T B K a0 : ℝ) : ℝ := 100 * (8 * T ^ 2 / p + 16 * B / l + 1 + B * (1 + 16 / l + 8 * K ^ 2 * (B + 4) / a0))

theorem good_near {K a σ θ a0 τ δ T B d : ℝ} (hk : ∀ m, BL (ks h h1 p m) K K) (hp : 0 < p) (hl : 0 < l) (hn : 0 < n) (hd : 0 < d) (low : l / 2 * n ≤ d) (ha : 0 < a) (ha2 : a ^ 2 = p / d)
    (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (hσ : σ ^ 2 ≤ τ) (hθ : 1 / 2 ≤ θ) (ha0 : 0 < a0) (τ0 : 0 < τ) (τp : τ ≤ p / 2) (τl : τ < l / 4) (B0 : 0 ≤ B)
    {q q' : Sb S E n × (Fin n → E)} (H1 : cb a q q' ≤ ENNReal.ofReal (τ * n)) (H2 : |‖q.1.1‖ ^ 2 - p| ≤ τ) (H3 : q.1 ∈ Gd h h1 p (θ * a0 * n)) (H4 : ‖rm q'.2‖ ^ 2 ≤ B * n)
    (H5 : ∑ i, (q'.1.2.1 i).2 ^ 2 ≤ B * n) (H6 : ∑ i, tsq T (√p * (q.1.2.1 i).2) ≤ δ * n) (H7 : ∑ i, tsq T (√p * (q'.1.2.1 i).2) ≤ δ * n) :
    ∑ i, ‖((Sp (Tb h h1 p (θ * a0 * n) σ q)).1.1 i).2 - Xr h h1 p q' i‖ ^ 2 ≤ (800 * δ / p + Qc p l T B K a0 * τ) * n ∧ ‖dr q.1.1 - dr q'.1.1‖ ^ 2 ≤ 16 * τ / l ∧
      ∃ N : Finset (Fin n), (∀ i, i ∉ N → (q.1.2.1 i).1 = (q'.1.2.1 i).1) ∧ (N.card : ℝ) ≤ τ * n := by
  obtain ⟨b, w⟩ := q
  obtain ⟨b', w'⟩ := q'
  simp only at H2 H3 H4 H5 H6 H7 ⊢
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨c1, c2, c3⟩ := cb_pieces ha (by positivity : 0 ≤ τ * n) H1
  simp only at c1 c2 c3
  obtain ⟨N, hN, cN⟩ := card_dc _ _ (by positivity : 0 ≤ τ * n) c2
  have x1 : ‖b.1 - b'.1‖ ^ 2 ≤ 2 * τ * p / l := by
    refine c1.trans ?_
    rw [ha2, div_mul_eq_mul_div, div_le_div_iff₀ hd hl]
    have := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2 * τ * p)
    linarith
  have x2 : p / 2 ≤ ‖b.1‖ ^ 2 := by linarith [(abs_le.mp H2).1]
  have hx : b.1 ≠ 0 := H3.1
  have hx' : b'.1 ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at x1
    have h3 : 2 * τ * p / l < p / 2 := by rw [div_lt_div_iff₀ hl two_pos]; nlinarith
    linarith
  have hu := dr_norm hx
  have hv := dr_norm hx'
  have x3 : ‖dr b.1 - dr b'.1‖ ^ 2 ≤ 16 * τ / l := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (unit_sub (y := b'.1) hx) 2
    rw [div_pow, mul_pow] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc 2 ^ 2 * ‖b.1 - b'.1‖ ^ 2 ≤ 2 ^ 2 * (2 * τ * p / l) := mul_le_mul_of_nonneg_left x1 (by norm_num)
      _ = 16 * τ / l * (p / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left x2 (by positivity)
  refine ⟨?_, x3, N, fun i hi => congrArg Prod.fst (hN i hi), cN⟩
  have s2 : θ * a0 * n ≤ ∑ i, kvb h h1 p b i ^ 2 := H3.2
  have s3 : a0 / 2 * n ≤ ∑ i, kvb h h1 p b i ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ n0.le) s2
    have := mul_le_mul_of_nonneg_right hθ ha0.le
    linarith
  have s4 : 0 < ∑ i, kvb h h1 p b i ^ 2 := lt_of_lt_of_le (by positivity) s3
  have f1 := mis_ks hk (M := fun i => (b.2.1 i).1) (M' := fun i => (b'.2.1 i).1) (z := fun i => (b.2.1 i).2) (z' := fun i => (b'.2.1 i).2) (fun i hi => ⟨congrArg Prod.fst (hN i hi), congrArg Prod.snd (hN i hi)⟩)
    hp.le (norm_nonneg b.1) H2 cN H5
  have f2 := unv_sub (kvb h h1 p b) (fun i => ks h h1 p (b'.2.1 i).1 (√p * (b'.2.1 i).2)) s4
  have f3 : ∑ i, (unv (kvb h h1 p b) i - unv (fun i => ks h h1 p (b'.2.1 i).1 (√p * (b'.2.1 i).2)) i) ^ 2 ≤ 8 * K ^ 2 * (B + 4) / a0 * τ := by
    refine f2.trans ?_
    rw [div_le_iff₀ s4]
    calc _ ≤ 4 * (K ^ 2 * (τ * (B * n) + 4 * (τ * n))) := mul_le_mul_of_nonneg_left f1 (by norm_num)
      _ = 8 * K ^ 2 * (B + 4) / a0 * τ * (a0 / 2 * n) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s3 (by positivity)
  have z1 := mis_sq (z := fun i => (b.2.1 i).2) (z' := fun i => (b'.2.1 i).2) (fun i hi => congrArg Prod.snd (hN i hi)) hp cN H6 H7
  simp_rw [Tb_rows H3]
  refine (Mt_sub hu hv (fun i => (b.2.1 i).2) (fun i => (b'.2.1 i).2) _ _ (unv_le _) (unv_le _) w w' s0 s1).trans ?_
  have z2 : ‖dr b.1 - dr b'.1‖ ^ 2 * ∑ i, (b'.2.1 i).2 ^ 2 ≤ 16 * τ / l * (B * n) := mul_le_mul x3 H5 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
  have z3 : ‖rm w'‖ ^ 2 * (σ ^ 2 + ‖dr b.1 - dr b'.1‖ ^ 2 + ∑ i, (unv (kvb h h1 p b) i - unv (fun i => ks h h1 p (b'.2.1 i).1 (√p * (b'.2.1 i).2)) i) ^ 2) ≤
      B * n * (τ + 16 * τ / l + 8 * K ^ 2 * (B + 4) / a0 * τ) :=
    mul_le_mul H4 (add_le_add (add_le_add hσ x3) f3) (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)) (by positivity)
  have e : (800 * δ / p + Qc p l T B K a0 * τ) * n = 100 * ((8 * T ^ 2 * (τ * n) + 8 * (δ * n)) / p + 16 * τ / l * (B * n) + τ * n + B * n * (τ + 16 * τ / l + 8 * K ^ 2 * (B + 4) / a0 * τ)) := by
    rw [Qc]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add z1 z2) c3) z3) (by norm_num)
end Full
