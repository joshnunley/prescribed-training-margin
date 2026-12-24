import Full.Un3
import Full.Data
/-! **The chain of rows**: the loss of a wrong model summed over the sample. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f s g : ℝ → ℝ} {v w : E} {ρ : Measure E}

/-- Likelihood of the signed rows. -/
def pfm (f : ℝ → ℝ) {m : ℕ} (x : Fin m → E) (v : E) : ℝ := ∏ i, f ⟪x i, v⟫

theorem pfm_meas (mf : Measurable f) (m : ℕ) : Measurable (Function.uncurry (pfm (E := E) f (m := m))) := by
  unfold pfm Function.uncurry
  exact Finset.measurable_fun_prod _ fun i _ => by fun_prop

theorem pfm_snoc {m : ℕ} (x : Fin (m + 1) → E) (v : E) : pfm f x v = pfm f (fun i => x (Fin.succAbove (Fin.last m) i)) v * f ⟪x (Fin.last m), v⟫ := by
  unfold pfm; rw [Fin.prod_univ_castSucc]; simp only [Fin.succAbove_last]

/-- `m` rows without marks as an experiment. -/
def rxs (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : Dns f) (m : ℕ) : Ex E :=
  ((un E).fam (rx E D) m).pull (Measure.pi fun _ : Fin m => stdGaussian E) (fun x => (x, ()))
    ⟨by fun_prop, by
      change _ = (Measure.pi fun _ : Fin m => stdGaussian E).prod (Measure.dirac ())
      rw [Measure.prod_dirac]; rfl⟩ (pfm f) fun x v => by
        change pfm f x v = pfm f x v * 1
        rw [mul_one]

theorem Bdd.pfm (S : Bdd s) (m : ℕ) : ∃ c C : ℝ, 0 < c ∧ ∀ (x : Fin m → E) v, c ≤ pfm s x v ∧ pfm s x v ≤ C := by
  obtain ⟨c, C, c0, h⟩ := S.bd
  refine ⟨c ^ m, C ^ m, pow_pos c0 m, fun x v => ⟨?_, ?_⟩⟩
  · unfold Full.pfm; simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => c) (g := fun i => s ⟪x i, v⟫) (fun _ _ => c0.le) fun i _ => (h _).1
  · unfold Full.pfm; simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin m => s ⟪x i, v⟫) (g := fun _ => C) (fun i _ => (S.pos _).le) fun i _ => (h _).2

/-- Relative entropy of the first `m` rows under the true model from the working model. -/
def an (ρ : Measure E) (f s : ℝ → ℝ) (m : ℕ) : ℝ := ∫ x : Fin m → E, lrt (∫ v, pfm f x v ∂ρ) (∫ v, pfm s x v ∂ρ) ∂(Measure.pi fun _ : Fin m => stdGaussian E)

/-- **One step for the sample.** -/
theorem an_step (D : Dns f) (S : Bdd s) (hρ : Sph ρ) {m : ℕ} {w : (Fin m → E) → E} (mw : Measurable w) (w2 : ∀ x, ‖w x‖ ≤ 2) (hw : ∀ x, m1d s * ∫ v, pfm s x v * ⟪v, w x⟫ ∂ρ ≤ 0) {t : ℝ} (ht : 0 < t) :
    m1d f * ∫ x : Fin m → E, ∫ v, pfm f x v * ⟪v, w x⟫ ∂ρ ∂(Measure.pi fun _ : Fin m => stdGaussian E) ≤ 4 * t * (2 + m2d f + m2d s) + (2 * t)⁻¹ * (an ρ f s (m + 1) - an ρ f s m) := by
  have := hρ.prob
  obtain ⟨c, C, c0, hc⟩ := S.pfm (E := E) m
  have h := one_step (rxs E D m) D S hρ (κ := pfm s) (pfm_meas S.meas m) c0 hc mw w2 hw ht
  have M := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussian E) (Fin.last m)
  have M' := (Measure.measurePreserving_swap (μ := stdGaussian E) (ν := Measure.pi fun _ : Fin m => stdGaussian E)).comp M
  have e : an ρ f s (m + 1) = ∫ q : (Fin m → E) × E, lrt (∫ v, pfm f q.1 v * f ⟪q.2, v⟫ ∂ρ) (∫ v, pfm s q.1 v * s ⟪q.2, v⟫ ∂ρ) ∂((Measure.pi fun _ : Fin m => stdGaussian E).prod (stdGaussian E)) := by
    have h1 : MeasurableEmbedding (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) (Fin.last m)) := MeasurableEquiv.prodComm.measurableEmbedding.comp (MeasurableEquiv.measurableEmbedding _)
    rw [← M'.integral_comp h1, an]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pfm_snoc]; rfl
  rw [e]
  exact h

/-- The relative entropy increases with the number of rows. -/
theorem an_mono (D : Dns f) (S : Bdd s) (hρ : Sph ρ) (m : ℕ) : an ρ f s m ≤ an ρ f s (m + 1) := by
  by_contra! h
  set K := 4 * (2 + m2d f + m2d s) with hK
  have K0 : 0 < K := by have := D.m2_nn; have := S.dns.m2_nn; positivity
  set δ := an ρ f s m - an ρ f s (m + 1) with hδ
  have δ0 : 0 < δ := sub_pos.mpr h
  have key (t : ℝ) (ht : 0 < t) : δ ≤ 2 * t ^ 2 * K := by
    have := an_step D S hρ (m := m) (w := fun _ => 0) measurable_const (by simp) (by simp) ht
    simp only [inner_zero_right, mul_zero, integral_zero] at this
    have h2 : (2 * t)⁻¹ * δ ≤ t * K := by rw [hδ, hK]; linarith
    rw [inv_mul_le_iff₀ (by positivity)] at h2
    linarith
  have := key (√(δ / (4 * K))) (by positivity)
  rw [Real.sq_sqrt (by positivity)] at this
  have e : 2 * (δ / (4 * K)) * K = δ / 2 := by field_simp; ring
  linarith

/-- The log sum inequality. -/
theorem lsum_le [IsProbabilityMeasure ρ] {L K : E → ℝ} (iL : Integrable L ρ) (L0 : ∀ v, 0 ≤ L v) (iK : Integrable K ρ) (K0 : ∀ v, 0 < K v) (KK : 0 < ∫ v, K v ∂ρ) (iH : Integrable (fun v => lrt (L v) (K v)) ρ) :
    lrt (∫ v, L v ∂ρ) (∫ v, K v ∂ρ) ≤ ∫ v, lrt (L v) (K v) ∂ρ := by
  rcases (integral_nonneg L0 : 0 ≤ ∫ v, L v ∂ρ).eq_or_lt with h | h
  · have z := (integral_eq_zero_iff_of_nonneg L0 iL).mp h.symm
    have z2 : ∫ v, lrt (L v) (K v) ∂ρ = 0 := integral_eq_zero_of_ae (z.mono fun v hv => by simp only [hv, Pi.zero_apply, lrt, zero_mul])
    rw [← h, z2, lrt, zero_mul]
  · set A := ∫ v, L v ∂ρ
    set B := ∫ v, K v ∂ρ
    have pt (v : E) : L v * (Real.log A - Real.log B) + L v - A / B * K v ≤ lrt (L v) (K v) := by
      rcases (L0 v).eq_or_lt with l | l
      · rw [← l]; simp only [lrt, zero_mul, zero_add, zero_sub]
        have := K0 v; exact neg_nonpos.mpr (by positivity)
      · have q := Real.log_le_sub_one_of_pos (show 0 < A / B * K v / L v by have := K0 v; positivity)
        rw [Real.log_div (by have := K0 v; positivity) l.ne', Real.log_mul (by positivity) (K0 v).ne', Real.log_div h.ne' KK.ne'] at q
        have q2 := mul_le_mul_of_nonneg_left q l.le
        have e : L v * (A / B * K v / L v - 1) = A / B * K v - L v := by field_simp
        rw [e] at q2
        unfold lrt; linarith
    have i1 : Integrable (fun v => L v * (Real.log A - Real.log B) + L v) ρ := (iL.mul_const _).add iL
    have := integral_mono (i1.sub (iK.const_mul (A / B))) iH pt
    simp only [Pi.sub_apply] at this
    rw [integral_sub i1 (iK.const_mul _), integral_add (iL.mul_const _) iL, integral_mul_const, integral_const_mul] at this
    change A * _ + A - A / B * B ≤ _ at this
    rw [div_mul_cancel₀ _ KK.ne'] at this
    have e : lrt A B = A * (Real.log A - Real.log B) := rfl
    linarith

/-- The relative entropy of `m` rows with a fixed direction. -/
theorem lrt_pfm (D : Dns f) (S : Bdd s) (hv : ‖v‖ = 1) (m : ℕ) : Integrable (fun x : Fin m → E => lrt (pfm f x v) (pfm s x v)) (Measure.pi fun _ : Fin m => stdGaussian E) ∧
    ∫ x : Fin m → E, lrt (pfm f x v) (pfm s x v) ∂(Measure.pi fun _ : Fin m => stdGaussian E) = m * rel f s := by
  have M := ip_mp hv
  set h : ℝ → ℝ := fun x => f x * (Real.log (f x) - Real.log (s x)) with hh
  have mh : Measurable h := D.meas.mul ((Real.measurable_log.comp D.meas).sub (Real.measurable_log.comp S.meas))
  let G (i j : Fin m) (y : E) : ℝ := if j = i then h ⟪y, v⟫ else f ⟪y, v⟫
  have e (x : Fin m → E) : lrt (pfm f x v) (pfm s x v) = ∑ i, ∏ j, G i j (x j) := by
    have g1 (i : Fin m) : ∏ j, G i j (x j) = pfm f x v * (Real.log (f ⟪x i, v⟫) - Real.log (s ⟪x i, v⟫)) := by
      have : ∀ j, G i j (x j) = f ⟪x j, v⟫ * (if j = i then (Real.log (f ⟪x i, v⟫) - Real.log (s ⟪x i, v⟫)) else 1) := fun j => by
        by_cases hj : j = i
        · subst hj; simp [G, hh]
        · simp [G, hj]
      simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]; rfl
    simp only [g1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    by_cases h0 : pfm f x v = 0
    · simp [lrt, h0]
    · have n (i : Fin m) : f ⟪x i, v⟫ ≠ 0 := fun h => h0 (Finset.prod_eq_zero (Finset.mem_univ i) h)
      rw [lrt, pfm, pfm, Real.log_prod fun i _ => n i, Real.log_prod fun i _ => (S.pos _).ne']
  have iG (i j : Fin m) : Integrable (G i j) (stdGaussian E) := by
    by_cases hj : j = i
    · simp only [G, hj, if_true]; exact M.integrable_comp_of_integrable (D.rel_int S)
    · simp only [G, hj, if_false]; exact M.integrable_comp_of_integrable D.int
  have vh : ∫ y : E, h ⟪y, v⟫ ∂(stdGaussian E) = rel f s := by
    have := integral_map (μ := stdGaussian E) (f := h) M.measurable.aemeasurable mh.aestronglyMeasurable
    rw [M.map_eq] at this; exact this.symm
  have vG (i : Fin m) : ∫ x : Fin m → E, ∏ j, G i j (x j) ∂(Measure.pi fun _ : Fin m => stdGaussian E) = rel f s := by
    rw [integral_fintype_prod_eq_prod, Finset.prod_eq_single i]
    · simp only [G, if_true]; exact vh
    · intro j _ hj; simp only [G, hj, if_false]; exact (D.row hv 0).1.2
    · exact fun h => absurd (Finset.mem_univ i) h
  have iP (i : Fin m) : Integrable (fun x : Fin m → E => ∏ j, G i j (x j)) (Measure.pi fun _ : Fin m => stdGaussian E) := Integrable.fintype_prod fun j => iG i j
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => iP i, ?_⟩
  rw [integral_finsetSum _ fun i _ => iP i]
  simp [vG]

/-- **The total loss**: the relative entropy of `m` rows is at most `m` times the one of a single row. -/
theorem an_le (D : Dns f) (S : Bdd s) (hρ : Sph ρ) (m : ℕ) : an ρ f s m ≤ m * rel f s := by
  have := hρ.prob
  obtain ⟨c, C, c0, hc⟩ := S.pfm (E := E) m
  set P : Measure (Fin m → E) := Measure.pi fun _ : Fin m => stdGaussian E
  have mK := pfm_meas (E := E) S.meas m
  have mL := pfm_meas (E := E) D.meas m
  have iL : Integrable (Function.uncurry (pfm (E := E) f (m := m))) (P.prod ρ) := (rxs E D m).joint hρ
  have ikl : Integrable (fun q : (Fin m → E) × E => klFun (pfm f q.1 q.2)) (P.prod ρ) := (rxs E D m).kl_joint hρ
  have iLl : Integrable (fun q : (Fin m → E) × E => lrt (pfm f q.1 q.2) (pfm s q.1 q.2)) (P.prod ρ) := by
    have a := bd_int iL mK c0 fun q => hc q.1 q.2
    refine (((ikl.add iL).sub (integrable_const 1)).sub a).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Function.uncurry, klFun, lrt]; ring
  have Kr (x : Fin m → E) := mean_rng (ρ := ρ) (mK.comp measurable_prodMk_left : Measurable (pfm s x)) (hc x)
  have le : an ρ f s m ≤ ∫ x, ∫ v, lrt (pfm f x v) (pfm s x v) ∂ρ ∂P := by
    refine integral_mono_ae ?_ iLl.integral_prod_left ?_
    · have i1 := (rxs E D m).ev_int hρ
      have mΚ : Measurable fun x : Fin m → E => ∫ v, pfm s x v ∂ρ := (mK.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
      refine (((rxs E D m).ev_log hρ).sub (bd_int i1 mΚ c0 fun x => (Kr x).2)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, lrt, mul_sub]; rfl
    · filter_upwards [iL.prod_right_ae, iLl.prod_right_ae] with x h1 h2
      exact lsum_le h1 (fun v => Finset.prod_nonneg fun i _ => D.nn _) (Kr x).1 (fun v => c0.trans_le (hc x v).1) (c0.trans_le (Kr x).2.1) h2
  refine le.trans (le_of_eq ?_)
  rw [integral_integral_swap (f := fun x v => lrt (pfm f x v) (pfm s x v)) iLl, integral_congr_ae (hρ.nm.mono fun v hv => (lrt_pfm D S hv m).2)]
  simp
end Full
