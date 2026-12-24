import Full.Lists
/-! The mean of the determinant for every list of marks with prescribed averages. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The mean does not depend on the order of the weights. -/
theorem Fd_perm (c L : ℝ) (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : Fd E c L (fun i => t (σ i)) = Fd E c L t := by
  have mp := measurePreserving_piCongrLeft (α := fun _ : Fin n => E) (fun _ : Fin n => stdGaussian E) σ.symm
  set T := MeasurableEquiv.piCongrLeft (fun _ : Fin n => E) σ.symm with hT
  have eT (y : Fin n → E) (i) : T y i = y (σ i) := by
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => E) σ.symm y (σ i)
    rw [Equiv.symm_apply_apply] at this
    exact this
  have e1 (y : Fin n → E) : Om L (fun i => t (σ i)) (T y) = Om L t y := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Om_apply, Om_apply]
    congr 2
    simp only [eT]
    exact Equiv.sum_comp σ fun i => (t i * ⟪y i, v⟫) • y i
  rw [Fd, Fd, ← mp.integral_comp T.measurableEmbedding]
  simp_rw [e1]

theorem row_sq (i : Fin n) : Integrable (fun y : Fin n → E => ‖y i‖ ^ 2) (Measure.pi fun _ : Fin n => stdGaussian E) ∧
    ∫ y : Fin n → E, ‖y i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussian E) = Module.finrank ℝ E := by
  have e := measurePreserving_eval (fun _ : Fin n => stdGaussian E) i
  refine ⟨e.integrable_comp_of_integrable (norm_sq_int (E := E)), ?_⟩
  have a : (Measure.pi fun _ : Fin n => stdGaussian E).map (fun y : Fin n → E => y i) = stdGaussian E := e.map_eq
  rw [← norm_sq_mean (E := E)]
  conv_rhs => rw [← a]
  rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]

/-- The mean is a Lipschitz function of the weights. -/
theorem Fd_lip {c : ℝ} (hc : 0 < c) (L : ℝ) (t t' : Fin n → ℝ) :
    Fd E c L t' ≤ Fd E c L t + (2 * c)⁻¹ * ((n : ℝ)⁻¹ * ((∑ i, |t' i - t i|) * Module.finrank ℝ E)) := by
  have i1 (i : Fin n) : Integrable (fun y : Fin n → E => |t' i - t i| * ‖y i‖ ^ 2) (Measure.pi fun _ : Fin n => stdGaussian E) := (row_sq i).1.const_mul _
  have i2 : Integrable (fun y : Fin n → E => ∑ i, |t' i - t i| * ‖y i‖ ^ 2) (Measure.pi fun _ : Fin n => stdGaussian E) := integrable_finsetSum _ fun i _ => i1 i
  have i3 : Integrable (fun y : Fin n → E => (2 * c)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |t' i - t i| * ‖y i‖ ^ 2)) (Measure.pi fun _ : Fin n => stdGaussian E) := (i2.const_mul _).const_mul _
  have h := integral_mono (Fd_int (E := E) hc L t') ((Fd_int (E := E) hc L t).add i3) fun y => by
    have h1 := Om_lip hc L t t' y y
    simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at h1
    exact h1
  simp only [Pi.add_apply] at h
  rw [integral_add (Fd_int hc L t) i3, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i1 i] at h
  have e : ∑ i, ∫ y : Fin n → E, |t' i - t i| * ‖y i‖ ^ 2 ∂(Measure.pi fun _ : Fin n => stdGaussian E) = (∑ i, |t' i - t i|) * Module.finrank ℝ E := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (row_sq i).2]
  rw [e] at h
  exact h

theorem tv_lip {a x y : ℝ} (a0 : 0 < a) (hx : a ≤ 1 + x) (hy : a ≤ 1 + y) : |tv x - tv y| ≤ |x - y| * (a ^ 2)⁻¹ := by
  have p1 := a0.trans_le hx
  have p2 := a0.trans_le hy
  have : tv x - tv y = (x - y) * ((1 + x) * (1 + y))⁻¹ := by unfold tv; field_simp; ring
  rw [this, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos p1 p2))]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (abs_nonneg _)
  rw [sq]; exact mul_le_mul hx hy a0.le p1.le

theorem rp_bd (j : ℕ) (y : ℝ) : |rp j y| ≤ 1 := by
  unfold rp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem rp_cont (j : ℕ) : Continuous (rp j) := by unfold rp; fun_prop

/-- **Mean of the determinant** for all lists of marks with prescribed averages of finitely many ramps. -/
theorem val {τ : Measure ℝ} [IsProbabilityMeasure τ] {a K l : ℝ} (a0 : 0 < a) (K0 : 0 < K) (hl : 0 < l) (hr : ∀ᵐ x ∂τ, a ≤ 1 + x ∧ |x| ≤ K) (hm : ∫ x, x ^ 2 ∂τ ≤ l)
    {c ε : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (hε : 0 < ε) : ∃ J : ℕ, ∃ h > 0, ∃ θ > 0, ∀ᶠ k in Rg l, ∀ s : Fin k.2 → ℝ, (∀ i, a ≤ 1 + s i) → (∀ i, |s i| ≤ K) →
      (∀ j < J, |∑ i, rp j ((s i - -K) / h) - k.2 * ∫ x, rp j ((x - -K) / h) ∂τ| ≤ θ * k.2) →
      Fd (Ed k.1) c (l + ∫ x, x ∂τ) (fun i => tv (s i)) ≤ (Vl τ l + 2 * c + ε) * k.2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (2 * c)⁻¹ * ((a ^ 2)⁻¹ * (2 * l)) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (32 * K * Q / ε))
  have J1 : (1:ℝ) < J := (le_max_left _ _).trans_lt hJ
  have J0 : (0:ℝ) < J := by linarith
  have J2 : 32 * K * Q / ε < J := (le_max_right _ _).trans_lt hJ
  refine ⟨J, 2 * K / J, by positivity, ε / (16 * K * Q), by positivity, ?_⟩
  set h := 2 * K / J with hh
  have h0 : 0 < h := by positivity
  have hJh : J * h = 2 * K := by rw [hh]; field_simp
  set θ := ε / (16 * K * Q) with hθ
  have θ0 : 0 < θ := by positivity
  have b1 : Q * (4 * h) ≤ ε / 4 := by
    rw [div_lt_iff₀ hε] at J2
    rw [hh, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ J0]; linarith
  have b2 : Q * (h * (J * (2 * θ))) = ε / 4 := by
    calc _ = Q * (2 * (J * h) * θ) := by ring
      _ = ε / 4 := by rw [hJh, hθ]; field_simp; ring
  filter_upwards [val_one a0 K0 hl hr hm c0 c1 (by positivity : 0 < ε / 2) (ι := Fin J) (f := fun j x => rp j ((x - -K) / h))
    (fun j => ((rp_cont j).comp (by fun_prop)).measurable) (B := 1) (fun j => Eventually.of_forall fun x => rp_bd _ _) θ0, Rg.pos, Rg.up hl] with k hk n0 u1 s s1 s2 s3
  obtain ⟨s', t1, t2, t3, t4⟩ := hk
  have rg {x : ℝ} (hx : |x| ≤ K) : -K ≤ x ∧ x ≤ -K + J * h := by
    have := abs_le.mp hx
    rw [hJh]; constructor <;> linarith
  obtain ⟨σ, hσ⟩ := lists_close h0 (a := s) (b := s') (fun i => rg (s2 i)) (fun i => rg (t2 i)) (η := 2 * θ * k.2) fun j hj => by
    have h1 := abs_le.mp (s3 j hj)
    have h2 := abs_le.mp (t3 ⟨j, hj⟩)
    simp only at h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h1 := Fd_lip (E := Ed k.1) c0 (l + ∫ x, x ∂τ) (fun i => tv (s' (σ i))) fun i => tv (s i)
  have h2 := Fd_perm (E := Ed k.1) c (l + ∫ x, x ∂τ) (fun i => tv (s' i)) σ
  rw [h2, ed_dim] at h1
  have h3 : ∑ i, |tv (s i) - tv (s' (σ i))| ≤ h * (4 * k.2 + J * (2 * θ * k.2)) * (a ^ 2)⁻¹ := by
    refine (Finset.sum_le_sum fun i _ => tv_lip a0 (s1 i) (t1 (σ i))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hσ (by positivity)
  have h4 : (2 * c)⁻¹ * ((k.2 : ℝ)⁻¹ * ((∑ i, |tv (s i) - tv (s' (σ i))|) * k.1)) ≤ ε / 2 * k.2 := by
    calc _ ≤ (2 * c)⁻¹ * ((k.2 : ℝ)⁻¹ * ((h * (4 * k.2 + J * (2 * θ * k.2)) * (a ^ 2)⁻¹) * (2 * l * k.2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h3 u1 (Nat.cast_nonneg _) (by positivity)) (by positivity)) (by positivity)
      _ = (Q * (4 * h) + Q * (h * (J * (2 * θ)))) * k.2 := by rw [hQ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) n0.le
  linarith

end Full
