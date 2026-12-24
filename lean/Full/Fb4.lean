import Full.Fb3
/-! **The scalar model inside the sources.** The variable `a G + ∑ g k ξ_k` has the law of `a G + √q N`, and integration by parts holds in each normal variable. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {M ν : Measure ℝ} [IsProbabilityMeasure M] [IsProbabilityMeasure ν] {q c : ℝ} {i : ℕ}

/-- A finite combination of independent normal variables. -/
theorem nsum_law (g : ℕ → ℝ) (i : ℕ) (hq : ∑ k ∈ Finset.range i, g k ^ 2 = q) : (Measure.infinitePi fun _ : ℕ => g1).map (fun x => ∑ k ∈ Finset.range i, g k * x k) = g1.map fun z => √q * z := by
  have q0 : 0 ≤ q := hq ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  set m : Ed i := cvc fun j => g j with hm
  have h1 : ‖m‖ ^ 2 = √q ^ 2 := by
    rw [Real.sq_sqrt q0, ← hq, EuclideanSpace.real_norm_sq_eq, Finset.sum_range]
  have h2 := ip_law m h1
  have mm : Measurable fun y : Fin i → ℝ => ∑ j : Fin i, g j * y j := by fun_prop
  have h3 := (inf_mp (μ := g1) i)
  have e1 : (fun x : ℕ → ℝ => ∑ k ∈ Finset.range i, g k * x k) = (fun y : Fin i → ℝ => ∑ j : Fin i, g j * y j) ∘ fun ω j => ω j := funext fun x => Finset.sum_range _
  rw [e1, ← Measure.map_map mm h3.measurable, h3.map_eq, ← std_of i, Measure.map_map mm (by fun_prop), ← h2]
  congr 1

/-- The joint law of `G` and the noise. -/
theorem src_law (g : ℕ → ℝ) (i : ℕ) (hq : ∑ k ∈ Finset.range i, g k ^ 2 = q) :
    MeasurePreserving (fun x : Src => (x.1, ∑ k ∈ Finset.range i, g k * x.2 k)) (rwm ν) (ν.prod (g1.map fun z => √q * z)) :=
  MeasurePreserving.prod (MeasurePreserving.id ν) (⟨by fun_prop, nsum_law g i hq⟩ : MeasurePreserving (fun x : ℕ → ℝ => ∑ k ∈ Finset.range i, g k * x k) _ _)

theorem two_law (q : ℝ) : MeasurePreserving (fun p : ℝ × ℝ => (p.1, √q * p.2)) (ν.prod g1) (ν.prod (g1.map fun z => √q * z)) :=
  MeasurePreserving.prod (MeasurePreserving.id ν) (⟨by fun_prop, rfl⟩ : MeasurePreserving (fun z : ℝ => √q * z) g1 _)

variable {a : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

theorem Bfi_meas (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (i : ℕ) : Measurable (Bfi a g i) := by unfold Bfi; fun_prop

/-- Integrals over the sources. -/
theorem Bfi_int (hq : ∑ k ∈ Finset.range i, g i k ^ 2 = q) {F : ℝ × ℝ → ℝ} (mF : Measurable F) :
    (Integrable (fun x : Src => F (x.1, Bfi a g i x)) (rwm ν) ↔ Integrable (fun p : ℝ × ℝ => F (p.1, Bsc (a i) q p)) (ν.prod g1)) ∧ ∫ x : Src, F (x.1, Bfi a g i x) ∂(rwm ν) = ∫ p : ℝ × ℝ, F (p.1, Bsc (a i) q p) ∂(ν.prod g1) := by
  have := Measure.isProbabilityMeasure_map (μ := g1) (f := fun z => √q * z) (by fun_prop)
  have mG : Measurable fun p : ℝ × ℝ => F (p.1, a i * p.1 + p.2) := by fun_prop
  have h1 := mpint (src_law (ν := ν) (g i) i hq) mG
  have h2 := mpint (two_law (ν := ν) q) mG
  exact ⟨h1.1.symm.trans h2.1, h1.2.trans h2.2.symm⟩

/-- Replacing one normal variable. -/
def upS (k : ℕ) (x : Src) (z : ℝ) : Src := (x.1, Function.update x.2 k z)

theorem upS_self (k : ℕ) (x : Src) (z : ℝ) : (upS k x z).2 k = z := by
  change Function.update x.2 k z k = z
  rw [Function.update_self]
theorem upS_ne {j k : ℕ} (h : j ≠ k) (x : Src) (z : ℝ) : (upS k x z).2 j = x.2 j := by
  change Function.update x.2 k z j = _
  rw [Function.update_of_ne h]

theorem rwm_up (k : ℕ) : MeasurePreserving (fun p : Src × ℝ => upS k p.1 p.2) ((rwm ν).prod g1) (rwm ν) := by
  have h1 : MeasurePreserving (fun p : Src × ℝ => (p.1.1, (p.1.2, p.2))) ((rwm ν).prod g1) (ν.prod ((Measure.infinitePi fun _ : ℕ => g1).prod g1)) := measurePreserving_prodAssoc ν _ g1
  exact (MeasurePreserving.prod (MeasurePreserving.id ν) (updI_mp g1 k)).comp h1

theorem xi_ml2 (k : ℕ) : MemLp (fun x : Src => x.2 k) 2 (rwm ν) := g1_ml2.comp_measurePreserving ((measurePreserving_eval_infinitePi (fun _ : ℕ => g1) k).comp measurePreserving_snd)

/-- A normal variable is uncorrelated with a function of the others. -/
theorem src_zero {F : Src → ℝ} (mF : Measurable F) (hF : MemLp F 2 (rwm ν)) {k : ℕ} (hk : ∀ x z, F (upS k x z) = F x) : ∫ x : Src, x.2 k * F x ∂(rwm ν) = 0 := by
  have m : Measurable fun x : Src => x.2 k * F x := by fun_prop
  have i0 : Integrable (fun x : Src => x.2 k * F x) (rwm ν) := (xi_ml2 k).integrable_mul hF
  obtain ⟨h1, h2⟩ := mpint (rwm_up (ν := ν) k) m
  have e (p : Src × ℝ) : (upS k p.1 p.2).2 k * F (upS k p.1 p.2) = F p.1 * p.2 := by rw [hk, upS_self]; ring
  simp only [e] at h1 h2
  rw [← h2, integral_prod_mul (μ := rwm ν) (ν := g1) F fun z => z, g1_lin, mul_zero]

theorem Bfi_up {k : ℕ} (hk : k < i) (x : Src) (z : ℝ) : Bfi a g i (upS k x z) = (a i * x.1 + ∑ j ∈ (Finset.range i).erase k, g i j * x.2 j) + g i k * z := by
  unfold Bfi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk), upS_self, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [upS_ne (Finset.ne_of_mem_erase hj)]

theorem Bfi_L2 (hν : MemLp (fun x : ℝ => x) 2 ν) (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (i : ℕ) : MemLp (Bfi a g i) 2 (rwm ν) := by
  have g2 : MemLp (fun x : Src => x.1) 2 (rwm ν) := hν.comp_measurePreserving measurePreserving_fst
  exact (g2.const_mul (a i)).add (memLp_finsetSum _ fun k _ => (xi_ml2 k).const_mul (g i k))

/-- **Integration by parts** in one normal variable of the sources. -/
theorem src_stein (hν : MemLp (fun x : ℝ => x) 2 ν) (h0 : 0 < q) {k : ℕ} (hk : k < i) :
    ∫ x : Src, x.2 k * msc M q (Bfi a g i x) ∂(rwm ν) = g i k * ∫ x, msd M q (Bfi a g i x) ∂(rwm ν) := by
  have mb := Bfi_meas a g i
  have b2 := Bfi_L2 hν a g i
  have cm := (msc_cont (M := M) h0).measurable
  have cd := (msd_cont (M := M) h0).measurable
  have i1 : Integrable (fun x : Src => x.2 k * msc M q (Bfi a g i x)) (rwm ν) := (xi_ml2 k).integrable_mul (msc_L2 h0 mb b2)
  have i2 := msd_L1 (M := M) h0 mb b2
  obtain ⟨h1, h2⟩ := mpint (rwm_up (ν := ν) k) (F := fun x : Src => x.2 k * msc M q (Bfi a g i x)) (by fun_prop)
  obtain ⟨h3, h4⟩ := mpint (rwm_up (ν := ν) k) (F := fun x : Src => msd M q (Bfi a g i x)) (by fun_prop)
  have j1 := h1.mp i1
  have j2 := h3.mp i2
  rw [← h2, ← h4]
  refine (integral_prod _ j1).trans (Eq.trans ?_ (congrArg (g i k * ·) (integral_prod _ j2).symm))
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e (z : ℝ) : (upS k x z).2 k = z := upS_self k x z
  simp only [e, Bfi_up hk]
  exact (msc_stein h0 _ _).2
end Full
