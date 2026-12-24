import Full.Fa5
/-! **Convergence in probability** along a filter, for numbers and for vectors in spaces that change along the filter. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {ι : Type} {F : Filter ι} {Ω : ι → Type} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}

/-- `x` tends to the constant `c` in probability. -/
def TP (F : Filter ι) (P : ∀ k, Measure (Ω k)) (x : ∀ k, Ω k → ℝ) (c : ℝ) : Prop := ∀ ε > 0, Sm F P fun k => {ω | ε ≤ |x k ω - c|}

namespace TP
variable {x y : ∀ k, Ω k → ℝ} {a b c : ℝ}

theorem map2 {g : ℝ → ℝ → ℝ} (hx : TP F P x a) (hy : TP F P y b) (hg : ContinuousAt (fun q : ℝ × ℝ => g q.1 q.2) (a, b)) : TP F P (fun k ω => g (x k ω) (y k ω)) (g a b) := by
  intro ε hε
  obtain ⟨δ, δ0, h⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ((hx δ δ0).union (hy δ δ0)).mono (Eventually.of_forall fun k ω hω => ?_)
  by_contra hc
  simp only [mem_union, not_or, Set.mem_ofPred_eq, not_le] at hc
  have := h (x := (x k ω, y k ω)) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hc.1 hc.2)
  rw [Real.dist_eq] at this
  exact absurd hω (not_le.mpr this)

theorem map1 {g : ℝ → ℝ} (hx : TP F P x a) (hg : ContinuousAt g a) : TP F P (fun k ω => g (x k ω)) (g a) := by
  intro ε hε
  obtain ⟨δ, δ0, h⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine (hx δ δ0).mono (Eventually.of_forall fun k ω hω => ?_)
  by_contra hc
  have := h (x := x k ω) (by rw [Real.dist_eq]; exact not_le.mp hc)
  rw [Real.dist_eq] at this
  exact absurd hω (not_le.mpr this)

theorem const (c : ℝ) : TP F P (fun _ _ => c) c := by
  intro ε hε
  have : (fun k => {_ω : Ω k | ε ≤ |c - c|}) = fun _ => ∅ := by funext k; ext ω; simp [hε]
  rw [this, Sm]; simp only [measure_empty]; exact tendsto_const_nhds

theorem of_tendsto {u : ι → ℝ} (h : Tendsto u F (𝓝 c)) : TP F P (fun k _ => u k) c := by
  intro ε hε
  have e : Tendsto (fun _ : ι => (0:ℝ≥0∞)) F (𝓝 0) := tendsto_const_nhds
  refine Tendsto.congr' ?_ e
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with k hk
  have : {_ω : Ω k | ε ≤ |u k - c|} = ∅ := by ext ω; simpa [Real.dist_eq] using hk
  rw [this, measure_empty]

theorem add (hx : TP F P x a) (hy : TP F P y b) : TP F P (fun k ω => x k ω + y k ω) (a + b) := hx.map2 (g := fun s t => s + t) hy (by fun_prop)
theorem sub (hx : TP F P x a) (hy : TP F P y b) : TP F P (fun k ω => x k ω - y k ω) (a - b) := hx.map2 (g := fun s t => s - t) hy (by fun_prop)
theorem mul (hx : TP F P x a) (hy : TP F P y b) : TP F P (fun k ω => x k ω * y k ω) (a * b) := hx.map2 (g := fun s t => s * t) hy (by fun_prop)
theorem div (hx : TP F P x a) (hy : TP F P y b) (hb : b ≠ 0) : TP F P (fun k ω => x k ω / y k ω) (a / b) :=
  hx.map2 (g := fun s t => s / t) hy (continuousAt_fst.div continuousAt_snd hb)
theorem inv (hx : TP F P x a) (ha : a ≠ 0) : TP F P (fun k ω => (x k ω)⁻¹) a⁻¹ := hx.map1 (continuousAt_inv₀ ha)
theorem sqrt (hx : TP F P x a) : TP F P (fun k ω => √(x k ω)) √a := hx.map1 Real.continuous_sqrt.continuousAt
theorem abs (hx : TP F P x a) : TP F P (fun k ω => |x k ω|) |a| := hx.map1 continuous_abs.continuousAt
theorem const_mul (s : ℝ) (hx : TP F P x a) : TP F P (fun k ω => s * x k ω) (s * a) := hx.map1 (g := fun t => s * t) (by fun_prop)

/-- Comparison outside events of small probability. -/
theorem squeeze (hy : TP F P y 0) {A : ∀ k, Set (Ω k)} (hA : Sm F P A) (h : ∀ᶠ k in F, ∀ ω, ω ∉ A k → |x k ω - c| ≤ y k ω) : TP F P x c := by
  intro ε hε
  refine ((hy ε hε).union hA).mono (h.mono fun k hk ω hω => ?_)
  by_cases c1 : ω ∈ A k
  · exact Or.inr c1
  · refine Or.inl ?_
    change ε ≤ |y k ω - 0|
    rw [sub_zero]
    exact (show ε ≤ |x k ω - c| from hω).trans ((hk ω c1).trans (le_abs_self _))

theorem empty : Sm F P fun _ => ∅ := by rw [Sm]; simp only [measure_empty]; exact tendsto_const_nhds

theorem le (hy : TP F P y 0) (h : ∀ k ω, |x k ω - c| ≤ y k ω) : TP F P x c := hy.squeeze empty (Eventually.of_forall fun k ω _ => h k ω)

theorem congr' (hy : TP F P y c) {A : ∀ k, Set (Ω k)} (hA : Sm F P A) (h : ∀ᶠ k in F, ∀ ω, ω ∉ A k → x k ω = y k ω) : TP F P x c := by
  intro ε hε
  refine ((hy ε hε).union hA).mono (h.mono fun k hk ω hω => ?_)
  by_cases c1 : ω ∈ A k
  · exact Or.inr c1
  · refine Or.inl ?_
    have hω : ε ≤ |x k ω - c| := hω
    rwa [hk ω c1] at hω

theorem congr (hy : TP F P y c) (h : ∀ k ω, x k ω = y k ω) : TP F P x c := hy.congr' empty (Eventually.of_forall fun k ω _ => h k ω)

theorem cast (hx : TP F P x a) (h : a = c) : TP F P x c := h ▸ hx

theorem sum {κ : Type} (s : Finset κ) {x : κ → ∀ k, Ω k → ℝ} {a : κ → ℝ} (h : ∀ i ∈ s, TP F P (x i) (a i)) : TP F P (fun k ω => ∑ i ∈ s, x i k ω) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun k ω => Finset.sum_insert hi

/-- The values are eventually near the limit. -/
theorem near (hx : TP F P x a) {ε : ℝ} (hε : 0 < ε) : Sm F P fun k => {ω | ¬ |x k ω - a| < ε} := (hx ε hε).mono (Eventually.of_forall fun _ _ h => not_lt.mp h)

/-- A set of small conditions on one more space. -/
theorem comp {ι' : Type} {F' : Filter ι'} {f : ι' → ι} (hx : TP F P x a) (hf : Tendsto f F' F) : TP F' (fun k => P (f k)) (fun k => x (f k)) a := fun ε hε => (hx ε hε).comp hf
theorem map {Ω' : ι → Type} [∀ k, MeasurableSpace (Ω' k)] {ν : ∀ k, Measure (Ω' k)} {f : ∀ k, Ω' k → Ω k} (hx : TP F P x a) (mf : ∀ k, Measurable (f k)) (hf : ∀ k, (ν k).map (f k) = P k) :
    TP F ν (fun k ω => x k (f k ω)) a := fun ε hε => Sm.map (f := f) mf hf (hx ε hε)
end TP

variable {V : ι → Type} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]

/-- The distance of two random vectors tends to zero in probability. -/
def Nv (F : Filter ι) (P : ∀ k, Measure (Ω k)) (x y : ∀ k, Ω k → V k) : Prop := TP F P (fun k ω => ‖x k ω - y k ω‖) 0

namespace Nv
variable {x y z x' y' : ∀ k, Ω k → V k} {a b c : ℝ}

theorem refl (x : ∀ k, Ω k → V k) : Nv F P x x := (TP.const 0).congr fun k ω => by simp
theorem of_eq (h : ∀ k ω, x k ω = y k ω) : Nv F P x y := (TP.const 0).congr fun k ω => by simp [h]
theorem symm (h : Nv F P x y) : Nv F P y x := TP.congr h fun _ _ => norm_sub_rev _ _
theorem trans (h : Nv F P x y) (h' : Nv F P y z) : Nv F P x z := by
  have := TP.add h h'
  rw [add_zero] at this
  exact this.le fun k ω => by rw [sub_zero, abs_norm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem add (h : Nv F P x y) (h' : Nv F P x' y') : Nv F P (fun k ω => x k ω + x' k ω) fun k ω => y k ω + y' k ω := by
  have := TP.add h h'
  rw [add_zero] at this
  exact this.le fun k ω => by rw [sub_zero, abs_norm, add_sub_add_comm]; exact norm_add_le _ _
theorem sub (h : Nv F P x y) (h' : Nv F P x' y') : Nv F P (fun k ω => x k ω - x' k ω) fun k ω => y k ω - y' k ω := by
  have := TP.add h h'
  rw [add_zero] at this
  exact this.le fun k ω => by rw [sub_zero, abs_norm, sub_sub_sub_comm]; exact norm_sub_le _ _
theorem congr (h : Nv F P x y) (h1 : ∀ k ω, x' k ω = x k ω) (h2 : ∀ k ω, y' k ω = y k ω) : Nv F P x' y' := TP.congr h fun k ω => by rw [h1, h2]
theorem congr' (h : Nv F P x y) {A : ∀ k, Set (Ω k)} (hA : Sm F P A) (h1 : ∀ᶠ k in F, ∀ ω, ω ∉ A k → x' k ω = x k ω) : Nv F P x' y := TP.congr' h hA (h1.mono fun k hk ω hω => by rw [hk ω hω])

theorem sum {κ : Type} (s : Finset κ) {x y : κ → ∀ k, Ω k → V k} (h : ∀ i ∈ s, Nv F P (x i) (y i)) : Nv F P (fun k ω => ∑ i ∈ s, x i k ω) fun k ω => ∑ i ∈ s, y i k ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_eq fun _ _ => by simp
  | insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr (fun k ω => Finset.sum_insert hi) fun k ω => Finset.sum_insert hi

theorem norm (h : Nv F P x y) (hy : TP F P (fun k ω => ‖y k ω‖) b) : TP F P (fun k ω => ‖x k ω‖) b := by
  have h1 : TP F P (fun k ω => ‖x k ω‖ - ‖y k ω‖) 0 := TP.le h fun k ω => by rw [sub_zero]; exact abs_norm_sub_norm_le _ _
  have := h1.add hy
  rw [zero_add] at this
  exact this.congr fun k ω => by ring

theorem smul {s : ∀ k, Ω k → ℝ} (hs : TP F P s a) (hy : TP F P (fun k ω => ‖y k ω‖) b) (h : Nv F P x y) : Nv F P (fun k ω => s k ω • x k ω) fun k ω => a • y k ω := by
  have h1 := (hs.abs.mul h).add ((hs.sub (TP.const a)).abs.mul hy)
  rw [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at h1
  refine h1.le fun k ω => ?_
  rw [sub_zero, abs_norm]
  have e : s k ω • x k ω - a • y k ω = s k ω • (x k ω - y k ω) + (s k ω - a) • y k ω := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem csmul (a : ℝ) (h : Nv F P x y) : Nv F P (fun k ω => a • x k ω) fun k ω => a • y k ω := by
  have h1 := h.const_mul |a|
  rw [mul_zero] at h1
  exact h1.congr fun k ω => by rw [← smul_sub, norm_smul, Real.norm_eq_abs]

theorem inner (h : Nv F P x x') (h' : Nv F P y y') (hx : TP F P (fun k ω => ‖x' k ω‖) a) (hy : TP F P (fun k ω => ‖y' k ω‖) b) (hi : TP F P (fun k ω => ⟪x' k ω, y' k ω⟫) c) :
    TP F P (fun k ω => ⟪x k ω, y k ω⟫) c := by
  have h1 := (h.mul (h'.norm hy)).add (hx.mul h')
  rw [zero_mul, mul_zero, add_zero] at h1
  have h2 : TP F P (fun k ω => ⟪x k ω, y k ω⟫ - ⟪x' k ω, y' k ω⟫) 0 := h1.le fun k ω => by
    have e : ⟪x k ω, y k ω⟫ - ⟪x' k ω, y' k ω⟫ = ⟪x k ω - x' k ω, y k ω⟫ + ⟪x' k ω, y k ω - y' k ω⟫ := by rw [inner_sub_left, inner_sub_right]; ring
    rw [sub_zero, e]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have := h2.add hi
  rw [zero_add] at this
  exact this.congr fun k ω => by ring
end Nv

theorem TP.norm_sq {y : ∀ k, Ω k → V k} {c : ℝ} (h : TP F P (fun k ω => ⟪y k ω, y k ω⟫) c) : TP F P (fun k ω => ‖y k ω‖) √c :=
  h.sqrt.congr fun k ω => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized vectors. -/
theorem Nv.dr {W : ι → Type} [∀ k, NormedAddCommGroup (W k)] [∀ k, InnerProductSpace ℝ (W k)] [∀ k, FiniteDimensional ℝ (W k)] [∀ k, MeasurableSpace (W k)] [∀ k, BorelSpace (W k)] {x y : ∀ k, Ω k → W k} {b : ℝ}
    (h : Nv F P x y) (hy : TP F P (fun k ω => ‖y k ω‖) b) (hb : b ≠ 0) : Nv F P (fun k ω => Full.dr (x k ω)) fun k ω => b⁻¹ • y k ω :=
  Nv.smul ((h.norm hy).inv hb) hy h
end Full
