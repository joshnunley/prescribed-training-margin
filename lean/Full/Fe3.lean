import Full.Fe2
/-! **The margin correction as a rule**: definition, measurability and rotations. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
open TrainingMargin.Correction (ball inside)
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {d n : ℕ} {κ c τ M ε : ℝ}

/-- The matrix `X / √n`. -/
def opx (X : Fin n → Ed d) : Ed d →ₗ[ℝ] Ed n := (√(n:ℝ))⁻¹ • (rm X).toLinearMap
/-- The transpose of `X / √n`. -/
def otx (X : Fin n → Ed d) (y : Ed n) : Ed d := (√(n:ℝ))⁻¹ • bk X y
/-- The vector with all entries `κ / √n`. -/
def bvx (κ : ℝ) (n : ℕ) : Ed n := cvc fun _ => (√(n:ℝ))⁻¹ * κ
/-- `J^(-1/8)` with `J = ⌈log n⌉`. -/
def dlt (n : ℕ) : ℝ := (lgn n : ℝ) ^ (-(1/8) : ℝ)
/-- `J^(1/8)` with `J = ⌈log n⌉`. -/
def mlt (n : ℕ) : ℝ := (lgn n : ℝ) ^ ((1/8) : ℝ)

/-- **First stage**: average of `J` primal-dual steps for the required margin `κ + J^(-1/8)` and the direction `e`. -/
def frs (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d := pav (opx X) (otx X) e (bvx (κ + dlt n) n) (mlt n) (lgn n)
/-- **Second stage**: at most `J²` trials, stopped at the residual `J^(-1/8) / (2 √n)`. -/
def fcr (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d × ℝ := crn (opx X) (otx X) (bvx (κ + dlt n) n) ((√(n:ℝ))⁻¹ * dlt n / 2) (frs κ X e) (lgn n ^ 2)

open Classical in
/-- **The corrected direction**. It is zero if the residual test has failed after all trials. -/
def fcl (κ : ℝ) (X : Fin n → Ed d) (e : Ed d) : Ed d :=
  if ‖rsd (opx X) (bvx (κ + dlt n) n) (fcr κ X e).1‖ < (√(n:ℝ))⁻¹ * dlt n / 2 then dr (fcr κ X e).1 else 0

/-- **The fast rule**, as a function of the signed rows. -/
def fas (κ : ℝ) (d n : ℕ) (X : Fin n → Ed d) : Ed d := fcl κ X (esv d n X)

theorem opx_app (X : Fin n → Ed d) (w : Ed d) (i : Fin n) : opx X w i = (√(n:ℝ))⁻¹ * ⟪X i, w⟫ := rfl
theorem opx_tr (X : Fin n → Ed d) (y : Ed n) (w : Ed d) : ⟪otx X y, w⟫ = ⟪y, opx X w⟫ := by
  change ⟪(√(n:ℝ))⁻¹ • bk X y, w⟫ = ⟪y, (√(n:ℝ))⁻¹ • rm X w⟫
  rw [real_inner_smul_left, real_inner_smul_right, bk_rm]

/-! ### Measurability -/

theorem opx_meas : Measurable fun p : (Fin n → Ed d) × Ed d => opx p.1 p.2 := by
  have : Measurable fun p : (Fin n → Ed d) × Ed d => cvc fun i => (√(n:ℝ))⁻¹ * ⟪p.1 i, p.2⟫ := by unfold cvc; fun_prop
  exact this
theorem otx_meas : Measurable fun p : (Fin n → Ed d) × Ed n => otx p.1 p.2 := by unfold otx bk; fun_prop

theorem rbl_meas {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (M : ℝ) : Measurable (rbl M : F → F) := by
  unfold rbl
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id' (by fun_prop)
theorem ball_meas : Measurable (ball : Ed d → Ed d) := by
  have : (ball : Ed d → Ed d) = rbl 1 := funext ball_eq
  rw [this]; exact rbl_meas 1
theorem psp_meas : Measurable (psp : Ed n → Ed n) := by unfold psp; fun_prop

section
variable {Z : Type} [MeasurableSpace Z] {X : Z → Fin n → Ed d} {e w : Z → Ed d} {b : Ed n}

theorem opx_mc (hX : Measurable X) (hw : Measurable w) : Measurable fun z => opx (X z) (w z) := by
  have h := Measurable.comp (g := fun p : (Fin n → Ed d) × Ed d => opx p.1 p.2) (f := fun z => (X z, w z)) opx_meas (hX.prodMk hw)
  exact h
theorem otx_mc (hX : Measurable X) {y : Z → Ed n} (hy : Measurable y) : Measurable fun z => otx (X z) (y z) := by
  have h := Measurable.comp (g := fun p : (Fin n → Ed d) × Ed n => otx p.1 p.2) (f := fun z => (X z, y z)) otx_meas (hX.prodMk hy)
  exact h

theorem pit_meas (hX : Measurable X) (he : Measurable e) (j : ℕ) : Measurable fun z => pit (opx (X z)) (otx (X z)) (e z) b τ M j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have m1 : Measurable fun z => (pit (opx (X z)) (otx (X z)) (e z) b τ M j).1 + τ • (e z + otx (X z) (pit (opx (X z)) (otx (X z)) (e z) b τ M j).2) := ih.fst.add (Measurable.const_smul (he.add (otx_mc hX ih.snd)) τ)
    have m2 : Measurable fun z => (pit (opx (X z)) (otx (X z)) (e z) b τ M j).2 + τ • (b - opx (X z) (pit (opx (X z)) (otx (X z)) (e z) b τ M j).1) := ih.snd.add (Measurable.const_smul (measurable_const.sub (opx_mc hX ih.fst)) τ)
    exact (ball_meas.comp m1).prodMk ((rbl_meas M).comp (psp_meas.comp m2))

theorem pav_meas (hX : Measurable X) (he : Measurable e) (J : ℕ) : Measurable fun z => pav (opx (X z)) (otx (X z)) (e z) b M J := by
  unfold pav
  exact (Finset.measurable_fun_sum _ fun j _ => (pit_meas hX he j).fst).const_smul (J:ℝ)⁻¹

theorem rsd_mc (hX : Measurable X) (hw : Measurable w) : Measurable fun z => rsd (opx (X z)) b (w z) := psp_meas.comp (measurable_const.sub (opx_mc hX hw))

theorem trl_meas (hX : Measurable X) {s : Z → Ed d × ℝ} (hs : Measurable s) : Measurable fun z => trl (opx (X z)) (otx (X z)) b (s z) := by
  have m1 := rsd_mc (b := b) hX hs.fst
  have m2 : Measurable fun z => ball ((s z).1 + (s z).2⁻¹ • otx (X z) (rsd (opx (X z)) b (s z).1)) := ball_meas.comp (hs.fst.add (hs.snd.inv.smul (otx_mc hX m1)))
  have m3 := rsd_mc (b := b) hX m2
  unfold trl
  refine Measurable.ite (measurableSet_le (m3.norm.pow_const 2) ?_) (m2.prodMk hs.snd) (hs.fst.prodMk (hs.snd.const_mul 2))
  exact ((m1.norm.pow_const 2).sub ((m1.inner ((opx_mc hX m2).sub (opx_mc hX hs.fst))).const_mul 2)).add (hs.snd.mul ((m2.sub hs.fst).norm.pow_const 2))

theorem crn_meas (hX : Measurable X) (hw : Measurable w) (j : ℕ) : Measurable fun z => crn (opx (X z)) (otx (X z)) b ε (w z) j := by
  induction j with
  | zero => exact hw.prodMk measurable_const
  | succ j ih =>
    change Measurable fun z => trs (opx (X z)) (otx (X z)) b ε (crn (opx (X z)) (otx (X z)) b ε (w z) j)
    unfold trs
    exact Measurable.ite (measurableSet_lt (rsd_mc hX ih.fst).norm measurable_const) ih (trl_meas hX ih)

theorem fcl_meas (κ : ℝ) (hX : Measurable X) (he : Measurable e) : Measurable fun z => fcl κ (X z) (e z) := by
  have m1 : Measurable fun z => frs κ (X z) (e z) := pav_meas hX he _
  have m2 : Measurable fun z => fcr κ (X z) (e z) := crn_meas hX m1 _
  unfold fcl
  exact Measurable.ite (measurableSet_lt (rsd_mc hX m2.fst).norm measurable_const) (dr_meas.comp m2.fst) measurable_const
end

theorem fas_meas (κ : ℝ) (d n : ℕ) : Measurable (fas κ d n) := fcl_meas κ measurable_id' (esv_meas d n)

/-! ### Rotations -/
section
variable (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) {b : Ed n}

theorem opx_rot (w : Ed d) : opx (fun i => O (X i)) (O w) = opx X w := by
  change (√(n:ℝ))⁻¹ • rm (fun i => O (X i)) (O w) = (√(n:ℝ))⁻¹ • rm X w
  rw [rm_rot]
theorem otx_rot (y : Ed n) : otx (fun i => O (X i)) y = O (otx X y) := by unfold otx; rw [bk_rot, map_smul]
theorem ball_rot (w : Ed d) : ball (O w) = O (ball w) := by
  unfold ball TrainingMargin.unit
  rw [O.norm_map]; split_ifs
  · rfl
  · rw [map_smul]
theorem rsd_rot (w : Ed d) : rsd (opx fun i => O (X i)) b (O w) = rsd (opx X) b w := by unfold rsd; rw [opx_rot]

theorem pit_rot (e : Ed d) (j : ℕ) : pit (opx fun i => O (X i)) (otx fun i => O (X i)) (O e) b τ M j = (O (pit (opx X) (otx X) e b τ M j).1, (pit (opx X) (otx X) e b τ M j).2) := by
  induction j with
  | zero => exact Prod.ext (map_zero O).symm rfl
  | succ j ih =>
    change pdu _ _ _ _ _ _ (pit (opx fun i => O (X i)) (otx fun i => O (X i)) (O e) b τ M j) = _
    rw [ih, pdu]
    simp only [opx_rot, otx_rot, ← map_add, ← map_smul, ball_rot]; rfl

theorem frs_rot (e : Ed d) : frs κ (fun i => O (X i)) (O e) = O (frs κ X e) := by
  unfold frs pav
  simp only [pit_rot]
  rw [map_smul, map_sum]

theorem trl_rot (s : Ed d × ℝ) : trl (opx fun i => O (X i)) (otx fun i => O (X i)) b (O s.1, s.2) = (O (trl (opx X) (otx X) b s).1, (trl (opx X) (otx X) b s).2) := by
  unfold trl
  simp only [rsd_rot, otx_rot, ← map_smul, ← map_add, ball_rot, opx_rot, ← map_sub, O.norm_map]
  split_ifs <;> rfl

theorem crn_rot (w : Ed d) (j : ℕ) : crn (opx fun i => O (X i)) (otx fun i => O (X i)) b ε (O w) j = (O (crn (opx X) (otx X) b ε w j).1, (crn (opx X) (otx X) b ε w j).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change trs _ _ _ _ (crn (opx fun i => O (X i)) (otx fun i => O (X i)) b ε (O w) j) = (O (trs (opx X) (otx X) b ε (crn (opx X) (otx X) b ε w j)).1, (trs (opx X) (otx X) b ε (crn (opx X) (otx X) b ε w j)).2)
    rw [ih]
    unfold trs
    simp only [rsd_rot, trl_rot]
    split_ifs <;> rfl

theorem fcl_rot (e : Ed d) : fcl κ (fun i => O (X i)) (O e) = O (fcl κ X e) := by
  have h : fcr κ (fun i => O (X i)) (O e) = (O (fcr κ X e).1, (fcr κ X e).2) := by unfold fcr; rw [frs_rot, crn_rot]
  unfold fcl
  simp only [h, rsd_rot, dr_rot]
  split_ifs
  · rfl
  · exact (map_zero O).symm
end

theorem fas_rot (O : Ed d ≃ₗᵢ[ℝ] Ed d) (X : Fin n → Ed d) : fas κ d n (fun i => O (X i)) = O (fas κ d n X) := by unfold fas; rw [esv_rot, fcl_rot]
end Full
