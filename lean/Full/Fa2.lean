import Full.Fa1
import Full.Un6
/-! **Successive fresh replies.** A Gaussian matrix that is asked for products with vectors which depend on the earlier replies has the same law as a matrix built from independent replies. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The sources: for each row the scalar feature and a sequence of normal variables, and a sequence of Gaussian vectors. -/
abbrev Lz (E : Type) (n : ℕ) : Type := (Fin n → ℝ × (ℕ → ℝ)) × (ℕ → E)

/-- Law of one row of the sources. -/
def rwm (ν : Measure ℝ) : Measure (ℝ × (ℕ → ℝ)) := ν.prod (Measure.infinitePi fun _ : ℕ => g1)

/-- Law of the sources. -/
def lzm (ν : Measure ℝ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : Measure (Lz E n) :=
  (Measure.pi fun _ : Fin n => rwm ν).prod (Measure.infinitePi fun _ : ℕ => stdGaussian E)

instance rwm_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (rwm ν) := by unfold rwm; infer_instance
instance lzm_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (lzm ν E n) := by unfold lzm; infer_instance

/-- Column of features. -/
def gco (ω : Lz E n) (j : Fin n) : ℝ := (ω.1 j).1
/-- Fresh column number `k`. -/
def bco (ω : Lz E n) (k : ℕ) (j : Fin n) : ℝ := (ω.1 j).2 k

/-- New column `k`. -/
def uB (k : ℕ) (ω : Lz E n) (b : Fin n → ℝ) : Lz E n := (fun j => ((ω.1 j).1, Function.update (ω.1 j).2 k (b j)), ω.2)
/-- New vector `k`. -/
def uA (k : ℕ) (ω : Lz E n) (a : E) : Lz E n := (ω.1, Function.update ω.2 k a)

theorem uB_mp (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) : MeasurePreserving (fun p : Lz E n × (Fin n → ℝ) => uB k p.1 p.2) ((lzm ν E n).prod (Measure.pi fun _ : Fin n => g1)) (lzm ν E n) := by
  have r1 : MeasurePreserving (fun p : (ℝ × (ℕ → ℝ)) × ℝ => (p.1.1, Function.update p.1.2 k p.2)) ((rwm ν).prod g1) (rwm ν) := by
    have a := measurePreserving_prodAssoc ν (Measure.infinitePi fun _ : ℕ => g1) g1
    exact ((MeasurePreserving.id ν).prod (updI_mp g1 k)).comp a
  have r2 := measurePreserving_pi (fun _ : Fin n => (rwm ν).prod g1) (fun _ : Fin n => rwm ν) fun _ => r1
  have r3 := r2.comp (measurePreserving_arrowProdEquivProdArrow (ℝ × (ℕ → ℝ)) ℝ (Fin n) (fun _ => rwm ν) (fun _ => g1)).symm
  have s1 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => rwm ν) (Measure.infinitePi fun _ : ℕ => stdGaussian E) (Measure.pi fun _ : Fin n => g1)
  have s2 := (MeasurePreserving.id (Measure.pi fun _ : Fin n => rwm ν)).prod (Measure.measurePreserving_swap (μ := Measure.infinitePi fun _ : ℕ => stdGaussian E) (ν := Measure.pi fun _ : Fin n => g1))
  have s3 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => rwm ν) (Measure.pi fun _ : Fin n => g1) (Measure.infinitePi fun _ : ℕ => stdGaussian E)).symm
  have s4 := r3.prod (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => stdGaussian E))
  exact s4.comp (s3.comp (s2.comp s1))

theorem uA_mp (ν : Measure ℝ) [IsProbabilityMeasure ν] (k : ℕ) : MeasurePreserving (fun p : Lz E n × E => uA k p.1 p.2) ((lzm ν E n).prod (stdGaussian E)) (lzm ν E n) := by
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : Fin n => rwm ν) (Measure.infinitePi fun _ : ℕ => stdGaussian E) (stdGaussian E)
  exact ((MeasurePreserving.id (Measure.pi fun _ : Fin n => rwm ν)).prod (updI_mp (stdGaussian E) k)).comp a

/-- The matrix built from replies `A` to the vectors `q` on the left and `B` to the vectors `e` on the right, from step `k` for `r` steps. -/
def rpz (q : ℕ → Ed n) (e : ℕ → E) (A : ℕ → E) (B : ℕ → Fin n → ℝ) : ℕ → ℕ → (Fin n → E) → Fin n → E
  | _, 0, m => m
  | k, r + 1, m => rpb (q k) (A k) (rpf (e k) (B k) (rpz q e A B (k + 1) r m))

/-- Vectors that depend only on earlier replies. -/
structure Adp (q : Lz E n → ℕ → Ed n) (e : Lz E n → ℕ → E) : Prop where
  mq : ∀ k, Measurable fun ω => q ω k
  me : ∀ k, Measurable fun ω => e ω k
  uq : ∀ ω k, ‖q ω k‖ = 1 ∨ q ω k = 0
  ue : ∀ ω k, ‖e ω k‖ = 1 ∨ e ω k = 0
  qB : ∀ k j, k ≤ j → ∀ ω b, q (uB j ω b) k = q ω k
  qA : ∀ k j, k ≤ j → ∀ ω a, q (uA j ω a) k = q ω k
  eB : ∀ k j, k ≤ j → ∀ ω b, e (uB j ω b) k = e ω k
  eA : ∀ k j, k < j → ∀ ω a, e (uA j ω a) k = e ω k

theorem bco_meas (k : ℕ) : Measurable fun ω : Lz E n => bco ω k := by unfold bco; fun_prop
theorem gco_meas : Measurable fun ω : Lz E n => gco ω := by unfold gco; fun_prop

theorem bco_self (k : ℕ) (ω : Lz E n) (b : Fin n → ℝ) : bco (uB k ω b) k = b := by funext j; simp [bco, uB]
theorem bco_ne {k j : ℕ} (h : j ≠ k) (ω : Lz E n) (b : Fin n → ℝ) : bco (uB k ω b) j = bco ω j := by funext i; simp [bco, uB, Function.update_of_ne h]
theorem uA_self (k : ℕ) (ω : Lz E n) (a : E) : (uA k ω a).2 k = a := by simp [uA]
theorem uA_ne {k j : ℕ} (h : j ≠ k) (ω : Lz E n) (a : E) : (uA k ω a).2 j = ω.2 j := by simp [uA, Function.update_of_ne h]

theorem rpz_meas {q : Lz E n → ℕ → Ed n} {e : Lz E n → ℕ → E} (H : Adp q e) (r k : ℕ) :
    Measurable fun p : Lz E n × (Fin n → E) => rpz (q p.1) (e p.1) p.1.2 (bco p.1) k r p.2 := by
  induction r generalizing k with
  | zero => exact measurable_snd
  | succ r ih =>
    have a1 : Measurable fun p : Lz E n × (Fin n → E) => p.1.2 k := by fun_prop
    have a2 := rpf_meas.comp (((H.me k).comp measurable_fst).prodMk (((bco_meas k).comp measurable_fst).prodMk (ih (k + 1))))
    exact rpb_meas.comp (((H.mq k).comp measurable_fst).prodMk (a1.prodMk a2))

/-- **The law of the matrix built from fresh replies** is Gaussian, also jointly with everything that does not use the replies from step `k` on. -/
theorem rpz_law (ν : Measure ℝ) [IsProbabilityMeasure ν] {q : Lz E n → ℕ → Ed n} {e : Lz E n → ℕ → E} (H : Adp q e) (r k : ℕ) {Φ : Lz E n × (Fin n → E) → ℝ≥0∞} (mΦ : Measurable Φ)
    (iB : ∀ j, k ≤ j → ∀ ω b z, Φ (uB j ω b, z) = Φ (ω, z)) (iA : ∀ j, k ≤ j → ∀ ω a z, Φ (uA j ω a, z) = Φ (ω, z)) :
    ∫⁻ ω, ∫⁻ m, Φ (ω, rpz (q ω) (e ω) ω.2 (bco ω) k r m) ∂(Measure.pi fun _ : Fin n => stdGaussian E) ∂(lzm ν E n) = ∫⁻ ω, ∫⁻ m, Φ (ω, m) ∂(Measure.pi fun _ : Fin n => stdGaussian E) ∂(lzm ν E n) := by
  induction r generalizing k Φ with
  | zero => rfl
  | succ r ih =>
    set gM : Measure (Fin n → E) := Measure.pi fun _ : Fin n => stdGaussian E
    -- one fewer step
    let Φ' : Lz E n × (Fin n → E) → ℝ≥0∞ := fun p => Φ (p.1, rpb (q p.1 k) (p.1.2 k) (rpf (e p.1 k) (bco p.1 k) p.2))
    have a1 : Measurable fun p : Lz E n × (Fin n → E) => p.1.2 k := by fun_prop
    have a2 : Measurable fun p : Lz E n × (Fin n → E) => rpf (e p.1 k) (bco p.1 k) p.2 := rpf_meas.comp (((H.me k).comp measurable_fst).prodMk (((bco_meas k).comp measurable_fst).prodMk measurable_snd))
    have mΦ' : Measurable Φ' := mΦ.comp (measurable_fst.prodMk (rpb_meas.comp (((H.mq k).comp measurable_fst).prodMk (a1.prodMk a2))))
    have s1 := ih (k + 1) (Φ := Φ') mΦ' (fun j hj ω b z => by
        simp only [Φ', H.qB k j (by omega), H.eB k j (by omega), bco_ne (show k ≠ j by omega)]
        exact iB j (by omega) ω b _) (fun j hj ω a z => by
        simp only [Φ', H.qA k j (by omega), H.eA k j (by omega), uA_ne (show k ≠ j by omega)]
        exact iA j (by omega) ω a _)
    refine Eq.trans s1 ?_
    -- a fresh column
    have mF : Measurable fun ω => ∫⁻ z, Φ' (ω, z) ∂gM := mΦ'.lintegral_prod_right'
    refine ((uB_mp ν k).lintegral_comp mF).symm.trans ((lintegral_prod _ (mF.comp (uB_mp ν k).measurable).aemeasurable).trans ?_)
    let Φ2 : Lz E n × (Fin n → E) → ℝ≥0∞ := fun p => Φ (p.1, rpb (q p.1 k) (p.1.2 k) p.2)
    have mΦ2 : Measurable Φ2 := mΦ.comp (measurable_fst.prodMk (rpb_meas.comp (((H.mq k).comp measurable_fst).prodMk (a1.prodMk measurable_snd))))
    have s2 (ω : Lz E n) : ∫⁻ b, ∫⁻ z, Φ' (uB k ω b, z) ∂gM ∂(Measure.pi fun _ : Fin n => g1) = ∫⁻ z, Φ2 (ω, z) ∂gM := by
      have e1 (b : Fin n → ℝ) (z : Fin n → E) : Φ' (uB k ω b, z) = Φ2 (ω, rpf (e ω k) b z) := by
        simp only [Φ', Φ2, H.qB k k le_rfl, H.eB k k le_rfl, bco_self]
        exact iB k le_rfl ω b _
      simp only [e1]
      have m1 : Measurable fun p : (Fin n → ℝ) × (Fin n → E) => rpf (e ω k) p.1 p.2 := rpf_meas.comp (measurable_const.prodMk measurable_id)
      have m2 : Measurable fun z => Φ2 (ω, z) := mΦ2.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_prod (fun p : (Fin n → ℝ) × (Fin n → E) => Φ2 (ω, rpf (e ω k) p.1 p.2)) (m2.comp m1).aemeasurable, ← lintegral_map m2 m1, rpf_law (H.ue ω k)]
    refine Eq.trans (lintegral_congr s2) ?_
    -- a fresh vector
    have mF2 : Measurable fun ω => ∫⁻ z, Φ2 (ω, z) ∂gM := mΦ2.lintegral_prod_right'
    refine ((uA_mp ν k).lintegral_comp mF2).symm.trans ((lintegral_prod _ (mF2.comp (uA_mp ν k).measurable).aemeasurable).trans ?_)
    refine lintegral_congr fun ω => ?_
    have e1 (a : E) (z : Fin n → E) : Φ2 (uA k ω a, z) = Φ (ω, rpb (q ω k) a z) := by
      simp only [Φ2, H.qA k k le_rfl, uA_self]
      exact iA k le_rfl ω a _
    change ∫⁻ a, ∫⁻ z, Φ2 (uA k ω a, z) ∂gM ∂(stdGaussian E) = _
    simp only [e1]
    have m1 : Measurable fun p : E × (Fin n → E) => rpb (q ω k) p.1 p.2 := rpb_meas.comp (measurable_const.prodMk measurable_id)
    have m2 : Measurable fun z => Φ (ω, z) := mΦ.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_prod (fun p : E × (Fin n → E) => Φ (ω, rpb (q ω k) p.1 p.2)) (m2.comp m1).aemeasurable, ← lintegral_map m2 m1, rpb_law (H.uq ω k)]

/-- The column of features and the matrix are independent. -/
theorem rpz_gco (ν : Measure ℝ) [IsProbabilityMeasure ν] {q : Lz E n → ℕ → Ed n} {e : Lz E n → ℕ → E} (H : Adp q e) (N : ℕ) :
    ((lzm ν E n).prod (Measure.pi fun _ : Fin n => stdGaussian E)).map (fun p => (gco p.1, rpz (q p.1) (e p.1) p.1.2 (bco p.1) 0 N p.2)) = (Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => stdGaussian E) := by
  set gM : Measure (Fin n → E) := Measure.pi fun _ : Fin n => stdGaussian E
  have m1 : Measurable fun p : Lz E n × (Fin n → E) => (gco p.1, rpz (q p.1) (e p.1) p.1.2 (bco p.1) 0 N p.2) := (gco_meas.comp measurable_fst).prodMk (rpz_meas H N 0)
  have g : MeasurePreserving (gco : Lz E n → Fin n → ℝ) (lzm ν E n) (Measure.pi fun _ : Fin n => ν) := by
    have a := measurePreserving_pi (fun _ : Fin n => rwm ν) (fun _ : Fin n => ν) fun _ => (measurePreserving_fst (μ := ν) (ν := Measure.infinitePi fun _ : ℕ => g1))
    exact a.comp measurePreserving_fst
  refine Measure.ext_of_lintegral _ fun F mF => ?_
  have m2 : Measurable fun p : Lz E n × (Fin n → E) => F (gco p.1, p.2) := mF.comp ((gco_meas.comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_map mF m1]
  refine (lintegral_prod _ (mF.comp m1).aemeasurable).trans ((rpz_law ν H N 0 (Φ := fun p => F (gco p.1, p.2)) m2 (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)).trans ?_)
  rw [lintegral_prod _ mF.aemeasurable]
  have m3 : Measurable fun a => ∫⁻ z, F (a, z) ∂gM := mF.lintegral_prod_right'
  exact g.lintegral_comp m3

/-- The signed rows with features `a` and noise `z`. -/
def sgw (v : E) (a : Fin n → ℝ) (z : Fin n → E) (j : Fin n) : E := a j • v + (z j - ⟪z j, v⟫ • v)

/-- One signed row from its feature and noise. -/
theorem sgw_one {f : ℝ → ℝ} (D : Dns f) {d : ℕ} {v : Ed d} (hv : ‖v‖ = 1) : MeasurePreserving (fun p : ℝ × Ed d => p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) ((mlw f).prod (stdGaussian (Ed d))) (rlw f v) := by
  have mf := D.meas
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have mT : Measurable fun p : ℝ × Ed d => p.1 • v + (p.2 - ⟪p.2, v⟫ • v) := by fun_prop
  have mg : Measurable fun x : ℝ => ENNReal.ofReal (f x) := by fun_prop
  have r : ∫⁻ x, F x ∂(rlw f v) = ∫⁻ p, ENNReal.ofReal (f ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), v⟫) * F (p.1 • v + (p.2 - ⟪p.2, v⟫ • v)) ∂(g1.prod (stdGaussian (Ed d))) := by
    rw [rlw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF]
    conv_lhs => rw [← (spl_mp hv).map_eq]
    rw [lintegral_map (by fun_prop) mT]; rfl
  rw [lintegral_map mF mT, r, mlw, prod_withDensity_left mg]
  refine (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (mF.comp mT)).trans ?_
  refine lintegral_congr fun p => ?_
  have : ⟪p.1 • v + (p.2 - ⟪p.2, v⟫ • v), v⟫ = p.1 := by
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
  simp only [Pi.mul_apply, this, Function.comp]

/-- **The sample from the sources.** -/
theorem sgw_law {f : ℝ → ℝ} (D : Dns f) {d : ℕ} {v : Ed d} (hv : ‖v‖ = 1) [IsProbabilityMeasure (mlw f)] {q : Lz (Ed d) n → ℕ → Ed n} {e : Lz (Ed d) n → ℕ → Ed d} (H : Adp q e) (N : ℕ) :
    MeasurePreserving (fun p : Lz (Ed d) n × (Fin n → Ed d) => sgw v (gco p.1) (rpz (q p.1) (e p.1) p.1.2 (bco p.1) 0 N p.2)) ((lzm (mlw f) (Ed d) n).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d)))
      (Measure.pi fun _ : Fin n => rlw f v) := by
  have m1 : Measurable fun p : Lz (Ed d) n × (Fin n → Ed d) => (gco p.1, rpz (q p.1) (e p.1) p.1.2 (bco p.1) 0 N p.2) := (gco_meas.comp measurable_fst).prodMk (rpz_meas H N 0)
  have a : MeasurePreserving _ _ _ := ⟨m1, rpz_gco (mlw f) H N⟩
  have := rlw_prob D hv
  have b := (measurePreserving_arrowProdEquivProdArrow ℝ (Ed d) (Fin n) (fun _ => mlw f) (fun _ => stdGaussian (Ed d))).symm
  exact ((measurePreserving_pi (fun _ : Fin n => (mlw f).prod (stdGaussian (Ed d))) (fun _ : Fin n => rlw f v) fun _ => sgw_one D hv).comp b).comp a
end Full
