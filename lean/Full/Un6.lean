import Full.Un5
import Full.Theorem2
import Full.Exs2
/-! **The candidate in the model of the paper**: joint laws, fewer rows and the ratio slightly above `u²`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {f s g : ℝ → ℝ} {d n m : ℕ} {r p : ℝ}

/-- Selecting coordinates of independent copies. -/
theorem pi_sub {X ι κ : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {e : ι → κ} (he : Function.Injective e) :
    MeasurePreserving (fun (x : κ → X) (i : ι) => x (e i)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  refine ⟨by fun_prop, ?_⟩
  have h : iIndepFun (fun (j : κ) (x : κ → X) => x j) (Measure.pi fun _ => μ) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)).mp (h.precomp he)
  rw [h2]
  congr 1; funext i
  exact (measurePreserving_eval (fun _ : κ => μ) (e i)).map_eq

/-- The first `m` of `n` rows. -/
def fst (h : m ≤ n) {X : Type} (x : Fin n → X) : Fin m → X := fun i => x (Fin.castLE h i)

theorem fst_meas (h : m ≤ n) {X : Type} [MeasurableSpace X] : Measurable (fst h : (Fin n → X) → _) := by unfold fst; fun_prop

theorem smp_fst [Nontrivial (Ed d)] {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} (ch : Chan π h) (hm : m ≤ n) : MeasurePreserving (fun q : Ed d × (Fin n → S × Ed d) => (q.1, fst hm q.2)) (smp π h d n) (smp π h d m) := by
  have mT : Measurable fun q : Ed d × (Fin n → S × Ed d) => (q.1, fst hm q.2) := measurable_fst.prodMk ((fst_meas hm).comp measurable_snd)
  have hρ := sphU_sph (E := Ed d)
  refine ⟨mT, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  rw [lintegral_map mF mT, smp_lint ch mF]
  refine (smp_lint ch (mF.comp mT)).trans (lintegral_congr_ae (hρ.nm.mono fun v hv => ?_))
  have : IsProbabilityMeasure (rt ch v) := (rw1 (Ed d) ch).tr_prob hv
  exact (pi_sub (rt ch v) (Fin.castLE_injective hm)).lintegral_comp (f := fun x => F (v, x)) (mF.comp measurable_prodMk_left)

/-- Law of a signed row with direction `v`. -/
def rlw (f : ℝ → ℝ) (v : Ed d) : Measure (Ed d) := (stdGaussian (Ed d)).withDensity fun x => ENNReal.ofReal (f ⟪x, v⟫)

theorem rlw_prob (D : Dns f) {v : Ed d} (hv : ‖v‖ = 1) : IsProbabilityMeasure (rlw f v) := (rx (Ed d) D).tr_prob hv

theorem rx_row (D : Dns f) (ch : Chan dU (U1 f)) (v : Ed d) : MeasurePreserving Prod.snd (rt ch v) (rlw f v) := by
  refine ⟨measurable_snd, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  have mf := D.meas
  have mg : Measurable fun x : Ed d => ENNReal.ofReal (f ⟪x, v⟫) := by fun_prop
  have mg' : Measurable fun q : Unit × Ed d => ENNReal.ofReal (f ⟪q.2, v⟫) := by fun_prop
  have mF2 : Measurable fun q : Unit × Ed d => F q.2 := mF.comp measurable_snd
  rw [lintegral_map mF measurable_snd, rlw]
  change ∫⁻ q : Unit × Ed d, F q.2 ∂((dU.prod (stdGaussian (Ed d))).withDensity fun q => ENNReal.ofReal (f ⟪q.2, v⟫)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mg' mF2, lintegral_withDensity_eq_lintegral_mul _ mg mF, dU, Measure.dirac_prod, lintegral_map (mg'.mul mF2) measurable_prodMk_left]
  rfl

theorem rlw_pi (D : Dns f) {v : Ed d} (hv : ‖v‖ = 1) (m : ℕ) : (Measure.pi fun _ : Fin m => stdGaussian (Ed d)).withDensity (fun x => ENNReal.ofReal (pfm f x v)) = Measure.pi fun _ : Fin m => rlw f v := by
  have mf := D.meas
  have h := pi_dens (ι := Fin m) (stdGaussian (Ed d)) (f := fun x => ENNReal.ofReal (f ⟪x, v⟫)) (by fun_prop) (rlw_prob D hv)
  refine Eq.trans (congrArg _ (funext fun x => ?_)) h
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => D.nn _

/-- The joint law of the direction and `m` signed rows. -/
def jm (D : Dns f) (d m : ℕ) : Measure (Ed d × (Fin m → Ed d)) := (rxs (Ed d) D m).jl (sphU (Ed d))

theorem jm_lint [Nontrivial (Ed d)] (D : Dns f) (m : ℕ) {F : Ed d × (Fin m → Ed d) → ℝ≥0∞} (mF : Measurable F) : ∫⁻ q, F q ∂(jm D d m) = ∫⁻ v, ∫⁻ x, F (v, x) ∂(Measure.pi fun _ : Fin m => rlw f v) ∂(sphU (Ed d)) := by
  have hρ := sphU_sph (E := Ed d)
  refine ((rxs (Ed d) D m).jl_lint hρ mF).trans (lintegral_congr_ae (hρ.nm.mono fun v hv => ?_))
  simp only
  rw [← rlw_pi D hv m]; rfl

theorem smp_jl [Nontrivial (Ed d)] (D : Dns f) (ch : Chan dU (U1 f)) (m : ℕ) : MeasurePreserving (fun q : Ed d × (Fin m → Unit × Ed d) => (q.1, rws q.2)) (smp dU (U1 f) d m) (jm D d m) := by
  have mT : Measurable fun q : Ed d × (Fin m → Unit × Ed d) => (q.1, rws q.2) := measurable_fst.prodMk (rws_meas.comp measurable_snd)
  have hρ := sphU_sph (E := Ed d)
  refine ⟨mT, Measure.ext_of_lintegral _ fun F mF => ?_⟩
  rw [lintegral_map mF mT, jm_lint D m mF]
  refine (smp_lint ch (mF.comp mT)).trans (lintegral_congr_ae (hρ.nm.mono fun v hv => ?_))
  have : IsProbabilityMeasure (rt ch v) := (rw1 (Ed d) ch).tr_prob hv
  have := rlw_prob D hv
  exact (measurePreserving_pi (fun _ : Fin m => rt ch v) (fun _ => rlw f v) fun _ => rx_row D ch v).lintegral_comp (f := fun x => F (v, x)) (mF.comp measurable_prodMk_left)

/-- **Ratios slightly above `r`** have a unique maximizer close to `p`, except for countably many. -/
theorem near_ratio {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} (ch : Chan π h) (hr : 0 < r) (hu : Uni (Psi π h) r p) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ a, 0 < a ∧ a < ε ∧ ∃ q, Uni (Psi π h) (r / (1 - a)) q ∧ |q - p| < δ := by
  obtain ⟨η, η0, hη⟩ := Uni.stab ch.psi_cont ch.psi_mono hr hu hδ
  set B := |Psi π h 0| + |Psi π h 1| with hB
  have hF (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : |Psi π h q| ≤ B := by
    have a := ch.psi_mono (left_mem_Icc.mpr zero_le_one) hq hq.1
    have b := ch.psi_mono hq (right_mem_Icc.mpr zero_le_one) hq.2
    rw [abs_le]; constructor <;> linarith [neg_abs_le (Psi π h 0), le_abs_self (Psi π h 1), abs_nonneg (Psi π h 0), abs_nonneg (Psi π h 1)]
  have B0 : 0 ≤ B := by positivity
  set c := min (min ε 1) (η / (B + 1)) with hc
  have c0 : 0 < c := lt_min (lt_min hε one_pos) (by positivity)
  have c1 : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have cnt : {a : ℝ | a ∈ Ioo 0 c ∧ ¬ ∃ q, Uni (Psi π h) (r / (1 - a)) q}.Countable := by
    have mt : MapsTo (fun a : ℝ => r / (1 - a)) {a : ℝ | a ∈ Ioo 0 c ∧ ¬ ∃ q, Uni (Psi π h) (r / (1 - a)) q} {r : ℝ | 0 < r ∧ ¬ ∃ p, Uni (Psi π h) r p} := fun a ha => ⟨div_pos hr (by linarith [ha.1.2]), ha.2⟩
    refine mt.countable_of_injOn (fun a ha b hb e => ?_) (unique_ratio ch)
    have a1 : 0 < 1 - a := by linarith [ha.1.2]
    have b1 : 0 < 1 - b := by linarith [hb.1.2]
    have e' : r / (1 - a) = r / (1 - b) := e
    rw [div_eq_div_iff a1.ne' b1.ne'] at e'
    have := mul_left_cancel₀ hr.ne' e'
    linarith
  obtain ⟨a, ha, hb⟩ := (cnt.dense_compl ℝ).inter_open_nonempty (Ioo 0 c) isOpen_Ioo ⟨c / 2, by constructor <;> linarith⟩
  have hq : ∃ q, Uni (Psi π h) (r / (1 - a)) q := by
    by_contra hn; exact hb ⟨ha, hn⟩
  obtain ⟨q, hq⟩ := hq
  have a1 : 0 < 1 - a := by linarith [ha.2]
  refine ⟨a, ha.1, ha.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)), q, hq, hη (fun x => (1 - a) * Psi π h x) (fun x hx => ?_) q hq.mem fun x hx => ?_⟩
  · have e : (1 - a) * Psi π h x - Psi π h x = -(a * Psi π h x) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos ha.1]
    have : a ≤ η / (B + 1) := ha.2.le.trans (min_le_right _ _)
    refine (mul_le_mul this (hF x hx) (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have e (y : ℝ) : Jp (fun x => (1 - a) * Psi π h x) r 0 y = (1 - a) * Jp (Psi π h) (r / (1 - a)) 0 y := by unfold Jp; field_simp
    have := mul_le_mul_of_nonneg_left (hq.max hx) a1.le
    change Jp _ r 0 x ≤ Jp _ r 0 q
    rw [e, e]; exact this
end Full
