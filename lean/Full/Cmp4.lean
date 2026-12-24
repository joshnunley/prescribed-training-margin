import Full.Cmp3
/-! Integrated comparison of determinants. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} {n : ℕ} {t : ℝ≥0}

theorem Ph_abs {b : ℝ} (hb : 0 < b) (L : ℝ) {K : ℝ} {t : Fin n → ℝ} (ht : ∀ i, |t i| ≤ K) (x : Fin n → E) :
    |Ph b (Om L t x)| ≤ Module.finrank ℝ E * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * ∑ i, ‖x i‖ ^ 2)) := by
  have h1 := Ph_low hb (Om_symm L t x)
  have h2 := Ph_up hb L t x
  have h3 : ∑ i, |t i| * ‖x i‖ ^ 2 ≤ K * ∑ i, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)
  have h30 : 0 ≤ ∑ i, |t i| * ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have h4 : (2 * b)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |t i| * ‖x i‖ ^ 2) ≤ (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * ∑ i, ‖x i‖ ^ 2)) := by gcongr
  have h40 : 0 ≤ (2 * b)⁻¹ * ((n : ℝ)⁻¹ * ∑ i, |t i| * ‖x i‖ ^ 2) := by positivity
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
  have d0 : 0 ≤ d := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log b)) d0
  have h6 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (L ^ 2 + b ^ 2) / 2)) d0
  have h7 := mul_nonneg d0 (abs_nonneg (Real.log b))
  have h8 := mul_nonneg d0 (abs_nonneg (Real.log (L ^ 2 + b ^ 2) / 2))
  rw [abs_le]; constructor <;> linarith

/-- Constants for the weights. -/
structure Wk (h h1 h2 : S → ℝ → ℝ) (p K : ℝ) : Prop where
  K0 : 0 ≤ K
  bd : ∀ m w, |tv (xw h h1 h2 p m w)| ≤ K
  lip : ∀ m u w, |tv (xw h h1 h2 p m u) - tv (xw h h1 h2 p m w)| ≤ K * |u - w|

theorem Smo.wk [Nonempty S] (T : Smo h h1 h2 c C Λ) (hp : p < 1) (h0 : 0 ≤ p) : ∃ K, Wk h h1 h2 p K := by
  obtain ⟨K, K0, hK⟩ := T.xw_bl hp h0
  have a0 := T.ratio_pos
  refine ⟨K / (c / C) + K * ((c / C) ^ 2)⁻¹, by positivity, fun m w => ?_, fun m u w => ?_⟩
  · exact (tv_abs a0 (T.xw_low hp m w) ((hK m).bd w)).trans (le_add_of_nonneg_right (by positivity))
  · refine (tv_lip a0 (T.xw_low hp m u) (T.xw_low hp m w)).trans ?_
    have h3 := mul_le_mul_of_nonneg_right ((hK m).lip u w) (by positivity : 0 ≤ ((c / C) ^ 2)⁻¹)
    have h4 : 0 ≤ K / (c / C) * |u - w| := by positivity
    linarith

/-- Error in the comparison, divided by the number of rows. -/
def erc (d n b K η r M2 M6 D V : ℝ) : ℝ := (2 * b)⁻¹ * K * (1 / 2 * (η * (d * (M6 * (n⁻¹) ^ 4)) + D / η) +
      (n⁻¹ * (n⁻¹ * (r / 2 * (4 * M2 + 10 * V + 8 * n) + (n * d + d * M2) / r))))

theorem Ph_mcomp {X : Type*} [MeasurableSpace X] {f : X → Fin n → ℝ} {g : X → Fin n → E} (mf : Measurable f) (mg : Measurable g) (b L : ℝ) :
    Measurable fun q => Ph b (Om L (f q) (g q)) := by
  have m1 : Measurable fun q => (f q, g q) := mf.prodMk mg
  have m2 := Measurable.comp (g := fun q : (Fin n → ℝ) × (Fin n → E) => Ph b (Om L q.1 q.2)) (Ph_meas b L) m1
  exact m2

theorem tv_mcomp {X : Type*} [MeasurableSpace X] {f : X → Fin n → ℝ} (mf : Measurable f) : Measurable fun q => fun i => tv (f q i) :=
  measurable_pi_lambda _ fun i => tv_meas.comp (measurable_pi_iff.mp mf i)

theorem Wk.meas_xs (mx : Measurable fun a : Sb S E n => xs h h1 h2 p a) (b L : ℝ) :
    Measurable fun q : Sb S E n × (Fin n → E) => Ph b (Om L (fun i => tv (xs h h1 h2 p q.1 i)) q.2) :=
  Ph_mcomp (f := fun q : Sb S E n × (Fin n → E) => fun i => tv (xs h h1 h2 p q.1 i)) (g := fun q => q.2) ((tv_mcomp mx).comp measurable_fst) measurable_snd b L

/-- Mean over the independent matrix. -/
theorem Wk.ind_mean {K : ℝ} (W : Wk h h1 h2 p K) (mx : Measurable fun a : Sb S E n => xs h h1 h2 p a) {b : ℝ} (hb : 0 < b) (L : ℝ) {α' : Measure (Sb S E n)} [IsProbabilityMeasure α'] :
    Integrable (fun q : Sb S E n × (Fin n → E) => Ph b (Om L (fun i => tv (xs h h1 h2 p q.1 i)) q.2)) (α'.prod (be E n)) ∧
    ∫ q, Ph b (Om L (fun i => tv (xs h h1 h2 p q.1 i)) q.2) ∂(α'.prod (be E n)) = ∫ a, Fd E b L (fun i => tv (xs h h1 h2 p a i)) ∂α' := by
  have m := Wk.meas_xs mx b L
  have i1 : Integrable (fun q : Sb S E n × (Fin n → E) => ∑ i, ‖q.2 i‖ ^ 2) (α'.prod (be E n)) := (rows_int (E := E) (n := n)).1.comp_snd α'
  have i2 : Integrable (fun q : Sb S E n × (Fin n → E) => Module.finrank ℝ E * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * ∑ i, ‖q.2 i‖ ^ 2))) (α'.prod (be E n)) :=
    (integrable_const _).add (((i1.const_mul K).const_mul _).const_mul _)
  have i := i2.mono' m.aestronglyMeasurable (Eventually.of_forall fun q => Ph_abs hb L (fun i => W.bd _ _) q.2)
  exact ⟨i, integral_prod _ i⟩

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hρ : Sph ρ) (hp : p < 1) (L : ℝ) {b R K : ℝ} (hb : 0 < b) (W : Wk h h1 h2 p K)
include T hρ hp hb W

/-- Crude bound for the mean determinant. -/
theorem Ph_crude {M : ℝ} (hM : Mb (dl ch ρ n t) (fun ω => ‖dx ω‖ ^ 2) M) :
    Integrable (fun ω => Ph b (AA h1 h2 p ch ρ n t L ω)) (dl ch ρ n t) ∧ ∫ ω, |Ph b (AA h1 h2 p ch ρ n t L ω)| ∂(dl ch ρ n t) ≤
      Module.finrank ℝ E * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|) + (2 * b)⁻¹ * ((n : ℝ)⁻¹ * (K * (Module.finrank ℝ E * M))) := by
  have := dl_prob ch n t hρ
  have K0 := W.K0
  have m := T.AA_meas (n := n) (t := t) ch hρ hp L b
  have h1 := (Mb.const (μ := dl ch ρ n t) (Module.finrank ℝ E * (|Real.log b| + |Real.log (L ^ 2 + b ^ 2) / 2|))).add
    ((((hM.cmul (a := Module.finrank ℝ E) (Nat.cast_nonneg _)).cmul K0).cmul (a := (n : ℝ)⁻¹) (by positivity)).cmul (a := (2 * b)⁻¹) (by positivity))
  have h2 := h1.mono m.abs.aestronglyMeasurable (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun ω => by
    refine (Ph_abs hb L (fun i => W.bd _ _) _).trans (add_le_add le_rfl ?_)
    have := rows_sq fun i => (ω.1 i).2
    have e : dx ω = rm fun i => (ω.1 i).2 := rfl
    rw [e]; gcongr)
  exact ⟨(integrable_norm_iff m.aestronglyMeasurable).mp h2.1, h2.2⟩

/-- Comparison at one point. -/
theorem cmp_pt (hn : 0 < n) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) (q : (Sb S E n × (Fin n → E)) × (Fin n → E)) :
    Ph b (AA h1 h2 p ch ρ n t L (Sp q.1).1) ≤ Ph b (Om L (fun i => tv (xs h h1 h2 p q.1.1 i)) q.2) +
      n * ((2 * b)⁻¹ * K * (1 / 2 * (η * (Module.finrank ℝ E * (‖dx (Sp q.1).1‖ ^ 6 * ((n : ℝ)⁻¹) ^ 4)) + ‖dl' ch ρ n t (Sp q.1)‖ ^ 2 / η) +
      ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (r / 2 * ∑ i, ‖((Sp q.1).1.1 i).2 - q.2 i‖ ^ 2 + (∑ i, ‖q.2 i‖ ^ 2 + ∑ i, ‖((Sp q.1).1.1 i).2‖ ^ 2) / r)))) ) := by
  refine cmp_one hn hb W.K0 hη hr L (x := fun i => ((Sp q.1).1.1 i).2) (fun i => ?_) fun i => W.bd _ _
  have e := xs_Sp (h := h) (h1 := h1) (h2 := h2) (p := p) q.1.1 q.1.2 i
  rw [← e]
  refine (W.lip _ _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) W.K0)
  rw [dl', inner_sub_right, abs_sub_comm]; rfl

/-- **Comparison of the mean determinants.** -/
theorem cmp_int (hn : 0 < n) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) {P : Measure (Dt S E n × E)} (hP : P.map Prod.fst = dl ch ρ n t)
    {Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))} {α' : Measure (Sb S E n)} {V M2 M6 D : ℝ} (H : Cpl Γ α' P V)
    (i2 : Mb (dl ch ρ n t) (fun ω => ‖dx ω‖ ^ 2) M2) (i6 : Mb (dl ch ρ n t) (fun ω => ‖dx ω‖ ^ 6) M6) (hD : Mb P (fun q => ‖dl' ch ρ n t q‖ ^ 2) D) :
    ∫ ω, Ph b (AA h1 h2 p ch ρ n t L ω) ∂(dl ch ρ n t) ≤ ∫ a, Fd E b L (fun i => tv (xs h h1 h2 p a i)) ∂α' + n * erc (Module.finrank ℝ E) n b K η r M2 M6 D V := by
  have := H.pa
  have K0 := W.K0
  have mS : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => Sp q.1 := H.mdata
  have mS1 : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => (Sp q.1).1 := measurable_fst.comp mS
  have e1 : Γ.map (fun q => (Sp q.1).1) = dl ch ρ n t := by
    rw [← hP, ← H.data, Measure.map_map measurable_fst mS]; rfl
  have m1 := T.AA_meas (n := n) (t := t) ch hρ hp L b
  have a1 := (T.Ph_crude ch hρ hp L hb W i2).1
  have b1 : Integrable (fun q => Ph b (AA h1 h2 p ch ρ n t L (Sp q.1).1)) Γ := by
    rw [← e1] at a1; exact a1.comp_measurable mS1
  have b2 : ∫ ω, Ph b (AA h1 h2 p ch ρ n t L ω) ∂(dl ch ρ n t) = ∫ q, Ph b (AA h1 h2 p ch ρ n t L (Sp q.1).1) ∂Γ := by
    rw [← e1, integral_map mS1.aemeasurable m1.aestronglyMeasurable]
  obtain ⟨c1, c2⟩ := W.ind_mean (T.xs_meas (E := E) (n := n) hp) hb L (α' := α')
  have mI : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => (q.1.1, q.2) := by fun_prop
  have d1 : Integrable (fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => Ph b (Om L (fun i => tv (xs h h1 h2 p q.1.1 i)) q.2)) Γ := by
    rw [← H.ind] at c1; exact c1.comp_measurable mI
  have d2 : ∫ q : (Sb S E n × (Fin n → E)) × (Fin n → E), Ph b (Om L (fun i => tv (xs h h1 h2 p q.1.1 i)) q.2) ∂Γ = ∫ a, Fd E b L (fun i => tv (xs h h1 h2 p a i)) ∂α' := by
    rw [← c2, ← H.ind, integral_map mI.aemeasurable (by rw [H.ind]; exact c1.aestronglyMeasurable)]
  have j2 := i2.map mS1 e1
  have j6 := i6.map mS1 e1
  have jD := H.mb_data hD
  have jd := H.dist (M := M2) (by have := i2.map (f := Prod.fst) measurable_fst hP; exact this)
  have js := H.sq_ind
  have jr : Mb Γ (fun q => ∑ i, ‖((Sp q.1).1.1 i).2‖ ^ 2) (Module.finrank ℝ E * M2) := by
    refine (j2.cmul (a := Module.finrank ℝ E) (Nat.cast_nonneg _)).mono ?_ (Eventually.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _) (Eventually.of_forall fun q => rows_sq _)
    have : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => ∑ i, ‖((Sp q.1).1.1 i).2‖ ^ 2 :=
      Finset.measurable_fun_sum _ fun i _ => ((by fun_prop : Measurable fun w : Dt S E n => (w.1 i).2).comp mS1).norm.pow_const 2
    exact this.aestronglyMeasurable
  have jE : Mb Γ (fun q => n * ((2 * b)⁻¹ * K * (1 / 2 * (η * (Module.finrank ℝ E * (((n : ℝ)⁻¹) ^ 4 * ‖dx (Sp q.1).1‖ ^ 6)) + η⁻¹ * ‖dl' ch ρ n t (Sp q.1)‖ ^ 2) +
      ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (r / 2 * ∑ i, ‖((Sp q.1).1.1 i).2 - q.2 i‖ ^ 2 + r⁻¹ * (∑ i, ‖q.2 i‖ ^ 2 + ∑ i, ‖((Sp q.1).1.1 i).2‖ ^ 2))))) ))
      (n * ((2 * b)⁻¹ * K * (1 / 2 * (η * (Module.finrank ℝ E * (((n : ℝ)⁻¹) ^ 4 * M6)) + η⁻¹ * D) +
      ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (r / 2 * (4 * M2 + 10 * V + 8 * n) + r⁻¹ * (n * Module.finrank ℝ E + Module.finrank ℝ E * M2))))))) :=
    ((((((j6.cmul (by positivity)).cmul (Nat.cast_nonneg _)).cmul hη.le).add (jD.cmul (by positivity))).cmul (by norm_num)).add
      ((((jd.cmul (by positivity)).add ((js.add jr).cmul (by positivity))).cmul (by positivity)).cmul (by positivity)) |>.cmul (by positivity)).cmul (Nat.cast_nonneg _)
  have key := integral_mono b1 (d1.add jE.1) fun q => by
    refine (T.cmp_pt ch hρ hp L hb W hn hη hr q).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    congr 3; ring
  rw [b2]
  refine key.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add d1 jE.1, d2]
  refine add_le_add le_rfl (jE.2.trans (le_of_eq ?_))
  unfold erc; ring
end Smo
end Full
