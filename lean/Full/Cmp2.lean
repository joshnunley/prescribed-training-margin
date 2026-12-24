import Full.Cmp1
/-! The data and the auxiliary vector coupled with a Gaussian matrix that is independent of the auxiliary vector and the margins. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- Means under a product. -/
theorem Mb.prod {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : Z × W → ℝ} {B : ℝ}
    (mF : Measurable F) (h0 : ∀ q, 0 ≤ F q) (h : ∀ z, Mb ν (fun w => F (z, w)) B) : Mb (μ.prod ν) F B := by
  rw [← Measure.compProd_const]
  exact Mb.comp mF h0 (Mb.const _) (Eventually.of_forall fun z => by rw [Kernel.const_apply]; exact h z)

/-- A coupling of a law `P` of data and auxiliary vector with an independent Gaussian matrix. -/
structure Cpl (Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))) (α' : Measure (Sb S E n)) (P : Measure (Dt S E n × E)) (V : ℝ) : Prop where
  pg : IsProbabilityMeasure Γ
  pa : IsProbabilityMeasure α'
  data : Γ.map (fun q => Sp q.1) = P
  ind : Γ.map (fun q => (q.1.1, q.2)) = α'.prod (be E n)
  cost : Mb Γ (fun q => ∑ i, ‖q.1.2 i - q.2 i‖ ^ 2) V
  nz : ∀ᵐ q ∂Γ, q.1.1.1 ≠ 0

theorem sqM_real (x y : Fin n → E) : sqM x y = ENNReal.ofReal (∑ i, ‖x i - y i‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]; rfl

theorem cpl_ex [Nontrivial E] [IsProbabilityMeasure π] {D g : Dt S E n × E → ℝ} (mD : Measurable D) (D0 : ∀ q, 0 ≤ D q) {P : Measure (Dt S E n × E)} [IsProbabilityMeasure P]
    (hP : P = ((nullLaw π E n).prod (stdGaussian E)).withDensity fun q => ENNReal.ofReal (D q)) (hg : ∀ q, 0 < D q → Real.log (D q) ≤ g q) {V : ℝ} (V0 : 0 ≤ V) (h : Mb P g V) :
    ∃ (Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))) (α' : Measure (Sb S E n)), Cpl Γ α' P (3 * V + 1) := by
  have mp := Sp_mp (π := π) (E := E) (n := n)
  have mS := Sp_meas (S := S) (E := E) (n := n)
  have mo := mD.ennreal_ofReal
  have mf : Measurable fun q => D (Sp q) := mD.comp mS
  have f1 : ∫⁻ q, ENNReal.ofReal (D (Sp q)) ∂((al π E n).prod (be E n)) = 1 := by
    have h1 := mp.lintegral_comp (f := fun q => ENNReal.ofReal (D q)) mo
    rw [h1]
    have h2 : P univ = 1 := measure_univ
    rwa [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  have tcm : TC (be E n) sqM 3 (ENNReal.ofReal 1) := tc_mat one_pos
  obtain ⟨Γ, α', p1, p2, e1, e2, e3⟩ := TC.ind (α := al π E n) tcm sqM_meas mf (fun q => D0 _) f1
  have hd : (((al π E n).prod (be E n)).withDensity fun q => ENNReal.ofReal (D (Sp q))).map Sp = P := by
    refine Measure.ext_of_lintegral _ fun F mF => ?_
    have mFS : Measurable fun q => F (Sp q) := mF.comp mS
    have mG : Measurable fun q => ENNReal.ofReal (D q) * F q := mo.mul mF
    have m2 : Measurable fun q => ENNReal.ofReal (D (Sp q)) := mo.comp mS
    rw [lintegral_map mF mS, lintegral_withDensity_eq_lintegral_mul _ m2 mFS, hP, lintegral_withDensity_eq_lintegral_mul _ mo mF]
    exact mp.lintegral_comp mG
  have hdata : Γ.map (fun q => Sp q.1) = P := by
    have := Measure.map_map (μ := Γ) mS measurable_fst
    rw [e1, hd] at this
    exact this.symm
  refine ⟨Γ, α', p1, p2, hdata, e2, ?_, ?_⟩
  · have m1 : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => ∑ i, ‖q.1.2 i - q.2 i‖ ^ 2 := by fun_prop
    refine Mb.of_lint m1 (fun q => Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity) ?_
    have h3 : Ent ((al π E n).prod (be E n)) (fun q => D (Sp q)) ≤ ENNReal.ofReal V :=
      ent_log mf (fun q => D0 _) rfl f1 (g := fun q => g (Sp q)) (Eventually.of_forall fun q hq => hg _ hq) (h.map mS hd)
    simp_rw [← sqM_real]
    refine e3.trans ((add_le_add (mul_le_mul_right h3 3) le_rfl).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num)]
    simp
  · have h4 : ∀ᵐ q ∂((al π E n).prod (be E n)), q.1.1 ≠ 0 := by
      have a1 : ∀ᵐ a ∂(al π E n), a.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae ne_zero_ae
      exact Measure.quasiMeasurePreserving_fst.ae a1
    have h5 : ∀ᵐ q ∂(Γ.map Prod.fst), q.1.1 ≠ 0 := by rw [e1]; exact (withDensity_absolutelyContinuous _ _).ae_le h4
    exact ae_of_ae_map measurable_fst.aemeasurable h5

namespace Cpl
variable {Γ : Measure ((Sb S E n × (Fin n → E)) × (Fin n → E))} {α' : Measure (Sb S E n)} {P : Measure (Dt S E n × E)} {V : ℝ} (H : Cpl Γ α' P V)
include H

theorem mdata : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => Sp q.1 := Sp_meas.comp measurable_fst
theorem mb_data {F : Dt S E n × E → ℝ} {B : ℝ} (hF : Mb P F B) : Mb Γ (fun q => F (Sp q.1)) B := hF.map (mdata H) H.data
theorem mb_ind {F : Sb S E n × (Fin n → E) → ℝ} {B : ℝ} (hF : Mb (α'.prod (be E n)) F B) : Mb Γ (fun q => F (q.1.1, q.2)) B :=
  hF.map (f := fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => (q.1.1, q.2)) (by fun_prop) H.ind

theorem mb_par {F : Dt S E n × E → ℝ} {G : Sb S E n → ℝ} (mG : Measurable G) (h : ∀ a w, F (Sp (a, w)) = G a) {B : ℝ} (hF : Mb P F B) : Mb α' G B := by
  have := H.pa
  have h1 := H.mb_data hF
  have h2 : Mb Γ (fun q => G q.1.1) B := by
    have e : (fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => F (Sp q.1)) = fun q => G q.1.1 := funext fun q => h q.1.1 q.1.2
    rwa [e] at h1
  have h3 : Mb (α'.prod (be E n)) (fun q => G q.1) B :=
    Mb.of_map (f := fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => (q.1.1, q.2)) (by fun_prop) H.ind (mG.comp measurable_fst) h2
  exact h3.of_map measurable_fst (by rw [Measure.map_fst_prod, measure_univ, one_smul]) mG

theorem sq_ind : Mb Γ (fun q => ∑ i, ‖q.2 i‖ ^ 2) (n * Module.finrank ℝ E) := by
  have := H.pa
  have h1 : Mb (be E n) (fun y : Fin n → E => ∑ i, ‖y i‖ ^ 2) (n * Module.finrank ℝ E) := ⟨rows_int.1, rows_int.2.le⟩
  exact H.mb_ind (h1.map (f := Prod.snd) (ν := α'.prod (be E n)) measurable_snd (by rw [Measure.map_snd_prod, measure_univ, one_smul]))

omit H in
theorem _root_.Full.be_inner (u : E) (hu : ‖u‖ ≤ 1) : Mb (be E n) (fun y : Fin n → E => ∑ i, ⟪y i, u⟫ ^ 2) n := by
  have h3 : Mb (stdGaussian E) (fun x : E => ⟪x, u⟫ ^ 2) 1 := by
    have e : (fun x : E => ⟪x, u⟫ ^ 2) = fun x => ⟪x, u⟫ * ⟪x, u⟫ := funext fun x => sq _
    rw [e]
    exact ⟨inner_sq_int u u, by rw [inner_cov, real_inner_self_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hu⟩
  have h2 (i : Fin n) : Mb (be E n) (fun y : Fin n → E => ⟪y i, u⟫ ^ 2) 1 :=
    h3.map (measurable_pi_apply i) (measurePreserving_eval (fun _ : Fin n => stdGaussian E) i).map_eq
  exact (Mb.sum fun i (_ : i ∈ Finset.univ) => h2 i).le (by simp)

omit H in
theorem _root_.Full.dr_sum_meas : Measurable fun q : Sb S E n × (Fin n → E) => ∑ i, ⟪q.2 i, dr q.1.1⟫ ^ 2 := by
  have m1 : Measurable fun q : Sb S E n × (Fin n → E) => dr q.1.1 := dr_meas.comp (by fun_prop)
  exact Finset.measurable_fun_sum _ fun i _ => (Measurable.inner (by fun_prop) m1).pow_const 2

theorem inner_ind : Mb Γ (fun q => ∑ i, ⟪q.2 i, dr q.1.1.1⟫ ^ 2) n := by
  have := H.pa
  obtain ⟨F, hF⟩ : ∃ F : Sb S E n × (Fin n → E) → ℝ, F = fun q => ∑ i, ⟪q.2 i, dr q.1.1⟫ ^ 2 := ⟨_, rfl⟩
  have h3 (a : Sb S E n) : Mb (be E n) (fun w => F (a, w)) n := by rw [hF]; exact be_inner (dr a.1) (dr_le a.1)
  have h0 (q : Sb S E n × (Fin n → E)) : 0 ≤ F q := by rw [hF]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have mF : Measurable F := by rw [hF]; exact dr_sum_meas
  have h4 : Mb (α'.prod (be E n)) F n := Mb.prod mF h0 h3
  rw [hF] at h4
  exact H.mb_ind h4

/-- Distance of the data matrix from the independent matrix. -/
theorem dist {M : ℝ} (hM : Mb P (fun q => ‖dx q.1‖ ^ 2) M) : Mb Γ (fun q => ∑ i, ‖((Sp q.1).1.1 i).2 - q.2 i‖ ^ 2) (4 * M + 10 * V + 8 * n) := by
  have h1 := (((H.mb_data hM).cmul (a := 4) (by norm_num)).add (H.cost.cmul (a := 10) (by norm_num))).add (H.inner_ind.cmul (a := 8) (by norm_num))
  have m0 := mdata H
  refine h1.mono ?_ (Eventually.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _) (H.nz.mono fun q hq => ?_)
  · have : Measurable fun q : (Sb S E n × (Fin n → E)) × (Fin n → E) => ∑ i, ‖((Sp q.1).1.1 i).2 - q.2 i‖ ^ 2 :=
      Finset.measurable_fun_sum _ fun i _ => (((by fun_prop : Measurable fun w : Dt S E n × E => (w.1.1 i).2).comp m0).sub (by fun_prop)).norm.pow_const 2
    exact this.aestronglyMeasurable
  · have hu := dr_norm hq
    have h2 (i : Fin n) : ‖((Sp q.1).1.1 i).2 - q.2 i‖ ^ 2 ≤ 4 * ⟪((Sp q.1).1.1 i).2, dr q.1.1.1⟫ ^ 2 + 10 * ‖q.1.2 i - q.2 i‖ ^ 2 + 8 * ⟪q.2 i, dr q.1.1.1⟫ ^ 2 := by
      have := row_dist hu.le (q.1.1.2.1 i).2 (q.1.2 i) (q.2 i)
      have e : ⟪((Sp q.1).1.1 i).2, dr q.1.1.1⟫ = (q.1.1.2.1 i).2 := rwz_inner hu _ _
      rw [e]; exact this
    refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := rm_sum (fun i => ((Sp q.1).1.1 i).2) (dr q.1.1.1)
    rw [hu, one_pow, mul_one] at h3
    have : ∑ i, ⟪((Sp q.1).1.1 i).2, dr q.1.1.1⟫ ^ 2 ≤ ‖dx (Sp q.1).1‖ ^ 2 := h3
    linarith
end Cpl
end Full
