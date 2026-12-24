import Full.Axs
/-! **Comparison of the posterior means of two channels with a common part**, second part: bounds on the common space. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {S' : Type} [MeasurableSpace S'] {π' : Measure S'} {h' : S' → ℝ → ℝ}
variable {f f1 f2 f3 : S → ℝ → ℝ} {θ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} {ρ : Measure E}

/-- Law of the coarser data. -/
theorem cf'_dl {X : Type} [MeasurableSpace X] {κ : Measure X} [IsProbabilityMeasure κ] (ch : Chan π h) (ch' : Chan π' h') (hρ : Sph ρ) {φ : (S × E) × X → S' × E} (mφ : Measurable φ) (t : ℝ≥0)
    (hφ : ∀ v : E, ‖v‖ = 1 → ((rt ch v).prod κ).map φ = rt ch' v) : ((dl ch ρ n t).prod (Measure.pi fun _ : Fin n => κ)).map (cf' φ) = dl ch' ρ n t := by
  have := hρ.prob
  have := jd_prob ch hρ n t
  set K := Measure.pi fun _ : Fin n => κ with hK
  have j := cf'_jl (n := n) ch ch' hρ mφ t hφ
  have m2 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.2, q.2) := by fun_prop
  have m1 : Measurable fun q : (E × Dt S E n) × (Fin n → X) => (q.1.1, cf' φ (q.1.2, q.2)) := Measurable.prodMk (by fun_prop) ((cf'_meas mφ).comp m2)
  have l1 : ((jd ch ρ n t).prod K).map (fun q => (q.1.2, q.2)) = (dl ch ρ n t).prod K := by
    have := Measure.map_prod_map (jd ch ρ n t) K (f := Prod.snd) (g := id) measurable_snd measurable_id
    rw [Measure.map_id, jd_snd ch hρ n t] at this
    exact this.symm
  rw [← l1, Measure.map_map (cf'_meas mφ) m2, ← jd_snd ch' hρ n t, ← j]
  exact (Measure.map_map measurable_snd m1).symm

theorem sq_two (a b x : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖x - a‖ ^ 2 + 2 * ‖x - b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by rw [← norm_neg (x - a), show a - b = -(x - a) + (x - b) by abel]; exact norm_add_le _ _
  nlinarith [norm_nonneg (a - b), sq_nonneg (‖x - a‖ - ‖x - b‖)]

/-- Data of the mixture channel on the common space. -/
def Dm (g : (S × ℝ) × (S × ℝ) → S × ℝ) (t : ℝ≥0) (q : E × ((Fin n → Yb S E) × E)) : Dt S E n := cf' fD (rd (Tr g) t q)
/-- Data without the rows on which the channels disagree. -/
def Dn (t : ℝ≥0) (q : E × ((Fin n → Yb S E) × E)) : Dt (S × Bool) E n :=
  (fun i => if (q.2.1 i).1 = true then (((q.2.1 i).2.1.1, true), rwz q.1 (q.2.1 i).2.1.2 (q.2.1 i).2.2.2.2) else (((q.2.1 i).2.2.2.1.1, false), (q.2.1 i).2.2.2.1.2), q.2.2 + √t • q.1)

theorem Dn_eq (g : (S × ℝ) × (S × ℝ) → S × ℝ) (t : ℝ≥0) (q : E × ((Fin n → Yb S E) × E)) : cf' fN (rd (Tr g) t q) = Dn t q := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [cf', rd, fN, Tr, Dn, sel]
  by_cases h : (q.2.1 i).1 = true
  · simp only [h, ite_true]
  · simp only [if_neg h, Bool.false_eq_true, ite_false]

theorem Dm_meas {g : (S × ℝ) × (S × ℝ) → S × ℝ} (mg : Measurable g) (t : ℝ≥0) : Measurable (Dm g t : E × ((Fin n → Yb S E) × E) → _) := (cf'_meas fD_meas).comp (rd_meas (Tr_meas mg) t)

/-- One half of the comparison. -/
theorem half (c1 : Chan π f1) (c2 : Chan π f2) (c3 : Chan π f3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) [IsProbabilityMeasure π] (cf : Chan π f) {g : (S × ℝ) × (S × ℝ) → S × ℝ} (mg : Measurable g)
    (hg : ((markLaw π f2).prod (markLaw π f3)).map g = markLaw π f) (hρ : Sph ρ) (t : ℝ≥0) :
    (Ms ρ (Yl π E θ f1 f2 f3) n).map (Dm g t) = dl (mx_chan c1 cf h0 h1) ρ n t ∧
    Mb (Ms ρ (Yl π E θ f1 f2 f3) n) (fun q => ‖dm (mx_chan c1 cf h0 h1) ρ n t (Dm g t q) - dm (fg_chan c1 one_chan h0 h1) ρ n t (Dn t q)‖ ^ 2)
      (2 * (qt (fg_chan c1 cf h0 h1) ρ n t - qt (mx_chan c1 cf h0 h1) ρ n t) + 2 * (qt (fg_chan c1 cf h0 h1) ρ n t - qt (fg_chan c1 one_chan h0 h1) ρ n t)) := by
  have := hρ.prob
  have := yl_prob (E := E) c1 c2 c3 h0 h1
  have mr := rd_meas (n := n) (Tr_meas (E := E) mg) t
  have L := rd_law (n := n) (fg_chan c1 cf h0 h1) hρ (Tr_meas mg) (fun v hv => Tr_law c1 c2 c3 h0 h1 cf mg hg hv) t
  have a1 := (coarse (n := n) (fg_chan c1 cf h0 h1) (mx_chan c1 cf h0 h1) hρ fD_meas t fun v hv => fD_law c1 cf h0 h1 hv).map mr L
  have a2 := (coarse (n := n) (fg_chan c1 cf h0 h1) (fg_chan c1 one_chan h0 h1) hρ fN_meas t fun v hv => fN_law c1 cf h0 h1 hv).map mr L
  simp only [Dn_eq] at a2
  have mD := Dm_meas (E := E) (n := n) mg t
  have mN : Measurable (Dn t : E × ((Fin n → Yb S E) × E) → _) := by
    have h2 : (fun q : E × ((Fin n → Yb S E) × E) => cf' fN (rd (Tr g) t q)) = Dn t := funext fun q => Dn_eq g t q
    rw [← h2]; exact (cf'_meas (n := n) (fN_meas (S := S) (E := E))).comp mr
  refine ⟨?_, ?_⟩
  · have l := cf'_dl (n := n) (fg_chan c1 cf h0 h1) (mx_chan c1 cf h0 h1) hρ fD_meas t fun v hv => fD_law c1 cf h0 h1 hv
    rw [← L, Measure.map_map (cf'_meas fD_meas) mr] at l
    exact l
  · refine Mb.mono ((a1.cmul two_pos.le).add (a2.cmul two_pos.le)) ?_ (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun q => sq_two _ _ _)
    exact ((((dm_meas _ n t hρ).comp mD).sub ((dm_meas _ n t hρ).comp mN)).norm.pow_const 2).aestronglyMeasurable

/-- Cost of a row on which the channels disagree. -/
def dsg (y : Yb S E) : ℝ := (if y.1 = true then 0 else 1) * (2 * y.2.2.1.1.2 ^ 2 + 2 * y.2.2.1.2.2 ^ 2)

theorem ind_mb (h0 : 0 ≤ θ) : Mb (bm θ) (fun a => if a = true then (0:ℝ) else 1) θ := by
  have mF : Measurable fun a : Bool => if a = true then (0:ℝ) else 1 := measurable_of_finite _
  have nF (a : Bool) : 0 ≤ if a = true then (0:ℝ) else 1 := by split_ifs <;> norm_num
  have e : ∫⁻ a, ENNReal.ofReal (if a = true then (0:ℝ) else 1) ∂(bm θ) = ENNReal.ofReal θ := by
    rw [bm_lint]; simp
  refine ⟨Integrable.of_bound mF.aestronglyMeasurable 1 (Eventually.of_forall fun a => by split_ifs <;> simp), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall nF) mF.aestronglyMeasurable, e, ENNReal.toReal_ofReal h0]

theorem dsg_mb (c1 : Chan π f1) (c2 : Chan π f2) (c3 : Chan π f3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {M2 M3 : ℝ} (b2 : Mb (markLaw π f2) (fun p => p.2 ^ 2) M2) (b3 : Mb (markLaw π f3) (fun p => p.2 ^ 2) M3) :
    Mb (Yl π E θ f1 f2 f3) dsg (θ * (2 * M2 + 2 * M3)) := by
  have := c1.prob
  have := mark_prob c1
  have := mark_prob c2
  have := mark_prob c3
  have := bm_prob h0 h1
  have a1 : Mb ((markLaw π f2).prod (markLaw π f3)) (fun r => 2 * r.1.2 ^ 2 + 2 * r.2.2 ^ 2) (2 * M2 + 2 * M3) := (b2.fst.cmul two_pos.le).add (b3.snd.cmul two_pos.le)
  have a2 : Mb ((markLaw π f1).prod (((markLaw π f2).prod (markLaw π f3)).prod ((π.prod (stdGaussian E)).prod (stdGaussian E)))) (fun y => 2 * y.2.1.1.2 ^ 2 + 2 * y.2.1.2.2 ^ 2) (2 * M2 + 2 * M3) :=
    Mb.snd (F := fun y : ((S × ℝ) × (S × ℝ)) × ((S × E) × E) => 2 * y.1.1.2 ^ 2 + 2 * y.1.2.2 ^ 2) (Mb.fst (F := fun r : (S × ℝ) × (S × ℝ) => 2 * r.1.2 ^ 2 + 2 * r.2.2 ^ 2) a1)
  have a3 := ind_mb h0
  refine ⟨a3.1.mul_prod a2.1, ?_⟩
  have e := integral_prod_mul (μ := bm θ) (ν := (markLaw π f1).prod (((markLaw π f2).prod (markLaw π f3)).prod ((π.prod (stdGaussian E)).prod (stdGaussian E)))) (fun a => if a = true then (0:ℝ) else 1) (fun y => 2 * y.2.1.1.2 ^ 2 + 2 * y.2.1.2.2 ^ 2)
  refine (le_of_eq e).trans (mul_le_mul a3.2 a2.2 (integral_nonneg fun y => by positivity) h0)

theorem rwz_diff (u : E) (z z' : ℝ) (w : E) : rwz u z w - rwz u z' w = (z - z') • u := by simp only [rwz, sub_smul]; abel

/-- **Comparison of two channels with a common part.** -/
theorem cmp [MeasurableEq S] (c1 : Chan π f1) (c2 : Chan π f2) (c3 : Chan π f3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) [IsProbabilityMeasure π] {M2 M3 : ℝ} (b2 : Mb (markLaw π f2) (fun p => p.2 ^ 2) M2)
    (b3 : Mb (markLaw π f3) (fun p => p.2 ^ 2) M3) (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) :
    ∃ Γ : Measure (Dt S E n × Dt S E n), IsProbabilityMeasure Γ ∧ Γ.map Prod.fst = dl (mx_chan c1 c2 h0 h1) ρ n t ∧ Γ.map Prod.snd = dl (mx_chan c1 c3 h0 h1) ρ n t ∧
      Mb Γ (fun q => ‖dm (mx_chan c1 c2 h0 h1) ρ n t q.1 - dm (mx_chan c1 c3 h0 h1) ρ n t q.2‖ ^ 2)
        (4 * ((qt (fg_chan c1 c2 h0 h1) ρ n t - qt (mx_chan c1 c2 h0 h1) ρ n t) + (qt (fg_chan c1 c2 h0 h1) ρ n t - qt (fg_chan c1 one_chan h0 h1) ρ n t) +
          (qt (fg_chan c1 c3 h0 h1) ρ n t - qt (mx_chan c1 c3 h0 h1) ρ n t) + (qt (fg_chan c1 c3 h0 h1) ρ n t - qt (fg_chan c1 one_chan h0 h1) ρ n t))) ∧
      Mb Γ (fun q => ∑ i, ‖(q.1.1 i).2 - (q.2.1 i).2‖ ^ 2) (θ * (2 * M2 + 2 * M3) * n) ∧ ∫⁻ q, ∑ i, dc (q.1.1 i).1 (q.2.1 i).1 ∂Γ ≤ ENNReal.ofReal (θ * n) := by
  have := hρ.prob
  have := yl_prob (E := E) c1 c2 c3 h0 h1
  have p2 := mark_prob c2
  have p3 := mark_prob c3
  have g2 : ((markLaw π f2).prod (markLaw π f3)).map Prod.fst = markLaw π f2 := Measure.fst_prod
  have g3 : ((markLaw π f2).prod (markLaw π f3)).map Prod.snd = markLaw π f3 := Measure.snd_prod
  obtain ⟨l2, H2⟩ := half (n := n) c1 c2 c3 h0 h1 c2 measurable_fst g2 hρ t
  obtain ⟨l3, H3⟩ := half (n := n) c1 c2 c3 h0 h1 c3 measurable_snd g3 hρ t
  set μ := Ms ρ (Yl π E θ f1 f2 f3) n with hμ
  have m2 := Dm_meas (S := S) (E := E) (n := n) measurable_fst t
  have m3 := Dm_meas (S := S) (E := E) (n := n) measurable_snd t
  have mD := m2.prodMk m3
  have n2 := dm_meas (mx_chan c1 c2 h0 h1) n t hρ
  have n3 := dm_meas (mx_chan c1 c3 h0 h1) n t hρ
  refine ⟨μ.map fun q => (Dm Prod.fst t q, Dm Prod.snd t q), Measure.isProbabilityMeasure_map mD.aemeasurable, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mD]; exact l2
  · rw [Measure.map_map measurable_snd mD]; exact l3
  · refine Mb.of_map mD rfl (((n2.comp measurable_fst).sub (n3.comp measurable_snd)).norm.pow_const 2) ?_
    have a := (H2.cmul two_pos.le).add (H3.cmul two_pos.le)
    refine (Mb.mono a ?_ (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun q => ?_)).le (le_of_eq (by ring))
    · exact (((n2.comp m2).sub (n3.comp m3)).norm.pow_const 2).aestronglyMeasurable
    · simp only
      have := sq_two (dm (mx_chan c1 c2 h0 h1) ρ n t (Dm Prod.fst t q)) (dm (mx_chan c1 c3 h0 h1) ρ n t (Dm Prod.snd t q)) (dm (fg_chan c1 one_chan h0 h1) ρ n t (Dn t q))
      rwa [norm_sub_rev (dm (fg_chan c1 one_chan h0 h1) ρ n t (Dn t q)), norm_sub_rev (dm (fg_chan c1 one_chan h0 h1) ρ n t (Dn t q))] at this
  · have mR : Measurable fun q : Dt S E n × Dt S E n => ∑ i, ‖(q.1.1 i).2 - (q.2.1 i).2‖ ^ 2 := by fun_prop
    refine Mb.of_map mD rfl mR ?_
    have a1 := (dsg_mb (E := E) c1 c2 c3 h0 h1 b2 b3).pi_sum n
    have a2 : Mb μ (fun q => ∑ i, dsg (q.2.1 i)) (θ * (2 * M2 + 2 * M3) * n) := Mb.snd (F := fun q : (Fin n → Yb S E) × E => ∑ i, dsg (q.1 i)) (Mb.fst (F := fun q : Fin n → Yb S E => ∑ i, dsg (q i)) a1)
    refine Mb.mono a2 (mR.comp mD).aestronglyMeasurable (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    have hv : ∀ᵐ q ∂μ, ‖q.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hρ.nm
    refine hv.mono fun q hq => Finset.sum_le_sum fun i _ => ?_
    simp only [Dm, cf', rd, fD, Tr, rwz_diff, norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs, dsg, sel]
    by_cases ha : (q.2.1 i).1 = true
    · simp only [ha, ite_true, sub_self, zero_mul]; norm_num
    · simp only [if_neg ha, one_mul]
      nlinarith [sq_nonneg ((q.2.1 i).2.2.1.1.2 + (q.2.1 i).2.2.1.2.2)]
  · have mR : Measurable fun q : Dt S E n × Dt S E n => ∑ i, dc (q.1.1 i).1 (q.2.1 i).1 :=
      Finset.measurable_sum _ fun i _ => dc_meas.comp (by fun_prop : Measurable fun q : Dt S E n × Dt S E n => ((q.1.1 i).1, (q.2.1 i).1))
    rw [lintegral_map mR mD]
    have a1 : Mb (Yl π E θ f1 f2 f3) (fun y => if y.1 = true then (0:ℝ) else 1) θ := by
      have := c1.prob
      have := mark_prob c1
      have := bm_prob h0 h1
      exact Mb.fst (F := fun a => if a = true then (0:ℝ) else 1) (ind_mb h0)
    have a2 : Mb μ (fun q => ∑ i, if (q.2.1 i).1 = true then (0:ℝ) else 1) (θ * n) :=
      Mb.snd (F := fun q : (Fin n → Yb S E) × E => ∑ i, if (q.1 i).1 = true then (0:ℝ) else 1) (Mb.fst (F := fun q : Fin n → Yb S E => ∑ i, if (q i).1 = true then (0:ℝ) else 1) (a1.pi_sum n))
    have nn (q : E × ((Fin n → Yb S E) × E)) : 0 ≤ ∑ i, if (q.2.1 i).1 = true then (0:ℝ) else 1 := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    refine le_trans (lintegral_mono fun q => ?_) ((ofReal_integral_eq_lintegral_ofReal a2.1 (Eventually.of_forall nn)).symm.le.trans (ENNReal.ofReal_le_ofReal a2.2))
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> norm_num]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ha : (q.2.1 i).1 = true
    · simp only [Dm, cf', rd, fD, Tr, sel, ha, ite_true, dc_self]; exact zero_le
    · simp only [if_neg ha, ENNReal.ofReal_one]; exact dc_le _ _
end Full
