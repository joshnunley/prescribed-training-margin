import Full.Fa4
/-! **Measurability** of the iteration and equality of the laws. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
variable {S : Ed n × ℝ × Ed n → Ed n × ℝ} {α : ℝ} {v : E}

attribute [local fun_prop] dr_meas

theorem upd_meas {T : Type} [MeasurableSpace T] (i : ℕ) : Measurable fun p : (ℕ → T) × T => Function.update p.1 i p.2 := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases c : j = i
  · subst c; simpa using measurable_snd
  · simp only [Function.update_of_ne c]; exact (measurable_pi_apply j).comp measurable_fst

theorem cvc_meas : Measurable (cvc : (Fin n → ℝ) → Ed n) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable

theorem rm_meas2 : Measurable fun p : (Fin n → E) × E => rm p.1 p.2 := by
  have : Measurable fun p : (Fin n → E) × E => cvc (n := n) fun i => ⟪p.1 i, p.2⟫ := cvc_meas.comp (by fun_prop)
  exact this

theorem mpn_meas {X : Type} [MeasurableSpace X] (hS : Measurable S) (α : ℝ) {c : X → E} {R : X → E → Ed n} {s : X → Mp E n} (hc : Measurable c) (hR : Measurable fun p : X × E => R p.1 p.2) (hs : Measurable s) :
    Measurable fun x => mpn S α (c x) (R x) (s x) := by
  have m1 : Measurable fun x => mpt (c x) (s x) := by unfold mpt; fun_prop
  have m2 : Measurable fun x => dr (mpt (c x) (s x)) := dr_meas.comp m1
  have m3 : Measurable fun x => R x (dr (mpt (c x) (s x))) := hR.comp (measurable_id.prodMk m2)
  have m4 : Measurable fun x => R x (dr (mpt (c x) (s x))) - (α / ‖mpt (c x) (s x)‖) • (s x).2.1 := m3.sub ((measurable_const.div m1.norm).smul (by fun_prop))
  have m5 : Measurable fun x => (s x).2.1 := by fun_prop
  exact m2.prodMk (hS.comp (m5.prodMk (m1.norm.prodMk m4)))

theorem mpi_meas (hS : Measurable S) (α : ℝ) (i : ℕ) : Measurable fun X : Fin n → E => mpi S α X i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    refine mpn_meas (S := S) hS α (c := fun X => bk X (mpi S α X i).2.1) (R := fun X w => rm X w) ?_ rm_meas2 ih
    exact bk_meas2.comp ((measurable_fst.comp (measurable_snd.comp ih)).prodMk measurable_id)

theorem ons_meas {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (i : ℕ) : Measurable fun p : V × (ℕ → V) => ons i p.1 p.2 := by
  unfold ons; fun_prop

theorem bcv_meas (k : ℕ) : Measurable fun ω : Lz E n => cvc (bco ω k) := cvc_meas.comp (bco_meas k)
theorem gcv_meas : Measurable fun ω : Lz E n => cvc (gco ω) := cvc_meas.comp gco_meas

theorem lru_meas (j : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => lru p.1 p.2.1 p.2.2 j := by
  have a (k : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => cvc (bco p.1 k) := (bcv_meas k).comp measurable_fst
  have b (k : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => ⟪cvc (bco p.1 k), p.2.1 j⟫ := (a k).inner (by fun_prop)
  have c (k : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => ⟪cvc (bco p.1 k), p.2.1 j⟫ • p.2.2 k := (b k).smul (by fun_prop)
  have d : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => p.1.2 j - ∑ k ∈ Finset.range j, ⟪p.1.2 j, p.2.2 k⟫ • p.2.2 k := by fun_prop
  exact (Finset.measurable_fun_sum _ fun k _ => c k).add d

theorem lrz_meas (k : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => lrz p.1 p.2.1 p.2.2 k := by
  have a : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => cvc (bco p.1 k) := (bcv_meas k).comp measurable_fst
  have b (j : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => ⟪cvc (bco p.1 k), p.2.1 j⟫ := a.inner (by fun_prop)
  have c (j : ℕ) : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => ⟪cvc (bco p.1 k), p.2.1 j⟫ • p.2.1 j := (b j).smul (by fun_prop)
  have d : Measurable fun p : Lz E n × (ℕ → Ed n) × (ℕ → E) => ∑ j ∈ Finset.range (k + 1), ⟪p.1.2 j, p.2.2 k⟫ • p.2.1 j := by fun_prop
  exact d.add (a.sub (Finset.measurable_fun_sum _ fun j _ => c j))

theorem lcx_meas (v : E) (i : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => lcx v p.1.1 i p.2 p.1.2.1 p.1.2.2 := by
  have a : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => cvc (gco p.1.1) := gcv_meas.comp (measurable_fst.comp measurable_fst)
  have a' : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => ⟪cvc (gco p.1.1), p.2⟫ := a.inner measurable_snd
  have c (j : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => ⟪p.2, p.1.2.1 j⟫ := by fun_prop
  have c' (j : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => lru p.1.1 p.1.2.1 p.1.2.2 j := (lru_meas j).comp measurable_fst
  have b : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => ∑ j ∈ Finset.range (i + 1), ⟪p.2, p.1.2.1 j⟫ • lru p.1.1 p.1.2.1 p.1.2.2 j :=
    Finset.measurable_fun_sum _ fun j _ => (c j).smul (c' j)
  have b' : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => ⟪∑ j ∈ Finset.range (i + 1), ⟪p.2, p.1.2.1 j⟫ • lru p.1.1 p.1.2.1 p.1.2.2 j, v⟫ := b.inner measurable_const
  exact (a'.smul_const v).add (b.sub (b'.smul_const v))

theorem lxw_meas (v : E) (i : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => lxw v p.1.1 i p.1.2.1 p.1.2.2 p.2 := by
  have a : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => cvc (gco p.1.1) := gcv_meas.comp (measurable_fst.comp measurable_fst)
  have b : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => ⟪v, p.2⟫ := by fun_prop
  have c (k : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => ⟪lax v p.2, p.1.2.2 k⟫ := by unfold lax; fun_prop
  have c' (k : ℕ) : Measurable fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => lrz p.1.1 p.1.2.1 p.1.2.2 k := (lrz_meas k).comp measurable_fst
  exact (b.smul a).add (Finset.measurable_fun_sum _ fun k _ => (c k).smul (c' k))

theorem lnq_meas (i : ℕ) : Measurable fun s : Ls E n => lnq i s := by
  have a1 : Measurable fun s : Ls E n => (s.1.2.1, s.2.1) := by fun_prop
  have a2 : Measurable fun s : Ls E n => ons i s.1.2.1 s.2.1 := Measurable.comp (g := fun p : Ed n × (ℕ → Ed n) => ons i p.1 p.2) (f := fun s : Ls E n => (s.1.2.1, s.2.1)) (ons_meas i) a1
  have a3 : Measurable fun s : Ls E n => (s.2.1, ons i s.1.2.1 s.2.1) := Measurable.prodMk (by fun_prop) a2
  have h := Measurable.comp (g := fun p : (ℕ → Ed n) × Ed n => Function.update p.1 i p.2) (f := fun s : Ls E n => (s.2.1, ons i s.1.2.1 s.2.1)) (upd_meas i) a3
  exact h

theorem lnc_meas (v : E) (i : ℕ) : Measurable fun p : Lz E n × Ls E n => lnc v p.1 i p.2 := by
  have a1 : Measurable fun p : Lz E n × Ls E n => lnq i p.2 := (lnq_meas i).comp measurable_snd
  have a2 : Measurable fun p : Lz E n × Ls E n => p.2.2.2 := by fun_prop
  have a3 : Measurable fun p : Lz E n × Ls E n => p.2.1.2.1 := by fun_prop
  have a4 : Measurable fun p : Lz E n × Ls E n => ((p.1, lnq i p.2, p.2.2.2), p.2.1.2.1) := (measurable_fst.prodMk (a1.prodMk a2)).prodMk a3
  have h := Measurable.comp (g := fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × Ed n => lcx v p.1.1 i p.2 p.1.2.1 p.1.2.2) (f := fun p : Lz E n × Ls E n => ((p.1, lnq i p.2, p.2.2.2), p.2.1.2.1)) (lcx_meas v i) a4
  exact h

theorem lne_meas (v : E) (i : ℕ) : Measurable fun p : Lz E n × Ls E n => lne v p.1 i p.2 := by
  have c := lnc_meas (n := n) v i
  have a0 : Measurable fun p : Lz E n × Ls E n => mpt (lnc v p.1 i p.2) p.2.1 := by unfold mpt; fun_prop
  have a1 : Measurable fun p : Lz E n × Ls E n => dr (mpt (lnc v p.1 i p.2) p.2.1) := dr_meas.comp a0
  have l : Measurable fun w : E => lax v w := by unfold lax; fun_prop
  have a2 : Measurable fun p : Lz E n × Ls E n => lax v (dr (mpt (lnc v p.1 i p.2) p.2.1)) := l.comp a1
  have a3 : Measurable fun p : Lz E n × Ls E n => p.2.2.2 := by fun_prop
  have a4 : Measurable fun p : Lz E n × Ls E n => ons i (lax v (dr (mpt (lnc v p.1 i p.2) p.2.1))) p.2.2.2 :=
    Measurable.comp (g := fun p : E × (ℕ → E) => ons i p.1 p.2) (f := fun p : Lz E n × Ls E n => (lax v (dr (mpt (lnc v p.1 i p.2) p.2.1)), p.2.2.2)) (ons_meas i) (a2.prodMk a3)
  have h := Measurable.comp (g := fun p : (ℕ → E) × E => Function.update p.1 i p.2) (f := fun p : Lz E n × Ls E n => (p.2.2.2, ons i (lax v (dr (mpt (lnc v p.1 i p.2) p.2.1))) p.2.2.2)) (upd_meas i) (a3.prodMk a4)
  exact h

theorem lsn_meas (hS : Measurable S) (α : ℝ) (v : E) (i : ℕ) : Measurable fun p : Lz E n × Ls E n => lsn S α v p.1 i p.2 := by
  have q : Measurable fun p : Lz E n × Ls E n => lnq i p.2 := (lnq_meas i).comp measurable_snd
  have e := lne_meas (n := n) v i
  have a1 : Measurable fun p : (Lz E n × Ls E n) × E => lnq i p.1.2 := q.comp measurable_fst
  have a2 : Measurable fun p : (Lz E n × Ls E n) × E => lne v p.1.1 i p.1.2 := e.comp measurable_fst
  have a3 : Measurable fun p : (Lz E n × Ls E n) × E => p.1.1 := measurable_fst.comp measurable_fst
  have r : Measurable fun p : (Lz E n × Ls E n) × E => lxw v p.1.1 i (lnq i p.1.2) (lne v p.1.1 i p.1.2) p.2 :=
    Measurable.comp (g := fun p : (Lz E n × (ℕ → Ed n) × (ℕ → E)) × E => lxw v p.1.1 i p.1.2.1 p.1.2.2 p.2) (f := fun p : (Lz E n × Ls E n) × E => ((p.1.1, lnq i p.1.2, lne v p.1.1 i p.1.2), p.2)) (lxw_meas v i)
      ((a3.prodMk (a1.prodMk a2)).prodMk measurable_snd)
  have a4 : Measurable fun p : Lz E n × Ls E n => p.2.1 := measurable_fst.comp measurable_snd
  have a5 := mpn_meas (X := Lz E n × Ls E n) (R := fun p => lxw v p.1 i (lnq i p.2) (lne v p.1 i p.2)) hS α (lnc_meas v i) r a4
  exact a5.prodMk (q.prodMk e)

theorem lzs_meas (hS : Measurable S) (α : ℝ) (v : E) (i : ℕ) : Measurable fun ω : Lz E n => lzs S α v ω i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h := Measurable.comp (g := fun p : Lz E n × Ls E n => lsn S α v p.1 i p.2) (f := fun ω : Lz E n => (ω, lzs S α v ω i)) (lsn_meas hS α v i) (measurable_id.prodMk ih)
    exact h

/-- The state after `i` steps uses the replies before step `i` only. -/
theorem lzs_agree {ω ω' : Lz E n} (i : ℕ) (h0 : gco ω = gco ω') (hB : ∀ k < i, bco ω k = bco ω' k) (hA : ∀ k < i, ω.2 k = ω'.2 k) : lzs S α v ω i = lzs S α v ω' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := ih (fun k hk => hB k (by omega)) fun k hk => hA k (by omega)
    have c (s : Ls E n) : lnc v ω i s = lnc v ω' i s := by
      unfold lnc lcx lru
      have (q : ℕ → Ed n) (e : ℕ → E) (b : Ed n) : ∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • (∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k + (ω.2 j - ∑ k ∈ Finset.range j, ⟪ω.2 j, e k⟫ • e k)) =
          ∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • (∑ k ∈ Finset.range j, ⟪cvc (bco ω' k), q j⟫ • e k + (ω'.2 j - ∑ k ∈ Finset.range j, ⟪ω'.2 j, e k⟫ • e k)) := Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.mp hj
        have a1 : ∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k = ∑ k ∈ Finset.range j, ⟪cvc (bco ω' k), q j⟫ • e k := Finset.sum_congr rfl fun k hk => by rw [hB k (by have := Finset.mem_range.mp hk; omega)]
        rw [a1, hA j (by omega)]
      rw [this, h0]
    have l (s : Ls E n) : lne v ω i s = lne v ω' i s := by unfold lne; rw [c]
    have x (q : ℕ → Ed n) (e : ℕ → E) : lxw v ω i q e = lxw v ω' i q e := funext fun w => by
      unfold lxw lrz
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      have a1 : ∑ j ∈ Finset.range (k + 1), ⟪ω.2 j, e k⟫ • q j = ∑ j ∈ Finset.range (k + 1), ⟪ω'.2 j, e k⟫ • q j := Finset.sum_congr rfl fun j hj => by rw [hA j (by have := Finset.mem_range.mp hj; omega)]
      rw [a1, hB k (by omega)]
    change lsn S α v ω i (lzs S α v ω i) = lsn S α v ω' i (lzs S α v ω' i)
    rw [e]
    unfold lsn
    rw [c, l, x]

theorem ee_agree {ω ω' : Lz E n} (i : ℕ) (h0 : gco ω = gco ω') (hB : ∀ k < i, bco ω k = bco ω' k) (hA : ∀ k ≤ i, ω.2 k = ω'.2 k) : ee S α v ω i = ee S α v ω' i := by
  have e := lzs_agree (S := S) (α := α) (v := v) i h0 hB fun k hk => hA k hk.le
  have c (s : Ls E n) : lnc v ω i s = lnc v ω' i s := by
    unfold lnc lcx lru
    have (q : ℕ → Ed n) (e : ℕ → E) (b : Ed n) : ∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • (∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k + (ω.2 j - ∑ k ∈ Finset.range j, ⟪ω.2 j, e k⟫ • e k)) =
        ∑ j ∈ Finset.range (i + 1), ⟪b, q j⟫ • (∑ k ∈ Finset.range j, ⟪cvc (bco ω' k), q j⟫ • e k + (ω'.2 j - ∑ k ∈ Finset.range j, ⟪ω'.2 j, e k⟫ • e k)) := Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.mp hj
      have a1 : ∑ k ∈ Finset.range j, ⟪cvc (bco ω k), q j⟫ • e k = ∑ k ∈ Finset.range j, ⟪cvc (bco ω' k), q j⟫ • e k := Finset.sum_congr rfl fun k hk => by rw [hB k (by have := Finset.mem_range.mp hk; omega)]
      rw [a1, hA j (by omega)]
    rw [this, h0]
  change lne v ω i (lzs S α v ω i) i = lne v ω' i (lzs S α v ω' i) i
  rw [e]
  unfold lne
  rw [c]

theorem gco_uB (k : ℕ) (ω : Lz E n) (b : Fin n → ℝ) : gco (uB k ω b) = gco ω := rfl
theorem gco_uA (k : ℕ) (ω : Lz E n) (a : E) : gco (uA k ω a) = gco ω := rfl
theorem bco_uA (k j : ℕ) (ω : Lz E n) (a : E) : bco (uA k ω a) j = bco ω j := rfl
theorem uB_two (k : ℕ) (ω : Lz E n) (b : Fin n → ℝ) : (uB k ω b).2 = ω.2 := rfl

theorem qq_adp (hS : Measurable S) (α : ℝ) (v : E) : Adp (n := n) (qq S α v) (ee S α v) where
  mq k := (measurable_pi_apply k).comp (measurable_fst.comp (measurable_snd.comp (lzs_meas (E := E) hS α v (k + 1))))
  me k := (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (lzs_meas (E := E) hS α v (k + 1))))
  uq ω k := (qq_gs ω (k + 1)).zo (Nat.lt_succ_self k)
  ue ω k := (ee_gs ω (k + 1)).zo (Nat.lt_succ_self k)
  qB k j h ω b := by
    rw [qq_eq, qq_eq, ← ons_congr _ fun i hi => lzs_q (uB j ω b) hi, ← ons_congr _ fun i hi => lzs_q ω hi, lzs_agree k (gco_uB j ω b) (fun i hi => bco_ne (by omega) ω b) fun i _ => rfl]
  qA k j h ω a := by
    rw [qq_eq, qq_eq, ← ons_congr _ fun i hi => lzs_q (uA j ω a) hi, ← ons_congr _ fun i hi => lzs_q ω hi, lzs_agree k (gco_uA j ω a) (fun i _ => rfl) fun i hi => uA_ne (by omega) ω a]
  eB k j h ω b := ee_agree k (gco_uB j ω b) (fun i hi => bco_ne (by omega) ω b) fun i _ => rfl
  eA k j h ω a := ee_agree k (gco_uA j ω a) (fun i _ => rfl) fun i hi => uA_ne (by omega) ω a

/-- **The law of the iteration on the sample** is the law of the iteration from fresh replies. -/
theorem mpi_map {f : ℝ → ℝ} (D : Dns f) [IsProbabilityMeasure (mlw f)] {d : ℕ} {v : Ed d} (hv : ‖v‖ = 1) (hS : Measurable S) (α : ℝ) (i : ℕ) :
    (Measure.pi fun _ : Fin n => rlw f v).map (fun X => mpi S α X i) = (lzm (mlw f) (Ed d) n).map fun ω => (lzs S α v ω i).1 := by
  have a : MeasurePreserving (lzX S α v i) ((lzm (mlw f) (Ed d) n).prod (Measure.pi fun _ : Fin n => stdGaussian (Ed d))) (Measure.pi fun _ : Fin n => rlw f v) := sgw_law D hv (qq_adp hS α v) i
  have m1 : Measurable fun ω : Lz (Ed d) n => (lzs S α v ω i).1 := measurable_fst.comp (lzs_meas hS α v i)
  rw [← a.map_eq, Measure.map_map (mpi_meas hS α i) a.measurable]
  have e : (fun X => mpi S α X i) ∘ lzX S α v i = (fun ω : Lz (Ed d) n => (lzs S α v ω i).1) ∘ Prod.fst := funext fun p => mpi_lzs i p i le_rfl
  rw [e, ← Measure.map_map m1 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
end Full
