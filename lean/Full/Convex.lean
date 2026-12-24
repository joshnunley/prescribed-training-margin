import Full.Fresh
/-! Convexity and slopes of the function `Ψ`. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem four_point {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R : X × Y → ℝ} {c C : ℝ} (hR : Measurable R) (c0 : 0 < c) (lo : ∀ p, c ≤ R p) (hi : ∀ p, R p ≤ C) :
    ∫ x, klFun (∫ y, R (x, y) ∂ν) ∂μ + ∫ y, klFun (∫ x, R (x, y) ∂μ) ∂ν ≤
      ∫ p, klFun (R p) ∂(μ.prod ν) + klFun (∫ p, R p ∂(μ.prod ν)) := by
  have bd {Z : Type} [MeasurableSpace Z] {τ : Measure Z} [IsProbabilityMeasure τ] {F : Z → ℝ} (hF : Measurable F) (l : ∀ z, c ≤ F z)
      (h : ∀ z, F z ≤ C) : Integrable F τ :=
    Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (c0.le.trans (l z))]; exact h z)
  have lb {x : ℝ} (l : c ≤ x) (h : x ≤ C) : |Real.log x| ≤ |Real.log c| + |Real.log C| := by
    have l1 := Real.log_le_log c0 l
    have l2 := Real.log_le_log (c0.trans_le l) h
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]
  have hi' {Z : Type} [MeasurableSpace Z] {τ : Measure Z} [IsProbabilityMeasure τ] {F : Z → ℝ} (i : Integrable F τ) (h : ∀ z, F z ≤ C) :
      ∫ z, F z ∂τ ≤ C := by
    have := integral_mono i (integrable_const C) h; simpa using this
  have iR : Integrable R (μ.prod ν) := bd hR lo hi
  have mS : Measurable fun x => ∫ y, R (x, y) ∂ν := hR.stronglyMeasurable.integral_prod_right'.measurable
  have mT : Measurable fun y => ∫ x, R (x, y) ∂μ := hR.stronglyMeasurable.integral_prod_left'.measurable
  have i1 (x : X) : Integrable (fun y => R (x, y)) ν := bd (hR.comp measurable_prodMk_left) (fun _ => lo _) fun _ => hi _
  have i2 (y : Y) : Integrable (fun x => R (x, y)) μ := bd (hR.comp measurable_prodMk_right) (fun _ => lo _) fun _ => hi _
  set S := fun x => ∫ y, R (x, y) ∂ν with hS
  set T := fun y => ∫ x, R (x, y) ∂μ with hT
  set r := ∫ p, R p ∂(μ.prod ν) with hr
  have lS (x : X) : c ≤ S x := avg_lo (i1 x) fun _ => lo _
  have lT (y : Y) : c ≤ T y := avg_lo (i2 y) fun _ => lo _
  have hSi (x : X) : S x ≤ C := hi' (i1 x) fun _ => hi _
  have hTi (y : Y) : T y ≤ C := hi' (i2 y) fun _ => hi _
  have lr : c ≤ r := avg_lo iR lo
  have r0 : 0 < r := c0.trans_le lr
  have rS : ∫ x, S x ∂μ = r := (integral_prod _ iR).symm
  have rT : ∫ y, T y ∂ν = r := (integral_prod_symm _ iR).symm
  have ml := Real.measurable_log
  have pi {Z : Type} [MeasurableSpace Z] {τ : Measure Z} [IsProbabilityMeasure τ] {F G : Z → ℝ} (hF : Measurable F) (hG : Measurable G)
      (l : ∀ z, c ≤ F z) (h : ∀ z, F z ≤ C) (l' : ∀ z, c ≤ G z) (h' : ∀ z, G z ≤ C) : Integrable (fun z => F z * Real.log (G z)) τ :=
    Integrable.of_bound (hF.mul (ml.comp hG)).aestronglyMeasurable (C * (|Real.log c| + |Real.log C|)) (Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (c0.le.trans (l z))]
      exact mul_le_mul (h z) (lb (l' z) (h' z)) (norm_nonneg _) (c0.le.trans ((l z).trans (h z))))
  have mS' : Measurable fun p : X × Y => S p.1 := mS.comp measurable_fst
  have mT' : Measurable fun p : X × Y => T p.2 := mT.comp measurable_snd
  have a0 : Integrable (fun p => R p * Real.log (R p)) (μ.prod ν) := pi hR hR lo hi lo hi
  have a1 : Integrable (fun p : X × Y => R p * Real.log (S p.1)) (μ.prod ν) := pi hR mS' lo hi (fun _ => lS _) fun _ => hSi _
  have a2 : Integrable (fun p : X × Y => R p * Real.log (T p.2)) (μ.prod ν) := pi hR mT' lo hi (fun _ => lT _) fun _ => hTi _
  have a3 : Integrable (fun p => R p * Real.log r) (μ.prod ν) := iR.mul_const _
  have iS : Integrable S μ := bd mS lS hSi
  have iT : Integrable T ν := bd mT lT hTi
  have a4 : Integrable (fun p : X × Y => S p.1 * T p.2 / r) (μ.prod ν) := (iS.mul_prod iT).div_const r
  have e1 : ∫ p, R p * Real.log (S p.1) ∂(μ.prod ν) = ∫ x, S x * Real.log (S x) ∂μ := by
    rw [integral_prod _ a1]
    exact integral_congr_ae (Eventually.of_forall fun x => integral_mul_const (Real.log (S x)) fun y => R (x, y))
  have e2 : ∫ p, R p * Real.log (T p.2) ∂(μ.prod ν) = ∫ y, T y * Real.log (T y) ∂ν := by
    rw [integral_prod_symm _ a2]
    exact integral_congr_ae (Eventually.of_forall fun y => integral_mul_const (Real.log (T y)) fun x => R (x, y))
  have pt (p : X × Y) : R p - S p.1 * T p.2 / r ≤ R p * Real.log (R p) - R p * Real.log (S p.1) - R p * Real.log (T p.2) + R p * Real.log r := by
    have p1 := c0.trans_le (lo p)
    have p2 := c0.trans_le (lS p.1)
    have p3 := c0.trans_le (lT p.2)
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < S p.1 * T p.2 / r / R p)
    rw [Real.log_div (by positivity) p1.ne', Real.log_div (by positivity) r0.ne', Real.log_mul p2.ne' p3.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h p1.le
    have h3 : R p * (S p.1 * T p.2 / r / R p - 1) = S p.1 * T p.2 / r - R p := by field_simp
    rw [h3] at h2; linarith
  have main := integral_mono (int_sub iR a4) (((int_sub (int_sub a0 a1) a2)).fun_add a3) pt
  rw [integral_sub iR a4, integral_add (int_sub (int_sub a0 a1) a2) a3, integral_sub (int_sub a0 a1) a2, integral_sub a0 a1, e1, e2,
    integral_div, integral_prod_mul, rS, rT, integral_mul_const, ← hr] at main
  have m0 : r - r * r / r = 0 := by field_simp; ring
  rw [m0] at main
  have kl {Z : Type} [MeasurableSpace Z] {τ : Measure Z} [IsProbabilityMeasure τ] {F : Z → ℝ} (hF : Measurable F) (l : ∀ z, c ≤ F z)
      (h : ∀ z, F z ≤ C) : ∫ z, klFun (F z) ∂τ = ∫ z, F z * Real.log (F z) ∂τ + 1 - ∫ z, F z ∂τ := by
    have j1 : Integrable (fun z => F z * Real.log (F z)) τ := pi hF hF l h l h
    simp only [klFun]
    rw [integral_sub (j1.fun_add (integrable_const 1)) (bd hF l h), integral_add j1 (integrable_const 1)]; simp
  rw [kl hR lo hi, kl mS lS hSi, kl mT lT hTi, rS, rT, ← hr]
  have : klFun r = r * Real.log r + 1 - r := rfl
  rw [this]; linarith

theorem std_real : stdGaussian ℝ = g1 := by
  have := inner_law (E := ℝ) (v := 1) (by simp)
  simpa using this

/-- Sum of two independent Gaussian parts on the line. -/
theorem g1_sum {a b c : ℝ} (h : a ^ 2 + b ^ 2 = c ^ 2) {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f (c * x) ∂g1 = ∫ x, ∫ y, f (a * x + b * y) ∂g1 ∂g1 := by
  have := sum_integral (E := ℝ) h hf (Integrable.of_bound (hf.comp (by fun_prop : Measurable fun x : ℝ => c • x)).aestronglyMeasurable B
    (Eventually.of_forall fun x => hB _))
  simpa only [std_real, smul_eq_mul] using this

variable {f : ℝ → ℝ} {C Λ : ℝ}

theorem gm_semi (h : BL f C Λ) {q s : ℝ} (hs : 0 ≤ s) (h1 : q + s ≤ 1) (w : ℝ) : ∫ y, gm f (q + s) (w + √s * y) ∂g1 = gm f q w := by
  have hf := h.meas
  have e : √s ^ 2 + √(1 - (q + s)) ^ 2 = √(1 - q) ^ 2 := by
    rw [Real.sq_sqrt hs, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have := g1_sum e (f := fun x => f (w + x)) (by fun_prop) fun x => h.bd _
  unfold gm
  rw [this]
  simp_rw [add_assoc]

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {c : ℝ}

/-- `Ψ` for a single mark. -/
def pm (h : S → ℝ → ℝ) (m : S) (q : ℝ) : ℝ := ∫ b, klFun (gm (h m) q (√q * b)) ∂g1

theorem Tam.pm_add (T : Tam h c C Λ) (m : S) {q s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) {p : ℝ} :
    ∫ b, klFun (gm (h m) p (√(q + s) * b)) ∂g1 = ∫ b, ∫ x, klFun (gm (h m) p (√q * b + √s * x)) ∂g1 ∂g1 :=
  g1_sum (split_sq hq hs) (f := fun u => klFun (gm (h m) p u)) (measurable_klFun.comp (gm_meas' (T.bl m).meas p))
    fun _ => T.kl_bd (T.gm_rng m _ _).1 (T.gm_rng m _ _).2

theorem Tam.pm_int (T : Tam h c C Λ) (m : S) (p : ℝ) {Z : Type} [MeasurableSpace Z] {τ : Measure Z} [IsProbabilityMeasure τ] {u : Z → ℝ}
    (hu : Measurable u) : Integrable (fun z => klFun (gm (h m) p (u z))) τ :=
  Integrable.of_bound ((measurable_klFun.comp (gm_meas' (T.bl m).meas p)).comp hu).aestronglyMeasurable _
    (Eventually.of_forall fun _ => T.kl_bd (T.gm_rng m _ _).1 (T.gm_rng m _ _).2)

/-- Increments of `Ψ` grow. -/
theorem Tam.pm_four (T : Tam h c C Λ) (m : S) {q s s' : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hs' : 0 ≤ s') (h1 : q + s + s' ≤ 1) :
    pm h m (q + s) + pm h m (q + s') ≤ pm h m (q + s + s') + pm h m q := by
  have hb := T.bl m
  have hf := hb.meas
  have hG := gm_meas' hf (q + s + s')
  have key (b : ℝ) : ∫ x, klFun (gm (h m) (q + s) (√q * b + √s * x)) ∂g1 + ∫ y, klFun (gm (h m) (q + s') (√q * b + √s' * y)) ∂g1 ≤
      ∫ x, ∫ y, klFun (gm (h m) (q + s + s') (√q * b + √s * x + √s' * y)) ∂g1 ∂g1 + klFun (gm (h m) q (√q * b)) := by
    have hR : Measurable fun p : ℝ × ℝ => gm (h m) (q + s + s') (√q * b + √s * p.1 + √s' * p.2) := hG.comp (by fun_prop)
    have h4 := four_point (μ := g1) (ν := g1) hR T.pos (fun p => (T.gm_rng m _ _).1) fun p => (T.gm_rng m _ _).2
    have e1 (x : ℝ) : ∫ y, gm (h m) (q + s + s') (√q * b + √s * x + √s' * y) ∂g1 = gm (h m) (q + s) (√q * b + √s * x) := gm_semi hb hs' h1 _
    have e2 (y : ℝ) : ∫ x, gm (h m) (q + s + s') (√q * b + √s * x + √s' * y) ∂g1 = gm (h m) (q + s') (√q * b + √s' * y) := by
      rw [← gm_semi hb hs (by linarith : q + s' + s ≤ 1), show q + s' + s = q + s + s' by ring]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only; congr 1; ring
    have iR : Integrable (fun p : ℝ × ℝ => gm (h m) (q + s + s') (√q * b + √s * p.1 + √s' * p.2)) (g1.prod g1) :=
      Integrable.of_bound hR.aestronglyMeasurable C (Eventually.of_forall fun p => avg_bd fun z => hb.bd _)
    have e3 : ∫ p : ℝ × ℝ, gm (h m) (q + s + s') (√q * b + √s * p.1 + √s' * p.2) ∂(g1.prod g1) = gm (h m) q (√q * b) := by
      rw [integral_prod _ iR]
      simp only
      simp_rw [e1]
      exact gm_semi hb hs (by linarith) _
    have e4 : ∫ p : ℝ × ℝ, klFun (gm (h m) (q + s + s') (√q * b + √s * p.1 + √s' * p.2)) ∂(g1.prod g1) =
        ∫ x, ∫ y, klFun (gm (h m) (q + s + s') (√q * b + √s * x + √s' * y)) ∂g1 ∂g1 :=
      integral_prod _ (T.pm_int m _ (by fun_prop : Measurable fun p : ℝ × ℝ => √q * b + √s * p.1 + √s' * p.2))
    simp only at h4
    rw [e3, e4] at h4
    simp_rw [e1, e2] at h4
    exact h4
  unfold pm
  have K := klFun_nonneg T.pos.le
  have ii {F : ℝ × ℝ → ℝ} (p : ℝ) (hF : Measurable F) : Integrable (fun b => ∫ x, klFun (gm (h m) p (F (b, x))) ∂g1) g1 :=
    (T.pm_int m p hF (τ := g1.prod g1)).integral_prod_left
  have i1 := ii (q + s) (by fun_prop : Measurable fun p : ℝ × ℝ => √q * p.1 + √s * p.2)
  have i2 := ii (q + s') (by fun_prop : Measurable fun p : ℝ × ℝ => √q * p.1 + √s' * p.2)
  have i4 := T.pm_int m q (by fun_prop : Measurable fun b : ℝ => √q * b) (τ := g1)
  have i3 : Integrable (fun b => ∫ x, ∫ y, klFun (gm (h m) (q + s + s') (√q * b + √s * x + √s' * y)) ∂g1 ∂g1) g1 := by
    have h1 := (T.pm_int m (q + s + s') (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => √q * p.1.1 + √s * p.1.2 + √s' * p.2) (τ := (g1.prod g1).prod g1)).integral_prod_left
    exact h1.integral_prod_left
  have e5 : ∫ b, klFun (gm (h m) (q + s + s') (√(q + s + s') * b)) ∂g1 =
      ∫ b, ∫ x, ∫ y, klFun (gm (h m) (q + s + s') (√q * b + √s * x + √s' * y)) ∂g1 ∂g1 ∂g1 := by
    rw [T.pm_add m (add_nonneg hq hs) hs']
    have hm : Measurable fun u => ∫ y, klFun (gm (h m) (q + s + s') (u + √s' * y)) ∂g1 := by
      have : StronglyMeasurable fun p : ℝ × ℝ => klFun (gm (h m) (q + s + s') (p.1 + √s' * p.2)) :=
        ((measurable_klFun.comp hG).comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + √s' * p.2)).stronglyMeasurable
      exact this.integral_prod_right'.measurable
    exact g1_sum (split_sq hq hs) hm fun u => avg_bd fun y => T.kl_bd (T.gm_rng m _ _).1 (T.gm_rng m _ _).2
  rw [T.pm_add m hq hs, T.pm_add m hq hs', e5, ← integral_add i1 i2, ← integral_add i3 i4]
  exact integral_mono (i1.fun_add i2) (i3.fun_add i4) key

theorem Tam.pm_mono (T : Tam h c C Λ) (m : S) {q s : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (h1 : q + s ≤ 1) : pm h m q ≤ pm h m (q + s) := by
  have hG := gm_meas' (T.bl m).meas (q + s)
  unfold pm
  rw [T.pm_add m hq hs]
  refine integral_mono (T.pm_int m q (by fun_prop : Measurable fun b : ℝ => √q * b))
    ((T.pm_int m (q + s) (by fun_prop : Measurable fun p : ℝ × ℝ => √q * p.1 + √s * p.2) (τ := g1.prod g1)).integral_prod_left) fun b => ?_
  simp only
  rw [← gm_semi (T.bl m) hs h1]
  refine convexOn_klFun.map_integral_le continuous_klFun.continuousOn isClosed_Ici
    (Eventually.of_forall fun x => T.pos.le.trans (T.gm_rng m _ _).1) ?_ (T.pm_int m _ (by fun_prop))
  exact Integrable.of_bound (hG.comp (by fun_prop : Measurable fun x : ℝ => √q * b + √s * x)).aestronglyMeasurable C
    (Eventually.of_forall fun x => avg_bd fun z => (T.bl m).bd _)

/-- A continuous midpoint convex function on the unit interval is convex. -/
theorem convex_mid {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1))
    (h : ∀ q s, 0 ≤ q → 0 ≤ s → q + s + s ≤ 1 → F (q + s) + F (q + s) ≤ F (q + s + s) + F q) : ConvexOn ℝ (Icc 0 1) F := by
  refine LinearOrder.convexOn_of_lt (convex_Icc 0 1) fun x hx y hy hxy a b ha hb hab => ?_
  simp only [smul_eq_mul]
  by_contra hcon
  push Not at hcon
  set k := (F y - F x) / (y - x) with hk
  have hd : 0 < y - x := sub_pos.mpr hxy
  set φ : ℝ → ℝ := fun t => F t - (F x + k * (t - x)) with hφ
  have hsub : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx.1 hy.2
  have cφ : ContinuousOn φ (Icc x y) := (hc.mono hsub).sub (by fun_prop)
  have φx : φ x = 0 := by simp [hφ]
  have φy : φ y = 0 := by simp only [hφ, hk]; field_simp; ring
  have hz : a * x + b * y ∈ Icc x y := by
    have ea : a = 1 - b := by linarith
    have := mul_pos hb hd
    have := mul_pos ha hd
    constructor <;> rw [ea] at * <;> linarith
  have φz : 0 < φ (a * x + b * y) := by
    have : F x + k * (a * x + b * y - x) = a * F x + b * F y := by
      have e : a * x + b * y - x = b * (y - x) := by rw [show a = 1 - b by linarith]; ring
      rw [e, hk, show a = 1 - b by linarith]; field_simp; ring
    simp only [hφ]; rw [this]; linarith
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hz⟩ cφ
  set K := Icc x y ∩ φ ⁻¹' {φ u} with hK
  have cK : IsCompact K := isCompact_Icc.of_isClosed_subset (cφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have nK : K.Nonempty := ⟨u, hu, rfl⟩
  have ht := cK.sInf_mem nK
  set t := sInf K with hT
  have hM : 0 < φ u := φz.trans_le (hmax hz)
  have ht2 : φ t = φ u := ht.2
  have tx : x < t := ht.1.1.lt_of_ne fun h => by rw [← h, φx] at ht2; linarith
  have ty : t < y := ht.1.2.lt_of_ne fun h => by rw [h, φy] at ht2; linarith
  set δ := min (t - x) (y - t) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have d1 : δ ≤ t - x := min_le_left _ _
  have d2 : δ ≤ y - t := min_le_right _ _
  have m1 : t - δ ∈ Icc x y := ⟨by linarith, by linarith⟩
  have m2 : t + δ ∈ Icc x y := ⟨by linarith, by linarith⟩
  have q1 : φ (t - δ) < φ u := (hmax m1).lt_of_ne fun h => by
    have := csInf_le cK.bddBelow (show t - δ ∈ K from ⟨m1, h⟩)
    linarith
  have q2 : φ (t + δ) ≤ φ u := hmax m2
  have := h (t - δ) δ (hsub m1).1 δ0.le (by linarith [(hsub m2).2])
  rw [sub_add_cancel] at this
  simp only [hφ] at q1 q2 ht2
  linarith

/-- Slope from the right. -/
def sl (F : ℝ → ℝ) (q : ℝ) : ℝ := sInf ((fun y => (F y - F q) / (y - q)) '' Ioc q 1)

section
variable {F : ℝ → ℝ} (hF : ConvexOn ℝ (Icc 0 1) F) (hm : MonotoneOn F (Icc 0 1))
include hm
theorem sl_bdd {q : ℝ} (hq : 0 ≤ q) : 0 ∈ lowerBounds ((fun y => (F y - F q) / (y - q)) '' Ioc q 1) := by
  rintro _ ⟨y, hy, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (hm ⟨hq, hy.1.le.trans hy.2⟩ ⟨hq.trans hy.1.le, hy.2⟩ hy.1.le)) (by linarith [hy.1])

theorem sl_le {q y : ℝ} (hq : 0 ≤ q) (hy : q < y) (h1 : y ≤ 1) : sl F q ≤ (F y - F q) / (y - q) :=
  csInf_le ⟨0, sl_bdd hm hq⟩ ⟨y, ⟨hy, h1⟩, rfl⟩

theorem sl_nn {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) : 0 ≤ sl F q :=
  le_csInf ⟨_, 1, ⟨h1, le_rfl⟩, rfl⟩ (sl_bdd hm hq)

omit hm in
include hF in
theorem le_sl {x q : ℝ} (hx : 0 ≤ x) (hq : x < q) (h1 : q < 1) : (F q - F x) / (q - x) ≤ sl F q := by
  refine le_csInf ⟨_, 1, ⟨h1, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hF.slope_mono_adjacent ⟨hx, by linarith⟩ ⟨by linarith [hy.1], hy.2⟩ hq hy.1

include hF in
/-- The slope gives a supporting line. -/
theorem sl_sub {q r : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) : F q + sl F q * (r - q) ≤ F r := by
  rcases lt_trichotomy q r with h | rfl | h
  · have := sl_le hm hq h hr1
    rw [le_div_iff₀ (by linarith)] at this; linarith
  · simp
  · have := le_sl hF hr h h1
    rw [div_le_iff₀ (by linarith)] at this; linarith

include hF in
theorem sl_mono {q r : ℝ} (hq : 0 ≤ q) (h : q ≤ r) (h1 : r < 1) : sl F q ≤ sl F r := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (sl_le hm hq h h1.le).trans (le_sl hF hq h h1)
end

section
variable (T : Tam h c C Λ) [IsProbabilityMeasure π] (hm : Measurable (Function.uncurry h))
include T hm

theorem psi_four {q s s' : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (hs' : 0 ≤ s') (h1 : q + s + s' ≤ 1) :
    Psi π h (q + s) + Psi π h (q + s') ≤ Psi π h (q + s + s') + Psi π h q := by
  have i (q : ℝ) : Integrable (fun m => pm h m q) π := (T.psi_in hm q).integral_prod_left
  change ∫ m, pm h m _ ∂π + ∫ m, pm h m _ ∂π ≤ ∫ m, pm h m _ ∂π + ∫ m, pm h m _ ∂π
  rw [← integral_add (i _) (i _), ← integral_add (i _) (i _)]
  exact integral_mono ((i _).fun_add (i _)) ((i _).fun_add (i _)) fun m => T.pm_four m hq hs hs' h1

theorem psi_mono : MonotoneOn (Psi π h) (Icc 0 1) := fun q hq r hr hqr => by
  have i (q : ℝ) : Integrable (fun m => pm h m q) π := (T.psi_in hm q).integral_prod_left
  change ∫ m, pm h m _ ∂π ≤ ∫ m, pm h m _ ∂π
  refine integral_mono (i _) (i _) fun m => ?_
  have := T.pm_mono m hq.1 (sub_nonneg.mpr hqr) (by linarith [hr.2])
  simpa using this

theorem psi_cont : ContinuousOn (Psi π h) (Icc 0 1) := by
  intro q hq
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun r : ℝ => lk c C * (2 * Λ * √|r - q|)) (𝓝[Icc 0 1] q) (𝓝 0) := by
    have : Continuous fun r : ℝ => lk c C * (2 * Λ * √|r - q|) := by fun_prop
    have := (this.tendsto q).mono_left (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact T.psi_lip hm hr.1 hr.2 hq.1 hq.2

theorem psi_convex : ConvexOn ℝ (Icc 0 1) (Psi π h) :=
  convex_mid (psi_cont T hm) fun _ _ hq hs h1 => psi_four T hm hq hs hs h1
end

end Full
