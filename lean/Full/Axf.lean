import Full.Flip
/-! **The fitted axis.** The posterior mean direction when some conditional law is not symmetric, and a uniform vector of the top eigenspace of the posterior second moment otherwise. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {d : ℕ} {σ τ : Measure (Ed d)} {p δ : ℝ} {e u x : Ed d}

theorem fr_nn : 0 ≤ fr p σ e := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem fd_nn : 0 ≤ fd σ τ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fr_quad (hσ : Sph σ) (p : ℝ) (e x : Ed d) : |∫ v, ⟪v, x⟫ ^ 2 ∂σ - p * ⟪x, e⟫ ^ 2| ≤ √(fr p σ e) * ‖x‖ ^ 2 := by
  have a : ∫ v, ⟪v, x⟫ ^ 2 ∂σ - p * ⟪x, e⟫ ^ 2 = ∑ q : Fin d × Fin d, (mo σ q.1 q.2 - p * (e q.1 * e q.2)) * (x q.1 * x q.2) := by
    have b : ⟪x, e⟫ ^ 2 = ∑ i, ∑ j, (e i * e j) * (x i * x j) := by
      rw [ed_inner, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← mo_vec hσ, b, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : Fin d × Fin d => mo σ q.1 q.2 - p * (e q.1 * e q.2)) fun q => x q.1 * x q.2
  rw [← a, Fintype.sum_prod_type, Fintype.sum_prod_type, vec_sq] at c
  have c' : (∫ v, ⟪v, x⟫ ^ 2 ∂σ - p * ⟪x, e⟫ ^ 2) ^ 2 ≤ fr p σ e * (‖x‖ ^ 2) ^ 2 := c
  rw [← Real.sqrt_sq (sq_nonneg ‖x‖), ← Real.sqrt_mul fr_nn]
  exact Real.abs_le_sqrt c'

theorem fr_tri : fr p σ e ≤ 2 * fd τ σ + 2 * fr p τ e := by
  simp only [fr, fd, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg ((mo τ i j - mo σ i j) + (mo τ i j - p * (e i * e j)))]

theorem Am_quad (hσ : Sph σ) (x : Ed d) : ⟪Am σ x, x⟫ = ∫ v, ⟪v, x⟫ ^ 2 ∂σ := by
  rw [Am_inner hσ]; exact integral_congr_ae (Eventually.of_forall fun v => (sq _).symm)

theorem Am_low (hσ : Sph σ) (he : ‖e‖ = 1) (h : √(fr p σ e) ≤ δ) : p - δ ≤ ‖Am σ‖ := by
  have a := (abs_le.mp (fr_quad hσ p e e)).1
  rw [he, real_inner_self_eq_norm_sq, he, ← Am_quad hσ] at a
  have b := (le_abs_self _).trans ((abs_real_inner_le_norm (Am σ e) e).trans (mul_le_mul_of_nonneg_right ((Am σ).le_opNorm e) (norm_nonneg _)))
  rw [he] at b
  linarith

theorem Am_top (hσ : Sph σ) (hu : u ∈ Vt' (Am σ)) (hn : ‖u‖ = 1) : ∫ v, ⟪v, u⟫ ^ 2 ∂σ = ‖Am σ‖ := by
  rw [← Am_quad hσ, Vt'_mem.mp hu, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring

/-- Unit vectors of the top eigenspace are almost collinear with the axis. -/
theorem top_al (hσ : Sph σ) (hp : 0 < p) (he : ‖e‖ = 1) (h : √(fr p σ e) ≤ δ) (hu : u ∈ Vt' (Am σ)) (hn : ‖u‖ = 1) : 1 - 2 * δ / p ≤ ⟪u, e⟫ ^ 2 := by
  have a := Am_low hσ he h
  have b := (abs_le.mp (fr_quad hσ p e u)).2
  rw [Am_top hσ hu hn, hn] at b
  have c : 1 - 2 * δ / p = (p - 2 * δ) / p := by field_simp
  rw [c, div_le_iff₀ hp]
  linarith

theorem fr_top (hσ : Sph σ) (hp : 0 ≤ p) (he : ‖e‖ = 1) (h : √(fr p σ e) ≤ δ) (hu : u ∈ Vt' (Am σ)) (hn : ‖u‖ = 1) : fr p σ u ≤ δ ^ 2 + 4 * p * δ := by
  have a := Am_low hσ he h
  have b := (abs_le.mp (fr_quad hσ p e e)).2
  rw [he, real_inner_self_eq_norm_sq, he] at b
  have c : fr p σ e ≤ δ ^ 2 := by
    rw [← Real.sq_sqrt (fr_nn (p := p) (σ := σ) (e := e))]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [fr_eq hσ, he] at c
  rw [fr_eq hσ, Am_top hσ hu hn, hn]
  have d := mul_le_mul_of_nonneg_left (show ∫ v, ⟪v, e⟫ ^ 2 ∂σ - ‖Am σ‖ ≤ 2 * δ by linarith) (by positivity : 0 ≤ 2 * p)
  linarith

theorem oG_sq_dv (hσ : Sph σ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : oG (fun r => r ^ 2) σ ≤ p ^ 2 + 2 * dv σ p := by
  have := hσ.prob
  have i := hσ.ball.dv_int p
  have a := integral_mono_ae (oG_int (G := fun r => r ^ 2) (by fun_prop) (B := 1) (fun r hr => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr)) hσ)
    ((integrable_const (p ^ 2)).fun_add (i.const_mul 2)) ((two_mem hσ).mono fun q hq => by
      simp only
      have : (⟪q.1, q.2⟫ - p) * (⟪q.1, q.2⟫ + p) ≤ |⟪q.1, q.2⟫ - p| * 2 := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩) (abs_nonneg _))
      linarith)
  rw [integral_add (integrable_const _) (i.const_mul 2), integral_const_mul] at a
  simpa [oG, dv] using a

theorem oG_sq_low (hσ : Sph σ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ^ 2 - 2 * oG (fun r => |(|r| - p)|) σ ≤ oG (fun r => r ^ 2) σ := by
  have := hσ.prob
  have i := oG_int (G := fun r => |(|r| - p)|) (by fun_prop) (B := 2) (fun r hr => by
    have := abs_le.mpr hr
    rw [abs_abs]; exact abs_le.mpr ⟨by linarith [abs_nonneg r], by linarith⟩) hσ
  have j := oG_int (G := fun r => r ^ 2) (by fun_prop) (B := 1) (fun r hr => by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hr)) hσ
  have a := integral_mono_ae ((integrable_const (p ^ 2)).sub (i.const_mul 2)) j ((two_mem hσ).mono fun q hq => by
      have hq := abs_le.mpr hq
      have h2 := abs_nonneg ⟪q.1, q.2⟫
      have : -((|⟪q.1, q.2⟫| - p) * (|⟪q.1, q.2⟫| + p)) ≤ |(|⟪q.1, q.2⟫| - p)| * 2 := (neg_le_abs _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _))
      have s := sq_abs ⟪q.1, q.2⟫
      change p ^ 2 - 2 * |(|⟪q.1, q.2⟫| - p)| ≤ ⟪q.1, q.2⟫ ^ 2
      linarith)
  have b : ∫ q : Ed d × Ed d, (p ^ 2 - 2 * |(|⟪q.1, q.2⟫| - p)|) ∂(σ.prod σ) = p ^ 2 - 2 * oG (fun r => |(|r| - p)|) σ := by
    rw [integral_sub (integrable_const _) (i.const_mul 2), integral_const_mul]; simp [oG]
  exact b ▸ a

/-- The second moment is near `p e eᵀ` for the direction of the mean. -/
theorem fr_dv (hσ : Sph σ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : fr p σ (dr (mn σ)) ≤ 4 * dv σ p := by
  have := hσ.prob
  have a := oG_sq_dv hσ h0 h1
  have b := (abs_le.mp (hσ.ball.mn_dv p)).1
  have dn := dv_nonneg σ p
  have c : ‖mn σ‖ ^ 2 ≤ ∫ v, ⟪v, dr (mn σ)⟫ ^ 2 ∂σ := by
    have i1 : Integrable (fun v : Ed d => ⟪v, dr (mn σ)⟫) σ := hσ.ball.id_int.inner_const _
    have i2 : Integrable (fun v : Ed d => ⟪v, dr (mn σ)⟫ ^ 2) σ := Integrable.of_bound (by fun_prop) 1 (hσ.nm.mono fun v hv => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (inner_le_one hv.le (dr_le _)))
    have e1 : ∫ v, ⟪v, dr (mn σ)⟫ ∂σ = ‖mn σ‖ := by
      have : ∫ v, ⟪v, dr (mn σ)⟫ ∂σ = ⟪dr (mn σ), mn σ⟫ := by
        rw [mn, ← integral_inner hσ.ball.id_int]; exact integral_congr_ae (Eventually.of_forall fun v => real_inner_comm _ _)
      rw [this, dr, real_inner_smul_left, real_inner_self_eq_norm_sq]
      by_cases h : ‖mn σ‖ = 0
      · simp [h]
      · field_simp
    have s := integral_nonneg (μ := σ) (f := fun v : Ed d => (⟪v, dr (mn σ)⟫ - ‖mn σ‖) ^ 2) fun v => sq_nonneg _
    have e2 (v : Ed d) : (⟪v, dr (mn σ)⟫ - ‖mn σ‖) ^ 2 = ⟪v, dr (mn σ)⟫ ^ 2 - 2 * ‖mn σ‖ * ⟪v, dr (mn σ)⟫ + ‖mn σ‖ ^ 2 := by ring
    simp only [e2] at s
    have i3 : Integrable (fun v : Ed d => ⟪v, dr (mn σ)⟫ ^ 2 - 2 * ‖mn σ‖ * ⟪v, dr (mn σ)⟫) σ := i2.sub (i1.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, e1] at s
    simp only [integral_const, probReal_univ, one_smul] at s
    linarith
  have n : (‖dr (mn σ)‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (dr_le _))
  rw [fr_eq hσ]
  have k1 := mul_le_mul_of_nonneg_left (show p - dv σ p ≤ ∫ v, ⟪v, dr (mn σ)⟫ ^ 2 ∂σ by linarith) (by positivity : 0 ≤ 2 * p)
  have k2 := mul_le_mul_of_nonneg_left n (sq_nonneg p)
  have k3 := mul_le_mul_of_nonneg_right h1 dn
  linarith

theorem unit_near {u e : Ed d} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {c : ℝ} (h : 1 - c ≤ ⟪u, e⟫ ^ 2) (h0 : 0 ≤ ⟪u, e⟫) : ‖u - e‖ ^ 2 ≤ 2 * c := by
  have a : ⟪u, e⟫ ≤ 1 := (le_abs_self _).trans (inner_le_one hu.le he.le)
  rw [norm_sub_sq_real, hu, he]; nlinarith
end

section
variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p l ε : ℝ} {d n : ℕ}

open Classical in
/-- **The fitted axis**: the direction of the posterior mean, or for a symmetric channel the normalized projection of an independent Gaussian vector on the top eigenspace. -/
def ax (ch : Chan π h) (d n : ℕ) (ω : Dt S (Ed d) n) : Ed d :=
  if Sy π h then dr (Pt (Am (dp ch (sphU (Ed d)) n 0 ω)) ω.2) else dr (dm ch (sphU (Ed d)) n 0 ω)

theorem Ex.po_congr {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : Ex E) {ρ : Measure E} {ω ω' : e.Ω} (h : e.L ω = e.L ω') : e.po ρ ω = e.po ρ ω' := by
  have c : e.ev ρ ω = e.ev ρ ω' := by unfold Ex.ev; rw [h]
  unfold Ex.po; rw [h, c]

/-- Without side observation the side coordinate plays no role. -/
theorem dp_nz (ch : Chan π h) (ρ : Measure (Ed d)) (x : Fin n → S × Ed d) (g g' : Ed d) : dp ch ρ n 0 (x, g) = dp ch ρ n 0 (x, g') := by
  have a (g : Ed d) (v : Ed d) : (dat ch (Ed d) n 0).L (x, g) v = (∏ i, (rw1 (Ed d) ch).L (x i) v) * 1 := by
    change (∏ i, (rw1 (Ed d) ch).L (x i) v) * Real.exp (en ((0:ℝ≥0):ℝ) (√((0:ℝ≥0):ℝ) • g) v) = _
    simp [en]
  have b : (dat ch (Ed d) n 0).L (x, g) = (dat ch (Ed d) n 0).L (x, g') := by funext v; rw [a, a]
  exact (dat ch (Ed d) n 0).po_congr b

theorem ax_meas [Nontrivial (Ed d)] (ch : Chan π h) : Measurable (ax ch d n) := by
  classical
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := kp_mk ch hρ n 0
  by_cases hS : Sy π h
  · have e : ax ch d n = fun ω => dr (Pt (Am (kp ch (sphU (Ed d)) n 0 ω)) ω.2) := by funext ω; rw [ax, if_pos hS]; rfl
    rw [e]
    exact dr_meas.comp (Pt_meas (kp ch (sphU (Ed d)) n 0) (fun ω => dp_sph ch n 0 hρ ω) measurable_snd)
  · have e : ax ch d n = fun ω => dr (dm ch (sphU (Ed d)) n 0 ω) := by funext ω; rw [ax, if_neg hS]
    rw [e]; exact dr_meas.comp (dm_meas ch n 0 hρ)

/-- Direction of the posterior mean with side observation. -/
def es (ch : Chan π h) (d n : ℕ) (t : ℝ≥0) (ω : Dt S (Ed d) n) : Ed d := dr (dm ch (sphU (Ed d)) n t ω)

open Classical in
/-- Vector whose product with the Gaussian vector decides the orientation. -/
def bv (ch : Chan π h) (d n : ℕ) (t : ℝ≥0) (b0 : Ed d) (ω : Dt S (Ed d) n) : Ed d :=
  if Pt (Am (dp ch (sphU (Ed d)) n 0 (nz (ω, 0)))) (es ch d n t ω) = 0 then b0 else Pt (Am (dp ch (sphU (Ed d)) n 0 (nz (ω, 0)))) (es ch d n t ω)

theorem bv_meas [Nontrivial (Ed d)] (ch : Chan π h) (t : ℝ≥0) (b0 : Ed d) : Measurable (bv ch d n t b0) := by
  classical
  have hρ := sphU_sph (E := Ed d)
  have := hρ.prob
  have := kp_mk ch hρ n 0
  have m0 : Measurable fun ω : Dt S (Ed d) n => nz (ω, (0 : Ed d)) := nz_meas.comp (by fun_prop)
  let κ : Kernel (Dt S (Ed d) n) (Ed d) := (kp ch (sphU (Ed d)) n 0).comap _ m0
  have m1 : Measurable fun ω => Pt (Am (κ ω)) (es ch d n t ω) := Pt_meas κ (fun ω => dp_sph ch n 0 hρ _) (dr_meas.comp (dm_meas ch n t hρ))
  exact Measurable.ite (measurableSet_eq_fun m1 measurable_const) measurable_const m1

theorem bv_ne (ch : Chan π h) (t : ℝ≥0) {b0 : Ed d} (hb : b0 ≠ 0) (ω : Dt S (Ed d) n) : bv ch d n t b0 ω ≠ 0 := by
  classical
  unfold bv; split_ifs with h
  · exact hb
  · exact h

open Classical in
/-- Orientation of the axis relative to the direction with side observation. -/
def sga (ch : Chan π h) (d n : ℕ) (t : ℝ≥0) (b0 : Ed d) (x : Dt S (Ed d) n × Ed d) : ℝ := if Sy π h then (if 0 ≤ ⟪x.2, bv ch d n t b0 x.1⟫ then 1 else -1) else 1

/-- The fitted axis is good. -/
structure Ga (ch : Chan π h) (p : ℝ) (t : ℝ≥0) (b0 : Ed d) (ε : ℝ) (x : Dt S (Ed d) n × Ed d) : Prop where
  one : ‖ax ch d n (nz x)‖ = 1
  near : ‖ax ch d n (nz x) - sga ch d n t b0 x • es ch d n t x.1‖ ^ 2 ≤ ε
  mom : fr p (dp ch (sphU (Ed d)) n 0 (nz x)) (ax ch d n (nz x)) ≤ ε

theorem dm_pos (ch : Chan π h) {ρ : Measure (Ed d)} (hρ : Sph ρ) (hp : 0 < p) {t : ℝ≥0} {ω : Dt S (Ed d) n} (H : dv (dp ch ρ n t ω) p ≤ p / 2) : p / 2 ≤ ‖dm ch ρ n t ω‖ ^ 2 ∧ dm ch ρ n t ω ≠ 0 := by
  have a := (abs_le.mp ((dp_sph ch n t hρ ω).ball.mn_dv p)).1
  have b : p / 2 ≤ ‖dm ch ρ n t ω‖ ^ 2 := by unfold dm; linarith
  refine ⟨b, fun h => ?_⟩
  rw [h, norm_zero] at b; linarith

/-- Asymmetric case. -/
theorem Ga.asym [Nontrivial (Ed d)] (ch : Chan π h) (hS : ¬ Sy π h) (hp : 0 < p) (p1 : p ≤ 1) {t : ℝ≥0} {b0 : Ed d} {x : Dt S (Ed d) n × Ed d} {η : ℝ} (h1 : dv (dp ch (sphU (Ed d)) n 0 (nz x)) p ≤ η) (h2 : dv (dp ch (sphU (Ed d)) n t x.1) p ≤ η)
    (h3 : ‖dm ch (sphU (Ed d)) n t x.1 - dm ch (sphU (Ed d)) n 0 (nz x)‖ ^ 2 ≤ η) (hη : η ≤ p / 2) (e1 : 4 * η ≤ ε) (e2 : 8 * η / p ≤ ε) : Ga ch p t b0 ε x := by
  have hρ := sphU_sph (E := Ed d)
  have ea : ax ch d n (nz x) = dr (dm ch (sphU (Ed d)) n 0 (nz x)) := by rw [ax, if_neg hS]
  have es' : sga ch d n t b0 x = 1 := by rw [sga, if_neg hS]
  obtain ⟨-, n0⟩ := dm_pos ch hρ hp (h1.trans hη)
  obtain ⟨m1, n1⟩ := dm_pos ch hρ hp (h2.trans hη)
  refine ⟨by rw [ea]; exact dr_norm n0, ?_, ?_⟩
  · rw [es', one_smul, ea, norm_sub_rev]
    have a := unit_sub n1 (y := dm ch (sphU (Ed d)) n 0 (nz x))
    refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (le_trans ?_ e2)
    have pm : 0 < ‖dm ch (sphU (Ed d)) n t x.1‖ ^ 2 := by linarith
    rw [div_pow, mul_pow, div_le_div_iff₀ pm hp]
    have := mul_le_mul_of_nonneg_right h3 hp.le
    have := mul_le_mul_of_nonneg_left m1 ((sq_nonneg _).trans h3)
    linarith
  · rw [ea]
    refine (fr_dv (dp_sph ch n 0 hρ (nz x)) hp.le p1).trans ?_
    linarith

/-- Symmetric case. -/
theorem Ga.symm [Nontrivial (Ed d)] (ch : Chan π h) (hS : Sy π h) (hp : 0 < p) (p1 : p ≤ 1) {t : ℝ≥0} {b0 : Ed d} {x : Dt S (Ed d) n × Ed d} {η δ : ℝ} (h2 : dv (dp ch (sphU (Ed d)) n t x.1) p ≤ η)
    (h3 : fd (dp ch (sphU (Ed d)) n t x.1) (dp ch (sphU (Ed d)) n 0 (nz x)) ≤ η) (hx : ⟪x.2, bv ch d n t b0 x.1⟫ ≠ 0) (hη : η ≤ p / 2) (δ0 : 0 ≤ δ) (hδ : 10 * η ≤ δ ^ 2) (hδ' : 2 * δ < p) (e1 : δ ^ 2 + 4 * p * δ ≤ ε) (e2 : 4 * δ / p ≤ ε) : Ga ch p t b0 ε x := by
  have hρ := sphU_sph (E := Ed d)
  have ea : ax ch d n (nz x) = dr (Pt (Am (dp ch (sphU (Ed d)) n 0 (nz x))) x.2) := by rw [ax, if_pos hS]; rfl
  obtain ⟨-, n1⟩ := dm_pos ch hρ hp (h2.trans hη)
  have ne : ‖es ch d n t x.1‖ = 1 := dr_norm n1
  have eb : dp ch (sphU (Ed d)) n 0 (nz (x.1, 0)) = dp ch (sphU (Ed d)) n 0 (nz x) := dp_nz ch _ _ _ _
  set σ := dp ch (sphU (Ed d)) n 0 (nz x) with hσ
  have sσ : Sph σ := dp_sph ch n 0 hρ (nz x)
  have f1 : fr p (dp ch (sphU (Ed d)) n t x.1) (es ch d n t x.1) ≤ 4 * η := (fr_dv (dp_sph ch n t hρ x.1) hp.le p1).trans (by linarith)
  have f2 : √(fr p σ (es ch d n t x.1)) ≤ δ := by
    rw [Real.sqrt_le_left δ0]
    exact (fr_tri (τ := dp ch (sphU (Ed d)) n t x.1)).trans (by linarith)
  have c1 : 2 * δ / p < 1 := by rwa [div_lt_one hp]
  -- the projection of the axis with side observation is not zero
  have P0 : Pt (Am σ) (es ch d n t x.1) ≠ 0 := by
    obtain ⟨u, hu, nu⟩ := top_vec (Am_symm sσ) (Am_nn sσ) (Am_ne sσ)
    have a := top_al sσ hp ne f2 hu nu
    intro h0
    have b : ⟪u, es ch d n t x.1⟫ = 0 := by
      have : ⟪(Vt' (Am σ)).starProjection u, es ch d n t x.1⟫ = ⟪u, (Vt' (Am σ)).starProjection (es ch d n t x.1)⟫ := Submodule.inner_starProjection_left_eq_right _ _ _
      rw [Submodule.starProjection_eq_self_iff.mpr hu] at this
      rw [this]
      have h0' : (Vt' (Am σ)).starProjection (es ch d n t x.1) = 0 := h0
      rw [h0', inner_zero_right]
    rw [b] at a; linarith
  have bb : bv ch d n t b0 x.1 = Pt (Am σ) (es ch d n t x.1) := by unfold bv; rw [eb, if_neg P0]
  have sw : ⟪x.2, bv ch d n t b0 x.1⟫ = ⟪Pt (Am σ) x.2, es ch d n t x.1⟫ := by
    rw [bb]; exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm
  have Pg : Pt (Am σ) x.2 ≠ 0 := fun h0 => hx (by rw [sw, h0, inner_zero_left])
  set u := dr (Pt (Am σ) x.2) with hu
  have nu : ‖u‖ = 1 := dr_norm Pg
  have mu : u ∈ Vt' (Am σ) := Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have al := top_al sσ hp ne f2 mu nu
  have ui : ⟪u, es ch d n t x.1⟫ = ‖Pt (Am σ) x.2‖⁻¹ * ⟪x.2, bv ch d n t b0 x.1⟫ := by rw [sw, hu, dr, real_inner_smul_left]
  have ip : 0 < ‖Pt (Am σ) x.2‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr Pg)
  have ea : ax ch d n (nz x) = u := ea
  refine ⟨by rw [ea]; exact nu, ?_, ?_⟩
  · rw [ea]
    refine le_trans ?_ e2
    have k : 4 * δ / p = 2 * (2 * δ / p) := by ring
    rw [k]
    unfold sga
    rw [if_pos hS]
    split_ifs with hs
    · rw [one_smul]; exact unit_near nu ne al (by rw [ui]; positivity)
    · have hs' : ⟪x.2, bv ch d n t b0 x.1⟫ ≤ 0 := (not_le.mp hs).le
      rw [neg_one_smul]
      refine unit_near nu (by rw [norm_neg]; exact ne) (by rw [inner_neg_right, neg_sq]; exact al) ?_
      rw [inner_neg_right, ui]
      have := mul_nonneg ip.le (neg_nonneg.mpr hs')
      linarith
  · rw [ea]
    exact (fr_top sσ hp.le ne f2 mu nu).trans e1
end
end Full
