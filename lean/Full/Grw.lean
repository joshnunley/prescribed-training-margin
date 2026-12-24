import Full.Gen3
/-! **Growth of the relative entropy per row**, with and without side observation. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

theorem Ex.swap_iso (e e' : Ex E) : (e.mul e').Iso (e'.mul e) := ⟨Prod.swap, Measure.measurePreserving_swap (μ := e.P) (ν := e'.P), fun _ _ => mul_comm _ _⟩

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} (ch : Chan π h)

/-- Entropy of the next row. -/
def nr (ρ : Measure E) (n : ℕ) (t : ℝ≥0) : ℝ := (ex ch E n t).av (rw1 E ch).inf ρ

theorem nr_eq (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : nr ch ρ n t = At ch ρ (n + 1) t - At ch ρ n t := by
  rw [At_succ ch hρ, nr]; ring

theorem nr_mono (hρ : Sph ρ) (t : ℝ≥0) : Monotone fun n => nr ch ρ n t := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 : nr ch ρ (n + 1) t = (ex ch E n t).av ((rw1 E ch).av (rw1 E ch).inf) ρ := by
    refine (((rw1 E ch).swap_iso (ex ch E n t)).av hρ (rw1 E ch).obs_inf).trans ((ex ch E n t).av_mul _ hρ (rw1 E ch).obs_inf)
  rw [h1]
  exact (ex ch E n t).av_mono hρ (rw1 E ch).obs_inf ((rw1 E ch).obs_av (rw1 E ch).obs_inf) fun σ hσ => (rw1 E ch).inf_grow _ hσ

theorem nr_nn (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : 0 ≤ nr ch ρ n t := by
  rw [← (ex ch E n t).av_const hρ 0]
  exact (ex ch E n t).av_mono hρ (Obs.const 0) (rw1 E ch).obs_inf fun σ _ => (rw1 E ch).inf_nn σ

theorem nr_le (hρ : Sph ρ) (n : ℕ) (t : ℝ≥0) : nr ch ρ n t ≤ (rw1 E ch).J := by
  rw [← (ex ch E n t).av_const hρ (rw1 E ch).J]
  exact (ex ch E n t).av_mono hρ (rw1 E ch).obs_inf (Obs.const _) fun σ hσ => (rw1 E ch).inf_le hσ

/-- The entropy lies above its supporting lines. -/
theorem slope (hρ : Sph ρ) (n N : ℕ) (t : ℝ≥0) : ((N : ℝ) - n) * nr ch ρ n t ≤ At ch ρ N t - At ch ρ n t := by
  have m := nr_mono ch hρ t
  rcases le_total n N with hN | hN
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ih (Nat.le_add_right _ _)
      have b : nr ch ρ n t ≤ nr ch ρ (n + j) t := m (Nat.le_add_right _ _)
      rw [nr_eq ch hρ (n + j)] at b
      push_cast at a ⊢
      rw [show n + (j + 1) = n + j + 1 from rfl]; linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    have key : ∀ i ≤ j, At ch ρ (N + i) t - At ch ρ N t ≤ i * nr ch ρ (N + j) t := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have a := ih (by omega)
        have b : nr ch ρ (N + i) t ≤ nr ch ρ (N + j) t := m (by omega)
        rw [nr_eq ch hρ (N + i)] at b
        push_cast
        rw [show N + (i + 1) = N + i + 1 from rfl]; linarith
    have := key j le_rfl
    push_cast; linarith
end

variable {l θ s : ℝ}

theorem fl_near (hθ : 0 ≤ θ) (n : ℕ) : |(⌊θ * n⌋₊ : ℝ) - θ * n| ≤ 1 := by
  have a := Nat.floor_le (by positivity : 0 ≤ θ * n)
  have b := Nat.lt_floor_add_one (θ * n)
  rw [abs_le]; constructor <;> linarith

theorem fl_ratio (hθ : 0 ≤ θ) : Tendsto (fun k : ℕ × ℕ => (⌊θ * k.2⌋₊ : ℝ) / k.2) (Rg l) (𝓝 θ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp (Rg.rows (l := l)))
  filter_upwards [Rg.pos] with k hk
  rw [Real.norm_eq_abs, div_sub' hk.ne', abs_div, abs_of_pos hk, Function.comp, ← one_div, mul_comm (k.2 : ℝ)]
  exact div_le_div_of_nonneg_right (fl_near hθ _) hk.le

theorem Rg.fl (hθ : 0 < θ) : Tendsto (fun k : ℕ × ℕ => (k.1, ⌊θ * k.2⌋₊)) (Rg l) (Rg (l / θ)) := by
  refine Rg.to ?_ ?_
  · exact tendsto_nat_floor_atTop.comp (Rg.rows.const_mul_atTop hθ)
  · refine (Rg.ratio.div (fl_ratio hθ.le) hθ.ne').congr' ?_
    filter_upwards [Rg.pos] with k hk
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hk.ne']

section
variable {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1)) (hm : MonotoneOn F (Icc 0 1))
include hc hm

/-- Near-maximizers for a changed number of rows and a weak side observation. -/
theorem Uni.move {p : ℝ} (hl : 0 < l) (h : Uni F l p) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ θ s : ℝ, 0 < θ → 0 ≤ s → |θ - 1| ≤ η → s ≤ η →
    ∃ q ∈ Ico (0:ℝ) 1, |q - p| < ε ∧ θ * Jm F (l / θ) s - Jm F l s ≤ (θ - 1) * F q := by
  obtain ⟨η, η0, H⟩ := Uni.stab hc hm hl h hε
  set K := |F 0| + |F 1| + l with hK
  have K0 : 0 < K := by positivity
  have hF : ∀ q ∈ Icc (0:ℝ) 1, |F q| ≤ |F 0| + |F 1| := fun q hq => by
    have a := hm ⟨le_rfl, zero_le_one⟩ hq hq.1
    have b := hm hq ⟨zero_le_one, le_rfl⟩ hq.2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (F 0), abs_nonneg (F 1)]
    · linarith [le_abs_self (F 1), abs_nonneg (F 0)]
  refine ⟨η / K, by positivity, fun θ s hθ hs h1 h2 => ?_⟩
  obtain ⟨q, hq, mq, eq⟩ := jm_ex hc hm (div_pos hl hθ) hs
  have e (r : ℝ) : Jp (fun r => θ * F r + l / 2 * (s * r)) l 0 r = θ * Jp F (l / θ) s r := by unfold Jp; field_simp; ring
  refine ⟨q, hq, H (fun r => θ * F r + l / 2 * (s * r)) (fun r hr => ?_) q hq fun r hr => ?_, ?_⟩
  · have a : θ * F r + l / 2 * (s * r) - F r = (θ - 1) * F r + l / 2 * (s * r) := by ring
    rw [a]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by have := hr.1; positivity : 0 ≤ l / 2 * (s * r))]
    have b1 := mul_le_mul h1 (hF r hr) (abs_nonneg _) (by positivity)
    have b2 : l / 2 * (s * r) ≤ η / K * l := by
      have := mul_le_mul h2 hr.2 hr.1 (by positivity)
      nlinarith [mul_nonneg hs hr.1]
    have b3 : η / K * (|F 0| + |F 1|) + η / K * l = η := by rw [← mul_add, ← hK]; field_simp
    linarith
  · change Jp _ l 0 r ≤ Jp _ l 0 q
    rw [e, e]; exact mul_le_mul_of_nonneg_left (mq hr) hθ.le
  · have a : Jp F l s q ≤ Jm F l s := jm_le hl.le hs hq hm
    rw [eq]
    have b : θ * Jp F (l / θ) s q = (θ - 1) * F q + Jp F l s q := by unfold Jp; field_simp; ring
    rw [b]; linarith
end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ} {p : ℝ}

theorem nr_side (ch : Chan π h) (hl : 0 < l) (hs : 0 ≤ s) (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in Rg l,
    (θ - 1) * nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ≤ θ * Jm (Psi π h) (l / θ) s - Jm (Psi π h) l s + ε := by
  have := ch.prob
  set J := ∫ p, klFun (h p.1 p.2) ∂(π.prod (gaussianReal 0 1)) with hJ
  have t1 := At_lim ch hl hs
  have t2 : Tendsto (fun k : ℕ × ℕ => (⌊θ * k.2⌋₊ : ℝ) / k.2 * (At ch (sphU (Ed k.1)) ⌊θ * k.2⌋₊ (sst (Ed k.1) s) / ⌊θ * k.2⌋₊)) (Rg l) (𝓝 (θ * Jm (Psi π h) (l / θ) s)) :=
    (fl_ratio hθ.le).mul ((At_lim ch (div_pos hl hθ) hs).comp (Rg.fl hθ))
  have t3 : Tendsto (fun k : ℕ × ℕ => |J| * ((k.2 : ℝ))⁻¹) (Rg l) (𝓝 (|J| * 0)) := (tendsto_inv_atTop_zero.comp Rg.rows).const_mul _
  have t4 := (t2.sub t1).add t3
  rw [mul_zero, add_zero] at t4
  filter_upwards [t4.eventually_le_const (lt_add_of_pos_right _ hε), Rg.pos, (Rg.dim hl).eventually_ge_atTop 1, (Rg.fl (l := l) hθ).eventually Rg.pos] with k hk k0 d1 N0
  have : Nonempty (Fin k.1) := ⟨⟨0, by exact_mod_cast d1⟩⟩
  have hρ := sphU_sph (E := Ed k.1)
  have N0 : (0:ℝ) < ⌊θ * k.2⌋₊ := N0
  have a := slope ch hρ k.2 ⌊θ * k.2⌋₊ (sst (Ed k.1) s)
  have b0 := nr_nn ch hρ k.2 (sst (Ed k.1) s)
  have b1 : nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ≤ |J| := (nr_le ch hρ k.2 _).trans (le_abs_self _)
  refine le_trans ?_ hk
  set A := nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s)
  have c := fl_near hθ.le k.2
  have d : (θ * k.2 - ⌊θ * k.2⌋₊) * A ≤ 1 * |J| := by
    refine (mul_le_mul_of_nonneg_right ((neg_sub _ _).symm.le.trans (neg_le_of_abs_le c |> fun h => by linarith)) b0).trans (mul_le_mul_of_nonneg_left b1 zero_le_one)
  have e1 : (⌊θ * k.2⌋₊ : ℝ) / k.2 * (At ch (sphU (Ed k.1)) ⌊θ * k.2⌋₊ (sst (Ed k.1) s) / ⌊θ * k.2⌋₊) = At ch (sphU (Ed k.1)) ⌊θ * k.2⌋₊ (sst (Ed k.1) s) / k.2 := by field_simp
  rw [e1, ← sub_div, ← div_eq_mul_inv, ← add_div, le_div_iff₀ k0]
  nlinarith

/-- **The next row carries almost the same entropy without the side observation.** -/
theorem nr_lim (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l,
    nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) - nr ch (sphU (Ed k.1)) k.2 0 ≤ ε := by
  have pI : p ∈ Icc (0:ℝ) 1 := ⟨hu.mem.1, hu.mem.2.le⟩
  obtain ⟨η, η0, H⟩ := Metric.continuousWithinAt_iff.mp (ch.psi_cont p pI) (ε / 4) (by positivity)
  obtain ⟨κ, κ0, K⟩ := Uni.move ch.psi_cont ch.psi_mono hl hu η0
  set δ := min κ (1 / 2) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 / 2 := min_le_right _ _
  have δ2 : δ ≤ κ := min_le_left _ _
  have near {q : ℝ} (hq : q ∈ Ico (0:ℝ) 1) (h' : |q - p| < η) : |Psi π h q - Psi π h p| < ε / 4 := by
    have := H ⟨hq.1, hq.2.le⟩ (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
  filter_upwards [Ioo_mem_nhdsGT κ0] with s hs
  obtain ⟨q1, m1, n1, i1⟩ := K (1 + δ) s (by positivity) hs.1.le (by rw [add_sub_cancel_left, abs_of_pos δ0]; exact δ2) hs.2.le
  obtain ⟨q2, m2, n2, i2⟩ := K (1 - δ) 0 (by linarith) le_rfl (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos δ0]; exact δ2) κ0.le
  filter_upwards [nr_side ch hl hs.1.le (show 0 < 1 + δ by positivity) (show 0 < δ * (ε / 4) by positivity), nr_side ch hl le_rfl (show 0 < 1 - δ by linarith) (show 0 < δ * (ε / 4) by positivity)] with k a1 a2
  rw [sst_zero] at a2
  have g1 := abs_lt.mp (near m1 n1)
  have g2 := abs_lt.mp (near m2 n2)
  have u1 : nr ch (sphU (Ed k.1)) k.2 (sst (Ed k.1) s) ≤ Psi π h q1 + ε / 4 := by
    refine le_of_mul_le_mul_left ?_ δ0
    linarith
  have u2 : Psi π h q2 - ε / 4 ≤ nr ch (sphU (Ed k.1)) k.2 0 := by
    refine le_of_mul_le_mul_left ?_ δ0
    linarith
  linarith [g1.2, g2.1]
end Full
