import Full.Dat1
/-! Iterated limits: first many rows, then a weak side observation, then a short auxiliary vector. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

/-- The iterated limit in `(r, s, (d, n))`. -/
def Ft (l : ℝ) : Filter (ℝ × ℝ × (ℕ × ℕ)) := (𝓝[>] (0:ℝ)).bind fun r => (𝓝[>] (0:ℝ)).bind fun s => (Rg l).map fun k => (r, s, k)

section
variable {l : ℝ}
theorem Ft_iff {P : ℝ × ℝ × (ℕ × ℕ) → Prop} : (∀ᶠ z in Ft l, P z) ↔ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l, P (r, s, k) := by
  simp only [Ft, eventually_bind, eventually_map]

theorem Ft_r {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0:ℝ), P r) : ∀ᶠ z in Ft l, P z.1 :=
  Ft_iff.mpr (h.mono fun _ hr => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hr)
theorem Ft_s {P : ℝ → ℕ × ℕ → Prop} (h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l, P s k) : ∀ᶠ z in Ft l, P z.2.1 z.2.2 := Ft_iff.mpr (Eventually.of_forall fun _ => h)
theorem Ft_k {P : ℕ × ℕ → Prop} (h : ∀ᶠ k in Rg l, P k) : ∀ᶠ z in Ft l, P z.2.2 := Ft_s (Eventually.of_forall fun _ => h)
/-- A tolerance may depend on the length of the auxiliary vector. -/
theorem Ft_rs {P : ℝ → ℝ → ℕ × ℕ → Prop} (h : ∀ r > 0, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ k in Rg l, P r s k) : ∀ᶠ z in Ft l, P z.1 z.2.1 z.2.2 :=
  Ft_iff.mpr (by filter_upwards [self_mem_nhdsWithin] with r hr; exact h r hr)

/-- Ranges of the parameters. -/
structure Zg (l : ℝ) (z : ℝ × ℝ × (ℕ × ℕ)) : Prop where
  r0 : 0 < z.1
  s0 : 0 < z.2.1
  d1 : 1 ≤ z.2.2.1
  n1 : 1 ≤ z.2.2.2
  up : (z.2.2.1 : ℝ) ≤ 2 * l * z.2.2.2
  low : l / 2 * z.2.2.2 ≤ z.2.2.1

theorem Zg_ev (hl : 0 < l) : ∀ᶠ z in Ft l, Zg l z := by
  filter_upwards [Ft_r (l := l) (P := fun r => 0 < r) self_mem_nhdsWithin, Ft_s (l := l) (P := fun s _ => 0 < s) (by filter_upwards [self_mem_nhdsWithin] with s hs; exact Eventually.of_forall fun _ => hs),
    Ft_k ((Rg.dim hl).eventually_ge_atTop 1), Ft_k (Rg.rows.eventually_ge_atTop 1), Ft_k (Rg.up hl), Ft_k (Rg.low hl)] with z a b c d e f
  exact ⟨a, b, by exact_mod_cast c, by exact_mod_cast d, e, f⟩

theorem Zg.n0 {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : (0:ℝ) < z.2.2.2 := by exact_mod_cast g.n1
theorem Zg.d0 {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : (0:ℝ) < z.2.2.1 := by exact_mod_cast g.d1
theorem Zg.nt {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Nontrivial (Ed z.2.2.1) := by
  have : Nonempty (Fin z.2.2.1) := ⟨⟨0, g.d1⟩⟩
  infer_instance
theorem Zg.sph {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Sph (sphU (Ed z.2.2.1)) := by
  have := g.nt
  exact sphU_sph
/-- Length scale of the auxiliary vector. -/
def rz (z : ℝ × ℝ × (ℕ × ℕ)) : ℝ := z.1 / √z.2.2.1
theorem Zg.R0 {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : 0 < rz z := div_pos g.r0 (Real.sqrt_pos.mpr g.d0)
theorem Zg.R2 {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : rz z ^ 2 * z.2.2.1 = z.1 ^ 2 := by
  have := g.d0
  rw [rz, div_pow, Real.sq_sqrt this.le, div_mul_cancel₀ _ this.ne']

theorem small_r {ε : ℝ} (hε : 0 < ε) (A : ℝ) : ∀ᶠ z in Ft l, A * z.1 ≤ ε := by
  refine Ft_r (P := fun r => A * r ≤ ε) ?_
  have : Tendsto (fun r : ℝ => A * r) (𝓝[>] 0) (𝓝 (A * 0)) := ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at this
  exact this.eventually (eventually_le_nhds hε)
theorem r_le_one : ∀ᶠ z in Ft l, z.1 ≤ 1 := (small_r one_pos 1).mono fun z hz => by linarith
end

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h h1 h2 : S → ℝ → ℝ} {c C Λ p l : ℝ}

/-- Law of the data. -/
def Mz (ch : Chan π h) (z : ℝ × ℝ × (ℕ × ℕ)) : Measure (Dt S (Ed z.2.2.1) z.2.2.2) := dl ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1)
/-- Posterior mean. -/
def mz (ch : Chan π h) (z : ℝ × ℝ × (ℕ × ℕ)) (ω : Dt S (Ed z.2.2.1) z.2.2.2) : Ed z.2.2.1 := dm ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) ω
variable (h1 h2 p) in
/-- Joint law of the data and the auxiliary vector. -/
def Pz (ch : Chan π h) (L b : ℝ) (z : ℝ × ℝ × (ℕ × ℕ)) : Measure (Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1) :=
  P1 h1 h2 p ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) L b (rz z)
/-- Deviation of the auxiliary vector. -/
def wz (ch : Chan π h) (z : ℝ × ℝ × (ℕ × ℕ)) (q : Dt S (Ed z.2.2.1) z.2.2.2 × Ed z.2.2.1) : Ed z.2.2.1 := q.2 - mz ch z q.1

/-- Average over the rows of a function of mark and margin along `v`. -/
def av {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (ψ : S → ℝ → ℝ) (ω : Dt S E n) (v : E) : ℝ := (∑ i, ψ (ω.1 i).1 ⟪(ω.1 i).2, v⟫) / n

theorem mz_meas (ch : Chan π h) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Measurable (mz ch z) := dm_meas ch _ _ g.sph
theorem mz_le (ch : Chan π h) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) (ω : Dt S (Ed z.2.2.1) z.2.2.2) : ‖mz ch z ω‖ ≤ 1 := dm_norm ch _ _ g.sph ω
theorem wz_meas (ch : Chan π h) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Measurable (wz ch z) := dl'_meas ch g.sph
theorem Mz_prob (ch : Chan π h) {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : IsProbabilityMeasure (Mz ch z) := dl_prob ch _ _ g.sph

/-- The posterior mean has squared length close to `p`. -/
theorem msq_z (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, Mb (Mz ch z) (fun ω => |‖mz ch z ω‖ ^ 2 - p|) ε := by
  filter_upwards [Ft_s (ov_lim ch hl hu hε), Zg_ev hl] with z hz g
  have hρ := g.sph
  refine Mb.mono (G := fun ω => dv (dp ch (sphU (Ed z.2.2.1)) z.2.2.2 (sst (Ed z.2.2.1) z.2.1) ω) p) ⟨ov_int ch _ _ hρ, hz⟩ ?_ (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun ω => (dp_sph ch _ _ hρ ω).ball.mn_dv p)
  exact ((((mz_meas ch g).norm.pow_const 2).sub_const p).abs).aestronglyMeasurable

namespace Smo
variable (T : Smo h h1 h2 c C Λ) (ch : Chan π h) (hl : 0 < l) (hu : Uni (Psi π h) l p)
include T hl

theorem op_z (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in Ft l, Mb (Mz ch z) (fun ω => ‖dx ω‖ ^ (2 * j)) (B * (z.2.2.2 : ℝ) ^ j) := by
  obtain ⟨B, B0, hB⟩ := T.toTam.op_mom ch hl j
  exact ⟨B, B0, (Ft_k hB).mono fun z hz => hz _⟩

include hu
theorem ma_z {ψ : S → ℝ → ℝ} {K L : ℝ} (q : Qd ψ K L) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, Mb (Mz ch z) (fun ω => |av ψ ω (mz ch z ω) - lm π h p fun m u => ψ m (rg h h1 p m u)|) ε := by
  filter_upwards [Ft_s (T.ma_lim ch hl hu q hε), Zg_ev hl] with z hz g
  have := dl_prob ch z.2.2.2 (sst (Ed z.2.2.1) z.2.1) g.sph
  exact ⟨((ma_int T.toTam ch g.sph _ _ q).sub (integrable_const _)).abs, hz⟩

variable {L b : ℝ} (hb : 0 < b)
include hb
theorem Pz_prob {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : IsProbabilityMeasure (Pz h1 h2 p ch L b z) := T.P1_prob ch g.sph hu.mem.2 L hb g.R0
theorem Pz_fst {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) {F : Dt S (Ed z.2.2.1) z.2.2.2 → ℝ} {B : ℝ} (hF : Mb (Mz ch z) F B) : Mb (Pz h1 h2 p ch L b z) (fun q => F q.1) B :=
  T.P1_fst ch g.sph hu.mem.2 L hb g.R0 hF

/-- Mean square length of the deviation. -/
theorem wz_two {z : ℝ × ℝ × (ℕ × ℕ)} (g : Zg l z) : Mb (Pz h1 h2 p ch L b z) (fun q => ‖wz ch z q‖ ^ 2) (z.1 ^ 2 / b ^ 2) := by
  refine (T.P1_dl ch g.sph hu.mem.2 L hb g.R0).le (le_of_eq ?_)
  rw [ed_dim, mul_right_comm, g.R2]; field_simp

theorem wz_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in Ft l, Mb (Pz h1 h2 p ch L b z) (fun q => ‖wz ch z q‖ ^ 2) ε := by
  filter_upwards [Zg_ev hl, small_r (l := l) hε (1 / b ^ 2), r_le_one] with z g h1 h2
  refine (T.wz_two ch hl hu hb g).le ?_
  have := g.r0
  calc z.1 ^ 2 / b ^ 2 = 1 / b ^ 2 * z.1 * z.1 := by ring
    _ ≤ 1 / b ^ 2 * z.1 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ε := by linarith
end Smo
end Full
