import Full.Convex
/-! Limit argument for the entropy: paths in the number of rows and the strength of the side observation. -/
open MeasureTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Full

theorem shift_avg {f : ℝ → ℝ} (hf : Monotone f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {s B : ℝ} (hs : 0 ≤ s) :
    ∫ b in (0:ℝ)..B, (f (b + s) - f b) ≤ s := by
  have i (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have i' : IntervalIntegrable (fun b => f (b + s)) volume 0 B := (hf.comp fun a b (h : a ≤ b) => by simpa using h).intervalIntegrable
  rw [intervalIntegral.integral_sub i' (i 0 B), intervalIntegral.integral_comp_add_right (fun x => f x) s]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (i 0 (0 + s)) (i (0 + s) (B + s))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (i 0 B) (i B (B + s))
  have h2 : 0 ≤ ∫ x in (0:ℝ)..(0 + s), f x := intervalIntegral.integral_nonneg (by linarith) fun x _ => h0 x
  have h3 : ∫ x in B..(B + s), f x ≤ ∫ _x in B..(B + s), (1:ℝ) := intervalIntegral.integral_mono_on (by linarith) (i _ _) (by simp) fun x _ => h1 x
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h3
  linarith

/-- Maps that increase distances to the right. -/
def Exn (τ : ℝ → ℝ) : Prop := ∀ b s, 0 ≤ s → τ b + s ≤ τ (b + s)

theorem Exn.mono {τ : ℝ → ℝ} (h : Exn τ) : Monotone τ := fun a b hab => by
  have := h a (b - a) (sub_nonneg.mpr hab)
  rw [add_sub_cancel] at this; linarith

theorem Exn.avg {τ f : ℝ → ℝ} (h : Exn τ) (hf : Monotone f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B) :
    ∫ b in (0:ℝ)..B, (f (τ b + s) - f (τ b)) ≤ s := by
  have m1 : Monotone fun b => f (τ b + s) := fun a b hab => hf (by linarith [h.mono hab])
  have m2 : Monotone fun b => f (τ b) := hf.comp h.mono
  have m3 : Monotone fun b => f (τ (b + s)) := fun a b hab => hf (h.mono (by linarith))
  refine le_trans (intervalIntegral.integral_mono_on hB (m1.intervalIntegrable.sub m2.intervalIntegrable) (m3.intervalIntegrable.sub m2.intervalIntegrable)
    fun b _ => ?_) (shift_avg m2 (fun _ => h0 _) (fun _ => h1 _) hs)
  exact sub_le_sub_right (hf (h b s hs)) _

/-- The objective at overlap `r`. -/
def obj (d : ℝ) (F : ℝ → ℝ) (n t r : ℝ) : ℝ := n * F r + (d * (r + Real.log (1 - r)) + t * r) / 2
/-- Its supremum. -/
def Us (d : ℝ) (F : ℝ → ℝ) (n t : ℝ) : ℝ := sSup (obj d F n t '' Ico 0 1)

theorem rlog_le {r : ℝ} (h : r < 1) : r + Real.log (1 - r) ≤ 0 := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - r by linarith); linarith

theorem rlog_anti {r θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ r) (h1 : r < 1) : r + Real.log (1 - r) ≤ θ + Real.log (1 - θ) := by
  have a : 0 < 1 - θ := by linarith
  have b : 0 < 1 - r := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at this
  have h2 : (1 - r) / (1 - θ) - 1 ≤ θ - r := by
    rw [div_sub_one a.ne', div_le_iff₀ a]; nlinarith
  linarith

section
variable {d : ℝ} {F : ℝ → ℝ} (hd : 0 ≤ d) (hm : MonotoneOn F (Icc 0 1))
include hd hm

theorem obj_le {n t r : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (hr : r ∈ Ico (0:ℝ) 1) : obj d F n t r ≤ n * F 1 + t / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (hm ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2.le) hn
  have h2 := mul_nonneg hd (neg_nonneg.mpr (rlog_le hr.2))
  have h3 := mul_le_mul_of_nonneg_left hr.2.le ht
  unfold obj; linarith

theorem le_Us {n t r : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (hr : r ∈ Ico (0:ℝ) 1) : obj d F n t r ≤ Us d F n t :=
  le_csSup ⟨n * F 1 + t / 2, by rintro _ ⟨r, hr, rfl⟩; exact obj_le hd hm hn ht hr⟩ ⟨r, hr, rfl⟩

omit hd hm in
theorem Us_le {n t M : ℝ} (h : ∀ r ∈ Ico (0:ℝ) 1, obj d F n t r ≤ M) : Us d F n t ≤ M :=
  csSup_le ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

theorem Us_mono {n : ℝ} (hn : 0 ≤ n) : MonotoneOn (Us d F n) (Ici 0) := fun t ht t' ht' h => Us_le fun r hr => by
  refine le_trans ?_ (le_Us hd hm hn ht' hr)
  have := mul_le_mul_of_nonneg_right h hr.1
  unfold obj; linarith

theorem Us_add {n t s : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (hs : 0 ≤ s) : Us d F n (t + s) ≤ Us d F n t + s / 2 := Us_le fun r hr => by
  have h1 := le_Us hd hm hn ht hr
  have := mul_le_mul_of_nonneg_left hr.2.le hs
  unfold obj at *; linarith

/-- One step of the upper recursion. -/
theorem Us_step (hF : ConvexOn ℝ (Icc 0 1) F) {n t x θ : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Us d F n (t + 2 * sl F (min x θ)) + F x - sl F (min x θ) * x ≤ Us d F (n + 1) t + (F 1 - F θ) := by
  have key : ∀ r ∈ Ico (0:ℝ) 1, F x + sl F (min x θ) * (r - x) ≤ F r + (F 1 - F θ) := fun r hr => by
    rcases le_total x θ with h | h
    · rw [min_eq_left h]
      have := sl_sub hF hm hx.1 (h.trans_lt h1) hr.1 hr.2.le
      have := hm ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1.le
      linarith
    · rw [min_eq_right h]
      have h2 := sl_sub hF hm h0 h1 hr.1 hr.2.le
      have h3 := hm hx ⟨zero_le_one, le_rfl⟩ hx.2
      have h4 := mul_nonneg (sl_nn hm h0 h1) (sub_nonneg.mpr h)
      linarith
  have : Us d F n (t + 2 * sl F (min x θ)) ≤ Us d F (n + 1) t + (F 1 - F θ) - F x + sl F (min x θ) * x := Us_le fun r hr => by
    have h2 := le_Us hd hm (add_nonneg hn zero_le_one) ht hr
    have h3 := key r hr
    unfold obj at *; linarith
  linarith

theorem Us_cut {n t θ M : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t) (h0 : 0 ≤ θ) (h1 : θ < 1) (h : ∀ r ∈ Icc 0 θ, obj d F n t r ≤ M) :
    Us d F n t ≤ M + n * (F 1 - F θ) + t * (1 - θ) / 2 := Us_le fun r hr => by
  have a1 := mul_nonneg hn (sub_nonneg.mpr (hm ⟨h0, h1.le⟩ ⟨zero_le_one, le_rfl⟩ h1.le))
  have a2 := mul_nonneg ht (by linarith : 0 ≤ 1 - θ)
  rcases le_total r θ with h2 | h2
  · linarith [h r ⟨hr.1, h2⟩]
  · have h3 := h θ ⟨h0, le_rfl⟩
    have h4 := mul_le_mul_of_nonneg_left (rlog_anti h0 h2 hr.2) hd
    have h5 := mul_le_mul_of_nonneg_left (hm ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ hr.2.le) hn
    have h6 := mul_le_mul_of_nonneg_left hr.2.le ht
    unfold obj at *; linarith
end

/-- Entropies and overlaps after `n` rows and a side observation of strength `t`, with slope bounds. -/
structure Grow (A q : ℕ → ℝ → ℝ) : Prop where
  mq : ∀ n, Monotone (q n)
  q0 : ∀ n t, 0 ≤ q n t
  q1 : ∀ n t, q n t ≤ 1
  lo : ∀ n t s, 0 ≤ t → 0 ≤ s → A n t + s * q n t / 2 ≤ A n (t + s)
  hi : ∀ n t s, 0 ≤ t → 0 ≤ s → A n (t + s) ≤ A n t + s * q n (t + s) / 2

/-- Error of one row. -/
def er (q : ℕ → ℝ → ℝ) (ε K s w : ℝ) (n : ℕ) (t : ℝ) : ℝ := ε + K * ((q n (t + 1) - q n t) + (q n (t + s) - q n t) + w)

variable {A q : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {d ε K s w B T : ℝ} {N : ℕ}

theorem Grow.mono (G : Grow A q) (n : ℕ) : MonotoneOn (A n) (Ici 0) := fun t ht t' _ h => by
  have h1 := G.lo n t (t' - t) ht (sub_nonneg.mpr h)
  have h2 := mul_nonneg (sub_nonneg.mpr h) (G.q0 n t)
  rw [add_sub_cancel] at h1; linarith

theorem Grow.er_int (G : Grow A q) {τ : ℝ → ℝ} (h : Exn τ) (n : ℕ) : IntervalIntegrable (fun b => er q ε K s w n (τ b)) volume 0 B := by
  have m (c : ℝ) : IntervalIntegrable (fun b => q n (τ b + c)) volume 0 B :=
    Monotone.intervalIntegrable fun a b hab => G.mq n (by linarith [h.mono hab])
  have m0 : IntervalIntegrable (fun b => q n (τ b)) volume 0 B := ((G.mq n).comp h.mono).intervalIntegrable
  exact (_root_.intervalIntegrable_const).add (((((m 1).sub m0).add ((m s).sub m0)).add _root_.intervalIntegrable_const).const_mul K)

theorem Grow.er_avg (G : Grow A q) {τ : ℝ → ℝ} (h : Exn τ) (hK : 0 ≤ K) (hs : 0 ≤ s) (hB : 0 ≤ B) (n : ℕ) :
    ∫ b in (0:ℝ)..B, er q ε K s w n (τ b) ≤ B * ε + K * (1 + s + B * w) := by
  have m (c : ℝ) : IntervalIntegrable (fun b => q n (τ b + c)) volume 0 B :=
    Monotone.intervalIntegrable fun a b hab => G.mq n (by linarith [h.mono hab])
  have m0 : IntervalIntegrable (fun b => q n (τ b)) volume 0 B := ((G.mq n).comp h.mono).intervalIntegrable
  have c0 (c : ℝ) : IntervalIntegrable (fun _ : ℝ => c) volume 0 B := _root_.intervalIntegrable_const
  unfold er
  rw [intervalIntegral.integral_add (c0 ε) ((((m 1).sub m0).add ((m s).sub m0)).add (c0 w) |>.const_mul K), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((m 1).sub m0).add ((m s).sub m0)) (c0 w), intervalIntegral.integral_add ((m 1).sub m0) ((m s).sub m0)]
  have h1 := h.avg (G.mq n) (G.q0 n) (G.q1 n) zero_le_one hB
  have h2 := h.avg (G.mq n) (G.q0 n) (G.q1 n) hs hB
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hK)

section
variable (G : Grow A q) (hF : ConvexOn ℝ (Icc 0 1) F) (hm : MonotoneOn F (Icc 0 1)) (hd : 0 ≤ d) (hK : 0 ≤ K) (hs : 0 ≤ s) (hB : 0 ≤ B)
  (st : ∀ n < N, ∀ t, 0 ≤ t → t ≤ T → |A (n + 1) t - A n t - F (q n t)| ≤ er q ε K s w n t)
include G hF hm hd hK hs hB st

theorem path_up {θ c0 : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (base : ∀ t, 0 ≤ t → t ≤ T → A 0 t ≤ Us d F 0 t + c0) (n : ℕ) (hn : n ≤ N) :
    ∀ τ : ℝ → ℝ, Exn τ → (∀ b ∈ Icc 0 B, 0 ≤ τ b ∧ τ b + 2 * n * sl F θ ≤ T) →
      ∫ b in (0:ℝ)..B, A n (τ b) ≤ (∫ b in (0:ℝ)..B, Us d F n (τ b)) + (B * c0 + n * (B * (F 1 - F θ) + (B * ε + K * (1 + s + B * w)))) := by
  have Λ0 := sl_nn hm h0 h1
  have iA (n : ℕ) {τ : ℝ → ℝ} (h : Exn τ) (h2 : ∀ b ∈ Icc 0 B, 0 ≤ τ b) : IntervalIntegrable (fun b => A n (τ b)) volume 0 B := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hB]
    exact fun a ha b hb hab => G.mono n (h2 a ha) (h2 b hb) (h.mono hab)
  have iU (n : ℕ) {τ : ℝ → ℝ} (h : Exn τ) (h2 : ∀ b ∈ Icc 0 B, 0 ≤ τ b) : IntervalIntegrable (fun b => Us d F n (τ b)) volume 0 B := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hB]
    exact fun a ha b hb hab => Us_mono hd hm n.cast_nonneg (h2 a ha) (h2 b hb) (h.mono hab)
  have c1 (c : ℝ) : IntervalIntegrable (fun _ : ℝ => c) volume 0 B := _root_.intervalIntegrable_const
  induction n with
  | zero =>
    intro τ h h2
    have h3 : ∀ b ∈ Icc 0 B, 0 ≤ τ b := fun b hb => (h2 b hb).1
    have := intervalIntegral.integral_mono_on hB (iA 0 h h3) ((iU 0 h h3).add (c1 c0)) fun b hb => by
      have := base (τ b) (h3 b hb) (by simpa using (h2 b hb).2)
      simpa using this
    rw [intervalIntegral.integral_add (iU 0 h h3) (c1 c0)] at this
    simpa using this
  | succ n ih =>
    intro τ h h2
    have h3 : ∀ b ∈ Icc 0 B, 0 ≤ τ b := fun b hb => (h2 b hb).1
    set g : ℝ → ℝ := fun b => sl F (min (q n (τ b)) θ) with hg
    have gm : Monotone g := fun a b hab =>
      sl_mono hF hm (le_min (G.q0 n _) h0) (min_le_min_right θ (G.mq n (h.mono hab))) ((min_le_right _ _).trans_lt h1)
    have g0 (b : ℝ) : 0 ≤ g b := sl_nn hm (le_min (G.q0 n _) h0) ((min_le_right _ _).trans_lt h1)
    have g1 (b : ℝ) : g b ≤ sl F θ := sl_mono hF hm (le_min (G.q0 n _) h0) (min_le_right _ _) h1
    set τ' : ℝ → ℝ := fun b => τ b + 2 * g b with hτ
    have h' : Exn τ' := fun b s hs => by
      have := h b s hs
      have := gm (by linarith : b ≤ b + s)
      simp only [hτ]; linarith
    have h2' : ∀ b ∈ Icc 0 B, 0 ≤ τ' b ∧ τ' b + 2 * n * sl F θ ≤ T := fun b hb => by
      have := h2 b hb
      have a := g0 b
      have c := g1 b
      push_cast at this
      simp only [hτ]
      constructor <;> linarith
    have h3' : ∀ b ∈ Icc 0 B, 0 ≤ τ' b := fun b hb => (h2' b hb).1
    have ih' := ih (by omega) τ' h' h2'
    have pt : ∀ b ∈ Icc 0 B, A (n + 1) (τ b) ≤ (A n (τ' b) - Us d F n (τ' b)) + Us d F (n + 1 : ℕ) (τ b) + (F 1 - F θ) + er q ε K s w n (τ b) := fun b hb => by
      have a0 : τ b ≤ T := by
        have := (h2 b hb).2
        have : (0:ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * sl F θ := by positivity
        linarith
      have a1 := (abs_le.mp (st n (by omega) (τ b) (h3 b hb) a0)).2
      have a2 := G.lo n (τ b) (2 * g b) (h3 b hb) (by linarith [g0 b])
      have a3 := Us_step hd hm hF n.cast_nonneg (h3 b hb) ⟨G.q0 n (τ b), G.q1 n (τ b)⟩ h0 h1
      push_cast
      simp only [hτ, hg] at *
      linarith
    have i1 := (iA n h' h3').sub (iU n h' h3')
    have i2 := i1.add (iU (n + 1) h h3)
    have i3 := i2.add (c1 (F 1 - F θ))
    have := intervalIntegral.integral_mono_on hB (iA (n + 1) h h3) (i3.add (G.er_int h n)) pt
    rw [intervalIntegral.integral_add i3 (G.er_int h n), intervalIntegral.integral_add i2 (c1 _), intervalIntegral.integral_add i1 (iU (n + 1) h h3),
      intervalIntegral.integral_sub (iA n h' h3') (iU n h' h3')] at this
    have e := G.er_avg (ε := ε) (w := w) h hK hs hB n
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    push_cast at *
    linarith

theorem path_lo {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (base : ∀ t, 0 ≤ t → t ≤ T → obj d F 0 t r ≤ A 0 t) (n : ℕ) (hn : n ≤ N) :
    ∀ τ : ℝ → ℝ, Exn τ → (∀ b ∈ Icc 0 B, 0 ≤ τ b ∧ τ b + 2 * n * sl F r ≤ T) →
      ∫ b in (0:ℝ)..B, obj d F n (τ b) r ≤ (∫ b in (0:ℝ)..B, A n (τ b)) + n * (B * ε + K * (1 + s + B * w) + 2 * sl F r ^ 2) := by
  set g := sl F r with hg
  have g0 : 0 ≤ g := sl_nn hm h0 h1
  have iA (n : ℕ) {τ : ℝ → ℝ} (h : Exn τ) (h2 : ∀ b ∈ Icc 0 B, 0 ≤ τ b) : IntervalIntegrable (fun b => A n (τ b)) volume 0 B := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hB]
    exact fun a ha b hb hab => G.mono n (h2 a ha) (h2 b hb) (h.mono hab)
  have iO (n : ℕ) {τ : ℝ → ℝ} (h : Exn τ) : IntervalIntegrable (fun b => obj d F n (τ b) r) volume 0 B := by
    refine Monotone.intervalIntegrable fun a b hab => ?_
    have := mul_le_mul_of_nonneg_right (h.mono hab) h0
    unfold obj; linarith
  induction n with
  | zero =>
    intro τ h h2
    have h3 : ∀ b ∈ Icc 0 B, 0 ≤ τ b := fun b hb => (h2 b hb).1
    have := intervalIntegral.integral_mono_on hB (iO 0 h) (iA 0 h h3) fun b hb => by
      have := base (τ b) (h3 b hb) (by simpa using (h2 b hb).2)
      simpa using this
    simpa using this
  | succ n ih =>
    intro τ h h2
    have h3 : ∀ b ∈ Icc 0 B, 0 ≤ τ b := fun b hb => (h2 b hb).1
    set τ' : ℝ → ℝ := fun b => τ b + 2 * g with hτ
    have h' : Exn τ' := fun b s hs => by
      have := h b s hs
      simp only [hτ]; linarith
    have h2' : ∀ b ∈ Icc 0 B, 0 ≤ τ' b ∧ τ' b + 2 * n * g ≤ T := fun b hb => by
      have := h2 b hb
      push_cast at this
      simp only [hτ]
      constructor <;> linarith
    have h3' : ∀ b ∈ Icc 0 B, 0 ≤ τ' b := fun b hb => (h2' b hb).1
    have ih' := ih (by omega) τ' h' h2'
    have pt : ∀ b ∈ Icc 0 B, obj d F (n + 1 : ℕ) (τ b) r ≤ (obj d F n (τ' b) r - A n (τ' b)) + A (n + 1) (τ b) + er q ε K s w n (τ b) +
        g * (q n (τ b + 2 * g) - q n (τ b)) := fun b hb => by
      have a0 : τ b ≤ T := by
        have := (h2 b hb).2
        have : (0:ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * g := by positivity
        linarith
      have a1 := (abs_le.mp (st n (by omega) (τ b) (h3 b hb) a0)).1
      have a2 := G.hi n (τ b) (2 * g) (h3 b hb) (by linarith)
      have a3 := sl_sub hF hm h0 h1 (G.q0 n (τ b)) (G.q1 n (τ b))
      rw [← hg] at a3
      simp only [hτ, obj] at *
      push_cast
      linarith
    have m (c : ℝ) : IntervalIntegrable (fun b => q n (τ b + c)) volume 0 B :=
      Monotone.intervalIntegrable fun a b hab => G.mq n (by linarith [h.mono hab])
    have m0 : IntervalIntegrable (fun b => q n (τ b)) volume 0 B := ((G.mq n).comp h.mono).intervalIntegrable
    have i1 := (iO n h').sub (iA n h' h3')
    have i2 := i1.add (iA (n + 1) h h3)
    have i3 := i2.add (G.er_int (ε := ε) (K := K) (s := s) (w := w) h n)
    have i4 := ((m (2 * g)).sub m0).const_mul g
    have := intervalIntegral.integral_mono_on hB (iO (n + 1) h) (i3.add i4) pt
    rw [intervalIntegral.integral_add i3 i4, intervalIntegral.integral_add i2 (G.er_int h n), intervalIntegral.integral_add i1 (iA (n + 1) h h3),
      intervalIntegral.integral_sub (iO n h') (iA n h' h3'), intervalIntegral.integral_const_mul] at this
    have e := G.er_avg (ε := ε) (w := w) h hK hs hB n
    have e2 := mul_le_mul_of_nonneg_left (h.avg (G.mq n) (G.q0 n) (G.q1 n) (by linarith : 0 ≤ 2 * g) hB) g0
    push_cast at *
    linarith
end

section
variable (G : Grow A q) (hF : ConvexOn ℝ (Icc 0 1) F) (hm : MonotoneOn F (Icc 0 1)) (hd : 0 ≤ d) (hK : 0 ≤ K) (hs : 0 ≤ s) (hB : 0 < B)
  (st : ∀ n < N, ∀ t, 0 ≤ t → t ≤ T → |A (n + 1) t - A n t - F (q n t)| ≤ er q ε K s w n t)
include G hF hm hd hK hs hB st

/-- **The path argument.** Upper and lower bounds for the entropy after `N` rows. -/
theorem path {θ c0 t0 : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (base : ∀ t, 0 ≤ t → t ≤ T → A 0 t ≤ Us d F 0 t + c0)
    (base' : ∀ r ∈ Icc 0 θ, ∀ t, 0 ≤ t → t ≤ T → obj d F 0 t r ≤ A 0 t) (ht : 0 ≤ t0) (hT : t0 + B + 2 * N * sl F θ ≤ T) :
    A N t0 ≤ Us d F N t0 + (B / 2 + c0 + N * (F 1 - F θ + ε + K * ((1 + s) / B + w))) ∧
    Us d F N t0 ≤ A N t0 + (B / 2 + N * (F 1 - F θ + ε + K * ((1 + s) / B + w) + 2 * sl F θ ^ 2 / B) + t0 * (1 - θ) / 2) := by
  have Λ0 := sl_nn hm h0 h1
  have h : Exn fun b => t0 + b := fun b s _ => by simp only; linarith
  have h3 : ∀ b ∈ Icc 0 B, 0 ≤ t0 + b := fun b hb => add_nonneg ht hb.1
  have iA : IntervalIntegrable (fun b => A N (t0 + b)) volume 0 B := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hB.le]
    exact fun a ha b hb hab => G.mono N (h3 a ha) (h3 b hb) (h.mono hab)
  have iU : IntervalIntegrable (fun b => Us d F N (t0 + b)) volume 0 B := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hB.le]
    exact fun a ha b hb hab => Us_mono hd hm N.cast_nonneg (h3 a ha) (h3 b hb) (h.mono hab)
  have c1 (c : ℝ) : IntervalIntegrable (fun _ : ℝ => c) volume 0 B := _root_.intervalIntegrable_const
  have eB : B * (N * (F 1 - F θ + ε + K * ((1 + s) / B + w))) = N * (B * (F 1 - F θ) + (B * ε + K * (1 + s + B * w))) := by field_simp; ring
  constructor
  · have a1 := path_up G hF hm hd hK hs hB.le st h0 h1 base N le_rfl _ h fun b hb => ⟨h3 b hb, by linarith [hb.2]⟩
    have a2 := intervalIntegral.integral_mono_on hB.le (c1 (A N t0)) iA fun b hb => G.mono N ht (h3 b hb) (by linarith [hb.1])
    have a3 := intervalIntegral.integral_mono_on hB.le iU (c1 (Us d F N t0 + B / 2)) fun b hb => by
      have := Us_add hd hm N.cast_nonneg ht hb.1 (n := N)
      linarith [hb.2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at a2 a3
    refine le_of_mul_le_mul_left ?_ hB
    linarith
  · refine (Us_cut hd hm N.cast_nonneg ht h0 h1 (M := A N t0 + (B / 2 + N * (ε + K * ((1 + s) / B + w) + 2 * sl F θ ^ 2 / B))) fun r hr => ?_).trans
      (le_of_eq (by ring))
    have r1 := hr.2.trans_lt h1
    have g0 := sl_nn hm hr.1 r1
    have g1 := sl_mono hF hm hr.1 hr.2 h1
    have g2 : (N:ℝ) * sl F r ≤ N * sl F θ := mul_le_mul_of_nonneg_left g1 N.cast_nonneg
    have a1 := path_lo G hF hm hd hK hs hB.le st hr.1 r1 (base' r hr) N le_rfl _ h fun b hb => ⟨h3 b hb, by linarith [hb.2]⟩
    have iO : IntervalIntegrable (fun b => obj d F N (t0 + b) r) volume 0 B := by
      refine Monotone.intervalIntegrable fun a b hab => ?_
      have := mul_le_mul_of_nonneg_right hab hr.1
      unfold obj; linarith
    have a2 := intervalIntegral.integral_mono_on hB.le (c1 (obj d F N t0 r)) iO fun b hb => by
      have := mul_nonneg hb.1 hr.1
      unfold obj; linarith
    have a3 := intervalIntegral.integral_mono_on hB.le iA (c1 (A N t0 + B / 2)) fun b hb => by
      have := G.hi N t0 b ht hb.1
      have := mul_le_mul_of_nonneg_left (G.q1 N (t0 + b)) hb.1
      linarith [hb.2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at a2 a3
    have g3 : (N:ℝ) * (2 * sl F r ^ 2) ≤ N * (2 * sl F θ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g0 g1 2) (by norm_num)) N.cast_nonneg
    refine le_of_mul_le_mul_left ?_ hB
    have eB' : B * (A N t0 + (B / 2 + N * (ε + K * ((1 + s) / B + w) + 2 * sl F θ ^ 2 / B))) =
        B * (A N t0 + B / 2) + N * (B * ε + K * (1 + s + B * w) + 2 * sl F θ ^ 2) := by field_simp; ring
    rw [eB']
    linarith
end

end Full
