import Full.Chain
/-! The Gaussian side observation and the data rows as experiments. -/
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Full
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E}

theorem dirac_sph {v : E} (hv : ‖v‖ = 1) : Sph (Measure.dirac v) :=
  ⟨inferInstance, by rw [ae_dirac_eq]; exact hv⟩

theorem Zs_dirac (v : E) (t : ℝ) (w : E) : Zs (Measure.dirac v) t w = Real.exp (en t w v) := by
  rw [Zs, integral_dirac]

/-- The side observation `√t g + t v`, written with noise as null law. -/
def sd (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : NNReal) : Ex E where
  Ω := E
  ms := inferInstance
  P := stdGaussian E
  L := fun g v => Real.exp (en t (√t • g) v)
  J := t / 2
  prob := inferInstance
  meas := by unfold Function.uncurry; fun_prop
  nn := fun _ _ => (Real.exp_pos _).le
  one := fun v hv => by
    have := (dirac_sph hv).ball.Zs_one t.2
    simp only [Zs_dirac] at this
    exact this
  ent := fun v hv => by
    have := (dirac_sph hv).ball.kl_int t
    simp only [Zs_dirac] at this
    exact this
  le := fun v hv => by
    have h1 := (dirac_sph hv).ball.As_le (NNReal.coe_nonneg t)
    have h2 := (dirac_sph hv).ball.qs_le (NNReal.coe_nonneg t)
    simp only [As, Zs_dirac] at h1
    refine h1.trans ?_
    have := mul_le_of_le_one_right (NNReal.coe_nonneg t) h2
    linarith

theorem sd_inf (t : NNReal) (ρ : Measure E) : (sd E t).inf ρ = As ρ t := rfl

theorem sd_ev (t : NNReal) (ρ : Measure E) (g : E) : (sd E t).ev ρ g = Zs ρ t (√t • g) := rfl

theorem sd_po (t : NNReal) (hρ : Sph ρ) (g : E) : (sd E t).po ρ g = Full.tl ρ t (√t • g) := by
  have h : 0 < (sd E t).ev ρ g := hρ.ball.Zs_pos _ _
  rw [Ex.po_pos _ h, Full.tl, Measure.tilted]
  congr 1
  funext v
  rw [div_eq_inv_mul]; rfl

theorem sd_av (t : NNReal) (hρ : Sph ρ) (G : Measure E → ℝ) :
    (sd E t).av G ρ = ∫ g, Zs ρ t (√t • g) * G (Full.tl ρ t (√t • g)) ∂(stdGaussian E) := by
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [sd_po t hρ g]; rfl

theorem sd_qs (t : NNReal) (hρ : Sph ρ) : (sd E t).av (fun σ => ‖mn σ‖ ^ 2) ρ = qs ρ t := sd_av t hρ _

/-- Admissible likelihood of a row given the inner product with the direction. -/
structure Chan {S : Type} [MeasurableSpace S] (π : Measure S) (h : S → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure π
  meas : Measurable (Function.uncurry h)
  nn : ∀ m x, 0 ≤ h m x
  one : ∫ p, h p.1 p.2 ∂(π.prod (gaussianReal 0 1)) = 1
  ent : Integrable (fun p : S × ℝ => klFun (h p.1 p.2)) (π.prod (gaussianReal 0 1))

theorem inner_law {v : E} (hv : ‖v‖ = 1) : (stdGaussian E).map (fun x => ⟪x, v⟫) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext s
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := charFun_stdGaussian (E := E) (s • v)
  rw [charFun_apply] at h
  have e (x : E) : ⟪⟪x, v⟫, s⟫ = ⟪x, s • v⟫ := by rw [real_inner_smul_right]; simp
  simp_rw [e]
  rw [h, norm_smul, hv]
  congr 1
  simp only [Real.norm_eq_abs, mul_one, ← Complex.ofReal_pow, sq_abs]
  push_cast; simp; ring

variable {S : Type} [MeasurableSpace S] {π : Measure S} {h : S → ℝ → ℝ}

theorem row_law [IsProbabilityMeasure π] {v : E} (hv : ‖v‖ = 1) :
    (π.prod (stdGaussian E)).map (fun y => (y.1, ⟪y.2, v⟫)) = π.prod (gaussianReal 0 1) := by
  rw [← inner_law hv]
  have h := Measure.map_prod_map π (stdGaussian E) measurable_id (by fun_prop : Measurable fun x : E => ⟪x, v⟫)
  rw [Measure.map_id] at h
  exact h.symm

/-- One row of the data. -/
def rw1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : Chan π h) : Ex E where
  Ω := S × E
  ms := inferInstance
  P := π.prod (stdGaussian E)
  L := fun y v => h y.1 ⟪y.2, v⟫
  J := ∫ p, klFun (h p.1 p.2) ∂(π.prod (gaussianReal 0 1))
  prob := have := c.prob; inferInstance
  meas := c.meas.comp (by fun_prop : Measurable fun p : (S × E) × E => (p.1.1, ⟪p.1.2, p.2⟫))
  nn := fun y v => c.nn _ _
  one := fun v hv => by
    have := c.prob
    rw [← c.one, ← row_law hv, integral_map (by fun_prop) (c.meas.aestronglyMeasurable (f := fun p : S × ℝ => h p.1 p.2))]
  ent := fun v hv => by
    have := c.prob
    have h1 := c.ent
    rw [← row_law hv] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).1 h1
  le := fun v hv => by
    have := c.prob
    have h1 : Measurable fun p : S × ℝ => klFun (h p.1 p.2) := measurable_klFun.comp c.meas
    rw [← row_law hv, integral_map (by fun_prop) h1.aestronglyMeasurable]

/-- The trivial experiment. -/
def un (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] : Ex E where
  Ω := Unit
  ms := inferInstance
  P := Measure.dirac ()
  L := fun _ _ => 1
  J := 0
  prob := inferInstance
  meas := measurable_const
  nn := fun _ _ => zero_le_one
  one := fun v hv => by simp
  ent := fun v hv => by simp
  le := fun v hv => by simp [klFun_one]

theorem un_ev (hρ : Sph ρ) (u : (un E).Ω) : (un E).ev ρ u = 1 := by
  have := hρ.prob
  change ∫ _, (1:ℝ) ∂ρ = 1; simp

theorem un_inf (hρ : Sph ρ) : (un E).inf ρ = 0 := by
  unfold Ex.inf; simp_rw [un_ev hρ]; simp [klFun_one]

theorem un_po (hρ : Sph ρ) (u : (un E).Ω) : (un E).po ρ u = ρ := by
  rw [Ex.po_pos _ (by rw [un_ev hρ]; exact one_pos), un_ev hρ]
  change ρ.withDensity (fun _ => ENNReal.ofReal (1⁻¹ * 1)) = ρ
  simp

theorem un_av (hρ : Sph ρ) (G : Measure E → ℝ) : (un E).av G ρ = G ρ := by
  unfold Ex.av; simp_rw [un_ev hρ, un_po hρ]; simp

/-- Repeated independent experiments. -/
def Ex.pw (e : Ex E) : ℕ → Ex E
  | 0 => un E
  | n + 1 => e.mul (Ex.pw e n)

end Full
