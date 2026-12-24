# From the paper to Lean

Use the sections and equations of *Optimal Generalization at a Prescribed Training Margin* (standalone main.tex SHA-256 `37fe235de100fd66e60e2383f9d14ca6c003cc3277345169196ed6b19fd1cd75`). Names below have prefix `TrainingMargin.`, except those starting with `Full.`. The [Lean requests](checks/Statements.lean) and [exact output](logs/statements.log) cover every public definition, structure and named theorem of the `Margin` modules, and the definitions and the main theorems of the modules in [lean/Full](lean/Full). See [direct axiom reports](logs/lean.log) and [full module inspection](logs/inspection.log). No mathematical implication depends on numerical output.

## Proposition 8

[Full.proposition8](lean/Full/Prop8.lean) is the full statement, with no assumption beyond those of the paper. [Full.Margin](lean/Full/Model.lean) is the model: finitely many marks of positive probability and a density h_j for each mark with finite entropy. `Full.rowLaw` is the law of (M, Gv + P_v^⊥ Z), `Full.obsLaw` the law of n rows and the side observation √s V + g with V = √d v and v uniform on the unit sphere of ℝ^d, `Full.nullLaw` the law with independent marks and pure noise. The theorem gives the attained maximum, the limit of the relative entropy divided by n when n → ∞ and d/n → u² > 0 for each fixed s ≥ 0, and the same limit in probability for the log likelihood ratio divided by n under the observed law. It also identifies Ψ(q) with the relative entropy of (M, √q G + √(1−q) N).

The Lean proof reaches the limit by a different route than §8. Rows are added one at a time. For densities that are bounded, bounded below and Lipschitz, the entropy of the next row is Ψ at the current mean overlap up to a small error, since the overlap concentrates at most side strengths ([Step](lean/Full/Step.lean)). The growth of the entropy in n and in the side strength then determines it ([Path](lean/Full/Path.lean), [Ent](lean/Full/Ent.lean)). General densities follow by approximation, one row at a time ([Smooth](lean/Full/Smooth.lean), [Entropy](lean/Full/Entropy.lean)). The bound `Full.entropy` is uniform in the number of rows and the side strength. For the log likelihood, the likelihood of a nearby bounded density has bounded differences in the rows and is close in mean to the actual one ([LogLik](lean/Full/LogLik.lean), [LogLim](lean/Full/LogLim.lean)).

## Theorem 1

[Full.theorem1](lean/Full/Theorem1.lean) is the full statement, with no assumption beyond those of the paper: finitely many marks of positive probability, densities of finite entropy, n → ∞, d/n → u² > 0 and a unique maximizer p of (2). It covers p > 0 and p = 0.

| Object in the paper | Lean definition |
|---|---|
| direction, marks and rows of (1) | `Full.smp`, the joint law of v and the pairs (M_i, G_i v + P_v^⊥ Z_i) |
| posterior law of v | `Full.post`, the uniform law reweighted by ∏ h_{M_i}(⟨X_i, v⟩). [Full.post_cond](lean/Full/Theorem1.lean) proves that it is the conditional law of v given the data. |
| fitted axis e | `Full.fitAxis`, the normalized posterior mean, or in the symmetric case (`Full.Symm`) the normalized projection of an independent Gaussian vector on the top eigenspace of A, which is uniform on its unit sphere |
| orientation of the truth | `Full.orient` |
| (M, ζ, F) of (3) | `Full.trip`, with the conditional mean E[G given M, B] of Mathlib (`Full.zet`) |
| reference matrix (4) | `Full.refRow`, `Full.refLaw` |
| ‖X − X₀‖_F/√n + ‖e − e₀‖ + #{M_i ≠ M_i⁰}/n of (5) | `Full.gap`, and `Full.gap0` for p = 0 |

The conclusions are one sequence of couplings along which this distance tends to 0 in probability, ‖A − p e eᵀ‖_F → 0 in probability, and (6) for every sequence of unit vectors computed from the data, the axis and independent randomness.

The Lean proof takes a different route from §§9 to 12. It uses no nets and no volume counts.

1. **Smooth channels with a weak side observation.** The densities are bounded, bounded below and twice differentiable (`Full.Smo`), and the side observation has a small strength s > 0. Rows are added one at a time to get the overlap of two posterior draws ([Full.ov_lim](lean/Full/Emp3.lean)), averages over the rows of functions of the mark and the fitted value ([Full.Smo.ma_lim](lean/Full/Emp3.lean)) and the equation of the posterior mean ([Full.Smo.tan_lim](lean/Full/Tan5.lean)).
2. **Determinant.** [Full.val](lean/Full/Val5.lean) bounds the mean of ½ log det(A² + c²) for A = (u² + E s) I − (1/n) Σ s_i/(1 + s_i) x_i x_iᵀ. The first and second order conditions at p are [Full.Smo.order](lean/Full/Sec2.lean).
3. **Coupling.** The data, together with a short Gaussian vector around the posterior mean, are compared with an explicit image of the reference law. Their relative entropy is o(n) ([Full.Smo.g2_z](lean/Full/Ref4.lean)), and one use of a Gaussian transport inequality ([Full.tc_g1](lean/Full/Base.lean), [Full.TC.ind](lean/Full/Ind.lean)) gives the coupling ([Full.Smo.sm_cpl](lean/Full/Fin7.lean)).
4. **General channels.** The maximizer is stable under approximation of the channel ([Stab](lean/Full/Stab.lean), [Apx6](lean/Full/Apx6.lean)). The data of two channels are compared on a common sample with marked rows, and the posterior mean of the common part is close to both ([Flag](lean/Full/Flag.lean), [Axs2](lean/Full/Axs2.lean)). This gives the coupling for every channel of finite entropy, still with a weak side observation ([Full.gen_cpl](lean/Full/Gen3.lean)). The case p = 0 is [Full.zero_cpl](lean/Full/Zer.lean).
5. **Removing the side observation.** The predictive law of a further row hardly changes ([Tvr](lean/Full/Tvr.lean), [Trg](lean/Full/Trg.lean)). Fixed test functions of that row determine the overlap of two posterior draws, up to its sign in the symmetric case ([Full.ov_zero, Full.ov_abs](lean/Full/Ovz.lean)). The axis and the second moment then follow ([Full.ga_lim](lean/Full/Axl.lean), [Full.rep_pos](lean/Full/Rep.lean), [Full.rep_zero](lean/Full/Rep0.lean)).

The following modules check single steps of the written proof in §§8 to 12. `Full.theorem1` does not use them.

| Paper | Lean result | Interface and step of the written proof |
|---|---|---|
| §2, (2) | [Information.falling, ordered, exceptional](lean/MarginRatio.lean) | For any real function Ψ, at aspect parameter r = u², compare any two attained maximizers of Ψ(q) + r(q + log(1−q))/2 on [0,1). Their order gives disjoint open intervals at ties and hence countability. Attainment uses continuity and boundedness of Ψ from §8. |
| (3), (33) | [Information.stationary, lower_flow](lean/MarginRatio.lean) | At 0 < p < 1, the derivative equation a/(2p) + r(1−1/(1−p))/2 = 0 implies a = rp²/(1−p). The lower interpolation bound holds for S ≥ 0 and q < 1 by log x ≤ x−1. The channel derivative and the interpolation paths are written. |
| §8.1 | [Entropy.support, predictive, negative, tail](lean/MarginEntropy.lean) | For integrable nonnegative likelihood X with integrable X log⁺ X, the predictive bound is Jensen for the posterior at one null input. On the restriction to A = {V > 2K}, use U = X log⁺ X, V = r log⁺ r, r = posterior mean of X. The integral comparison on A follows by conditioning. The lemma bounds the V tail by twice the integrated excess of U over K. For 0 < x ≤ exp(−K), K ≥ 1, the opposite tail costs at most K exp(−K). The common null law, Doob increments and uniform limits are justified in the paper. |
| §9, (6) | [Axis.orient, axis_abs, off, orth, shrink, split_error, prediction](lean/MarginAxis.lean) | Fix the observations and external randomness. Take μ to be the posterior, a = √p and U = V or the pointwise sign-adjustment of V. If the mean squared axial error is ≤ ε and the second moment on e-perpendicular vectors r is ≤ δ‖r‖², the selected unit vector has mean squared error ≤ 2ε + 2δ. Integrability follows from unit norms. The second bound uses δ = ‖A−peeᵀ‖F. The side observation and its removal prove the inputs in writing. The conclusion applies to each data-only procedure. |
| §§11–12, (43), (48)–(49) | [Transfer.curvature, cancellation](lean/MarginTransfer.lean) | For t = f_b and 1+βt > 0, the reciprocal identity handles the Jacobian of the score transformation. With β = (1−p)/p, m = E[BF], L = E log(1+β f_b) and a as above, the cost terms cancel exactly. The signed spectral limit, clipped determinant concentration, volume and likelihood comparison are written. |

## Theorem 2

[Full.theorem2](lean/Full/Theorem2.lean) is the full statement, with no assumption beyond those of the paper. The observations are the labelled pairs themselves.

| Object in the paper | Lean definition |
|---|---|
| assumptions on h | `Full.Cls`: a nonconstant nondecreasing density with finite entropy, E G² ≥ 1 and ess inf G ≤ 0 |
| unique maximizer p | `Full.Pmax` |
| pair (U, Y) and sample | `Full.obv`, `Full.smd` for a fixed direction v, with v uniform on the sphere (`Full.sphU`) for the average |
| meeting the margin κ | `Full.Mgn`, a unit vector w with Y_i⟨U_i, w⟩ ≥ κ for all i |
| probability of error on a fresh pair | `Full.terr` |
| 𝓡(c) of (7) | `Full.risk`. [Full.test_error](lean/Full/Theorem2.lean) proves that `terr` equals 𝓡(⟨w, v⟩), the formula with Φ, continuity up to the endpoints and strict decrease in c. |
| D_κ(t) of (9), κ_*, t_κ | `Full.Dk`, `Full.kmax`, `Full.tst` |
| sharp error 𝓡(√p l(t_κ)) | `Full.bopt` |
| equivariant procedures | `Full.Eqr`, equivariance in law for randomized rules |
| largest normalized margin | `Full.mrg` |

The theorem gives p > 0, finiteness of κ_*, the lower bound for every measurable rule with independent randomness under the uniform prior and at each fixed direction for equivariant rules, equivariant rules that attain the sharp error at each fixed direction with strict margins, infeasibility above κ_*, no weak separator when inf_t D_0(t) > u², and convergence of the largest margin to κ_* when κ_* > 0. Three further results in the same file cover the claims around the theorem. [Full.unrestricted](lean/Full/Theorem2.lean) shows that 𝓡(√p) is the optimum without a margin constraint. [Full.margin_cost](lean/Full/Theorem2.lean) gives the strict cost of margins and the free zero margin when P(G < 0) = 0. [Full.scalar_geometry](lean/Full/Theorem2.lean) shows that t_κ is finite for κ > 0, attained and strictly decreasing.

The examples of §3 satisfy the assumptions. [Full.Link.cls and Full.Link.law](lean/Full/Exs2.lean) treat every nonconstant nondecreasing link with ℓ(−g) = 1 − ℓ(g) off zero and identify the model with standard Gaussian features and P(Y = 1 given U) = ℓ(⟨U, v⟩). [Exs1](lean/Full/Exs1.lean) checks the logistic, probit and flipped threshold links, and [Exs3](lean/Full/Exs3.lean) the two Gaussian classes. [Full.unique_ratio](lean/Full/Exs2.lean) shows that p is unique for all but countably many u². Uniqueness at every ratio for the named families is part of [Full.fast_examples](lean/Full/Theorem7.lean), see Theorem 7.

The Lean proof follows the paper with some changes. Gordon's inequality is proved by interpolation for finite families ([Gor1 to Gor4](lean/Full/Gor4.lean)). The bounds for the reference matrix are [Full.Sc.excl](lean/Full/Ra4.lean) and [Full.Sc.slack](lean/Full/Rb3.lean), and [Full.Mx.no_dir and Full.Mx.some_dir](lean/Full/Tr3.lean) transfer them to the sample by the coupling of Theorem 1. The attaining rule is the direction of the center of mass of the vectors w in the open unit ball with ⟨X_i, w⟩ > κ for all i and ⟨w, e⟩ > c. It is measurable and equivariant without a choice of a solution ([Full.kbar_ok](lean/Full/Fs1.lean)). It needs no algorithm. The fast rule is in Theorem 7.

## Theorem 3

[Full.theorem3](lean/Full/Theorem3.lean) is the full statement for κ_* > 0. `Full.nuf` is the law of (ζ, F), `Full.Rtt` is R(t) and `Full.cwr` is the normalized projection of the fitted direction e onto the cone of vectors with margin κ. The theorem gives

* the unique t★ with D_{κ_*}(t★) = u² and the strict sign of the root condition there,
* the limit R(t★) of the test error for every classifier whose margin is within o_p(1) of the largest one, also when it depends on the true direction,
* positive derivatives ∂_κD and ∂_ttD, R′(t★) < 0 and the square root expansion of the sharp error just below κ_*,
* that the normalized projection has margin κ and attains the sharp error at every fixed direction, and that every rule that attains it is o_p(1) away from the projection.

[Full.near_maximal](lean/Full/Theorem3.lean) is a uniform version of the second item, [Full.cost_smooth](lean/Full/Theorem3.lean) contains the derivatives of D, and [Full.cone_projection](lean/Full/Theorem3.lean) the properties of the projection for every sample.

## Corollary 4

[Full.corollary4](lean/Full/Corollary4.lean) gives the strict gap below √p and c_or(κ) when P(G < κ) > 0, equality with the oracle at κ_* > 0, and the alignment of all classifiers with margin near the largest one. [Full.oracle_alignment](lean/Full/Corollary4.lean) is (19): the maximum c_or(κ) (`Full.cor`) exists and is the limit of the largest alignment of a classifier that may use the true direction. [Full.learning_penalty](lean/Full/Corollary4.lean) is (20), the cost of learning the direction as a maximum over one multiplier.

## Section 4.2 and Corollary 5

[Full.normal_integral](lean/Full/NormalIntegral.lean) is the optimal curve for two Gaussian classes with (21): the unique maximum of κ_x (`Full.kx`), the largest margin, the parametrization of 0 ≤ κ < κ_* by the increasing branch, and the error at each point and at maximum margin. [Full.gaussian_classes](lean/Full/NormalIntegral.lean) identifies the model, its overlap p, the law of (ζ, F) and the fitted direction, which is the normalized sum of the signed rows. [Full.normal_functions](lean/Full/NormalIntegral.lean) has the formulas and derivatives of K, V and κ_x.

[Full.corollary5](lean/Full/Corollary5.lean) is the full statement for μ → ∞ with u fixed. `Full.kgs`, `Full.Rfree` and `Full.Rmar` are κ_*, the error without a margin requirement and the sharp error at margin κ. It gives the size of κ_*, the logarithm of the error ratio at maximum margin, the ratio on the scale b√(log m₀) for b ≥ √2 with the change at b = 2, the limit on the finer scale with a shift s, and the case κ = 0. The limits in μ are taken after the proportional limit, as in the paper.

## Steps of the written proofs of Theorems 2 and 3

These modules check single steps of the written proofs. The complete proofs of both theorems above use some of these lemmas (`MarginDual`, `MarginSlack`, `MarginCone` and `MarginDiameter`).

* **Scalar problem (9)–(10), (18).** [Cost.Allowed, necessary, boundary, clipped, root, root_gap](lean/MarginCost.lean) take H = bκ(t)−N′ and square-integrable F,H on an arbitrary measure. With F nonnegative, feasibility implies ∫ FH ≤ 0. If F > 0 almost everywhere, equality forces D = H almost everywhere. Given λ satisfying ∫ F max(H,λF) = 0, the clipped function is feasible. The cost gap dominates its squared L² distance to any feasible D. [Cost.dualValue, lower, attained](lean/MarginDual.lean) prove the lower bound for every multiplier and the maximum formula at such a root. Integrability, independence, root existence and uniqueness, strict monotonicity, coercivity and separation (13) use the scalar experiment in writing.
* **Robust feasibility (14)–(16).** [Correction.near_parallel, two_cases, transfer](lean/MarginSlack.lean) use unit nonnegative dual y and the nonnegative unit direction f/‖f‖. Nonnegative inner product controls distance to f by √2 times the projected norm. For the normalized auxiliary minimum take a = u−√D > 0, k a positive lower bound at f, L a Lipschitz bound, ε the far-case error and r a small radius. If 2Lr ≤ k/2 and ε ≤ ar/2, the bound is min(ar/2,k/2). [Correction.Slack](lean/MarginCorrection.lean) is support over the whole unit ball, homogeneous in nonnegative y. Operator and right-side perturbations subtract at most their norm sum from slack. Gordon comparison, the law of large numbers, concentration, uniform exclusions and the ball-to-unit construction are written.
* **The cone.** [cone, feasible, unit, Projection and their lemmas](lean/MarginCone.lean) use signed rows with no factor of √n. For κ ≥ 0 the cone is closed and convex in a real Hilbert space. The projection exists in a complete space. Any positive feasible objective makes it nonzero. Normalization is feasible and maximizes the objective. Its gap dominates half the projection norm times the squared distance. [Projection.unique, Projection.approach](lean/MarginDiameter.lean) give uniqueness and a deterministic sequential limit at a positive lower bound. The convergence-in-probability application in changing dimension uses the pointwise gap directly.
* **Maximum margin.** [sum_nonzero, maximum_diameter](lean/MarginDiameter.lean) show that any two feasible unit vectors at κ > 0 on a nonempty set satisfy C²‖w−v‖² ≤ 4(C²−κ²) when C bounds all achievable margins. This holds even for choices depending on the truth. [Endpoint.displacement, risk](lean/MarginEndpoint.lean) take ε > 0, h = tκ−t★ > 0, A = ∂κD, B = ∂ttD > 0. With (Bh²/2−Aε)/(ε+h²) → 0 and the error gain divided by h tending to |R′|, the gain divided by √ε tends to |R′|√(2A/B). The paper proves differentiability, positivity, exclusion of the weighted-mean boundary and the expansion. Dimension tends to infinity first.

## Theorem 6

[Full.theorem6](lean/Full/Theorem6.lean) gives one family of rules W(κ, d, n) of the sample, measurable and equivariant under rotations, chosen before the distribution, the ratio u² and the sequences n, d. For every model of Theorem 2 and every 0 ≤ κ < κ_* the rule meets the margin strictly on every training point and its test error tends in probability to the sharp error, at each fixed direction. [Full.adaptive_direction](lean/Full/Theorem6.lean) says that the estimated direction `Full.est` alone attains R(√p), again with one rule for all models.

The rule in Lean is a deterministic variant of the one in the paper. The candidates are posterior mean directions under the single densities of a countable list (`Full.sfu`) for each number of rows, in place of a mixture over the list with random numbers of rows, so no random rotation is needed. The winner on the last ⌊√n⌋ rows (`Full.win`) is compared with the posterior direction by the prediction rule of Theorem 1. The last step (`Full.mxd`) takes the center of the set of vectors with margin above κ and nearly maximal alignment with the winner. The rule is defined for real numbers and makes no claim about computation.

## Theorem 7

[Full.theorem7](lean/Full/Theorem7.lean) gives one first stage V(d, n) and one family of rules W(κ, d, n) of the sample, measurable and equivariant under rotations, chosen before the distribution, the ratio u² and the sequences n, d. For every model of Theorem 2 that satisfies (24) and every 0 ≤ κ < κ_* the rule W meets the margin strictly on every training point and its test error tends in probability to the sharp error, at each fixed direction. The first stage V alone attains R(√p).

| Object in the paper | Lean definition |
|---|---|
| f_s, I(s), T(s) | `Full.fsd`, `Full.Isd` (as E f_s(B_s)²/s, with I(0) = (E G)²), `Full.Tsd` |
| condition (24) | `Full.Easy` |
| iteration (25) with the learned score of §6.3 | `Full.mpi` with `Full.Smx`. The mixture fit on the grid of means is `Full.fww`, a conditional gradient iteration with m³ steps. |
| choice on the reserved ⌊√n⌋ rows | `Full.esv`, the latest best candidate among the first ⌈log n⌉ iterates |
| primal-dual steps and backtracking correction of §6.4 | `Full.pav`, `Full.trl`, `Full.crn`, with the parameters of the paper in `Full.fcl` |
| the complete rule | `Full.fas` |

These definitions are the rule of the paper as explicit recursions over the real numbers. The only difference is the value 0 in place of a default unit vector when there is no candidate or the residual test fails, which has probability tending to 0. The count of matrix products and elementary operations is not part of the formal statement.

[Full.fast_examples](lean/Full/Theorem7.lean) proves for every u > 0 that p is unique and that (24) holds for two Gaussian classes, with p = μ²/(μ²+u²), for the logistic and probit links and for the hard threshold with flip probability 0 ≤ η < 1/2. [Full.fixed_level](lean/Full/Theorem7.lean) is T(p) = p.

The Lean proof follows §6 with these changes.

* The Gaussian conditioning for the iterates is done for a fixed direction, one step at a time ([Fa8 to Fa11](lean/Full/Fa11.lean), [Fb5 to Fb8](lean/Full/Fb8.lean)). Consistency of the learned score is [Full.learn_align](lean/Full/Fc12.lean). The selected direction is close to the posterior direction by [Full.Cls.esv_near](lean/Full/Fd3.lean), and [Full.Cls.fas_att](lean/Full/Fe6.lean) treats the last stage.
* Uniqueness and (24) follow when (1−s)I(s)/s decreases strictly ([Full.Gdec.uni](lean/Full/Fh1.lean), [Full.Gdec.easy](lean/Full/Fg2.lean)). The proof uses the first-order condition at the ratios with a unique maximizer and the order of the maximizers, with no derivative of the entropy.
* For log-concave densities the comparison of I at two levels is a variance bound for a monotone function on each line ([Full.Lcv.step](lean/Full/Fh5.lean), [Full.Lcv.dec](lean/Full/Fh6.lean)) in place of the formula for I′. For the threshold and probit family the product Φ(x)Φ(−x)/φ(x)² is a double integral of a hyperbolic cosine, which increases with |x| ([Full.mll_mono](lean/Full/Fh2.lean)).

## Section 6.5

[Full.stalling](lean/Full/Stall.lean) is the example where the scalar iteration stalls. `Full.stl` is h, `Full.Jst` is J_b(s). For every 0 < δ < 1 and all large b, h/2 is a link and h is strictly increasing, both bounds on I(s) hold for 0 < s < 1, and there is a u with 6 I(1/4) < u² < 9 I(1/4) and a unique p. For every such u, T(1/4) < 1/4 < p, condition (24) fails, and the iteration of T from zero stays below 1/4. All but countably many u have a unique p. [Full.stl_ratio](lean/Full/Stall.lean) is I(1/2)/I(1/4) → ∞.

## Proposition 9

[Full.proposition9](lean/Full/Proposition9.lean) is the full statement, with no assumption beyond those of the paper. It covers p > 0 and p = 0, and every bounded measurable χ.

| Object in the paper | Lean definition |
|---|---|
| empirical law of (M_i, z_{e,i}) | `Full.emp`, with the products of the rows with `Full.fitAxis` |
| Law(M, ζ) | `Full.mzl` |
| quadratic transport | `Full.Wclose`: a coupling with E[1{M ≠ M′} + (Z − Z′)²] ≤ ε |
| k(j, ζ) = E[χ(M, G) given M = j, ζ] | `Full.Rule`: any bounded measurable version of the conditional expectation that is continuous at the points of the range of ζ. [Full.rule_ex](lean/Full/Gi14.lean) proves that one exists. |
| range of ζ for the mark j | the values of `Full.ztf`. [Full.zet_ae and Full.ztf_range](lean/Full/Gi14.lean) prove that ζ is this function of the observation B, and that it is continuous and strictly increasing with an open range. |
| k(j) = E[χ(M, G) given M = j] at p = 0 | `Full.kz`, with [Full.kz_cond](lean/Full/Proposition9.lean) |

The vector c may depend on the data, the axis and independent randomness.

The Lean proof does not leave out a pair of rows. The empirical law of the reference variables converges by the law of large numbers with a finite partition ([Gi15 to Gi18](lean/Full/Gi18.lean)). The coupling of Theorem 1 and a bound on the operator norm of the sample transfer this to the fitted column ([Full.emp_row](lean/Full/Gi19.lean)). For the rows, one row is added to the posterior law with a weak side observation. This gives the prediction of one row and small correlations between two rows ([Gi1 to Gi5](lean/Full/Gi5.lean)), and then the bound for weighted averages, uniformly in c ([Gi8 to Gi12](lean/Full/Gi12.lean), [Gi13](lean/Full/Gi13.lean) at p = 0).

## Steps of the written proofs of Theorems 6 and 7

| Step | Formal part | Written inputs or conclusion |
|---|---|---|
| §5 and (28) | [change_axis](lean/MarginWitness.lean) and [Adaptive.selection](lean/MarginAdaptive.lean) | Replacing the objective direction costs at most twice its norm error at the optimum over unit vectors. A validation winner has true risk within 2η of the best candidate on a uniform η event. The probability steps are in Full.theorem6 and Full.theorem7. |
| (24) | [Iteration.logistic, threshold, easy, converge](lean/MarginIteration.lean) | The first two lemmas give antitonicity of (1−s)I(s) from the logistic differential bound or the probit/flip representation I(s) = U(s)/(1−ρs) with U nonnegative and decreasing, ρ ≤ 1. For a location shift I is constant. An interior root, positivity and antitonicity give the strict crossing on both sides. An increasing continuous self-iteration from zero converges to p under the one-sided strict condition. The density computations are in Full.fast_examples. The stalling example is Full.stalling. |
| §§6.2–6.3 | [Adaptive.linearization, fit_rate](lean/MarginAdaptive.lean) | Work in the Hilbert space of convolved densities. Given the linear comparison with a competitor and a squared diameter bound C, the squared gap satisfies the one-step estimate. The recursion at step size 2/(j+2) gives gap ≤ 4C/(j+2) at j ≥ 1. The grid fit, the Gaussian conditioning at fixed steps, the consistency and the score bounds are in the modules of Full.theorem7. |
| §6.4 | [Correction.progress, backtrack](lean/MarginCorrection.lean) and [inside, closest, minimizes, step_length](lean/MarginBall.lean) | A = X/√n as a linear map, b = (κ+δ)1/√n, y = (b−Aw)₊. Dual slack c gives a feasible linear improvement of at least c‖y‖+‖y‖². The coordinate inequality proves the model test for K ≥ ‖A‖². Projection of w+g/K for g = Aᵀy minimizes that model when K > 0, and for K ≥ 1 the step is at most ‖g‖. |
| Correction and stop | [Correction.contract, motion](lean/MarginContract.lean), [Adaptive.path](lean/MarginAdaptive.lean) and [Correction.strict_stop](lean/MarginCorrection.lean) | The accepted model comparison gives squared residual factor 1−αc when α‖y‖ ≤ 1 and 4Kα ≤ c. Take α positive and small enough to keep the factor in (0,1). A second movement estimate uses only model minimality and costs a factor two. The path bound sums geometric decay. For s = 1/√n > 0, residual norm < sδ/2 and ‖w‖ ≤ 1 give a nonzero vector and all normalized signed scores strictly above κ+δ/2. The initial saddle gap and the constants with high probability are in the modules of Full.theorem7. The product count is written. |

The model-specific guarantees require each fixed margin strictly below a positive limiting maximum. There is no assertion about exact feasibility at critical equality. The endpoint also concerns a positive limiting maximum. The result for the general scalar model requires uniqueness. The efficient rule additionally requires (24).

## Section 7

**Direct stopping in §7.1.** [Correction.direct_iff and Correction.norm_implies_direct](lean/MarginCorrection.lean) use κ ≥ 0, δ > 0, s = 1/√n > 0, ‖w‖ ≤ 1, a nonempty row set and the exact residual yᵢ = max(0,s(κ+δ−⟨Xᵢ,w⟩)). The first theorem identifies the strict bound yᵢ < s(δ+κ(1−‖w‖)) for every i with w ≠ 0 and all normalized scores above κ. The second assumes finitely many rows and shows ‖y‖ < sδ/2 implies all those coordinate bounds. The guarantee about first success follows in writing on a shared trajectory. The geometric movement bound applies to every prefix. In the [implementation](illustrations/fast.py), `stops` takes a maximum for the direct rule, checks nonzero norm explicitly and uses a strict comparison. An extra product checks success after normalization. The [sample audit](illustrations/stopping.py) tests both forms of the rule on floating point data. It cannot supply exact real residuals to Lean.

[combination, margin_cap, height_projection](lean/MarginWitness.lean) are exact inequalities. For nonnegative weights summing to one, the norm of the convex combination of rows bounds the margin. The height result assumes exact primal inequalities, a multiplier representation and complementarity at a nonzero vector. The programs use floating point approximations. The [reproduction guide](REPRODUCE.md) gives the scaling, observed residual checks and empirical limitations. No fitted solution, quadrature or simulated estimate is used as a Lean premise.
