# Reproducing the results

The [guide](SCOPE.md) describes the mathematical coverage. The [checksums](SHA256SUMS) cover every distributed file except that inventory itself. Use the repository commit or an independently supplied archive digest to establish the identity of your download.

## Proof replay

Run `python3 verify.py` from the root with Python 3.10+, Git and elan. Use a fresh directory. The verifier checks the [toolchain](lean/lean-toolchain), [Mathlib requirement](lean/lakefile.toml) and [Lake lock](lean/lake-manifest.json) including the eight indirect dependencies. It runs Lake's cache fetch in the lean directory with Lean 4.33.1 and compares the pinned Git revisions. For an offline build supply `MATHLIB_PACKAGES` as the absolute path of a trusted, prebuilt Lake packages directory including mathlib and the other eight checkouts. This skips the cache fetch. The recorded run used this mode on Linux x86-64.

The command rebuilds the project in a new temporary directory with warnings as errors. Modules are compiled in parallel, each one after its imports, and reported in [module order](lean/modules.txt). It relies on the specified compiler and trusted Mathlib dependency objects. Mathlib itself is not rebuilt. [Inspect.lean](checks/Inspect.lean) checks project declarations for axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The verifier compares the regenerated inspection, axiom reports and statement display to [the saved logs](logs). Negative tests use temporary copies or isolated fixtures. They require rejection of a changed source, a modified dependency, missing and unexpected axiom evidence, a missing module, a placeholder, an invalid proof and an unused project axiom.

Expected terminal summary includes

```text
All 8 negative tests passed.
PASS 324 modules, 6794 entries, 6794 distinct names, 5754 theorem entries
109 theorem types and axiom reports, 183 definition or structure displays.
```

For the table alone run `python3 illustrations/report.py examples`. For an integrity check that includes the stored reports and table use `python3 verify.py --audit`. Neither command runs Lean.

## Recompute Section 7

The reported run used Python 3.12.11 and [these packages](requirements.txt). In a Python 3.12 virtual environment run

```sh
python3 -m pip install -r requirements.txt
python3 verify.py --reproduce ../margin-run
```

The output directory must be new. The command sets single-thread BLAS limits, runs the [edge cases](illustrations/test_examples.py), regenerates the [observations](examples), draws the PDF and checks the table, paired statistics and diagnostic counts. See the [numerical log](logs/illustrations.log) for expected output. Floating point implementations, BLAS, plotting libraries and optimization tolerances can affect the last digits and stopping times. A discrepancy merits investigation. These checks cannot certify an inequality over a continuum or an asymptotic theorem.

### Curves

* [normal.py](illustrations/normal.py) evaluates (22) for μ = 1, u² = d/n = 0.5 on 181 points from the first zero to the maximum. The peak search uses the bracket [−16,16] for this example. It is unsuitable for arbitrary strong-signal tail asymptotics.
* [curves.py](illustrations/curves.py) uses flip probability η = 0.1 and the same aspect. In (9) divide the hurdle by √(1+t²) and put l = t/√(1+t²). The program uses raw = κ−lζ, sd² = 1−l², slope multiplier λ in these scaled units and budget u² sd². The weighted constraint is E[F max(raw+sd N, λF)] = 0. The Gaussian N is integrated out. The mean boundary is at κ = lpu²/E F. The routine returns infinity more than 10⁻¹² above this boundary, and uses the boundary formula within 10⁻¹⁰ below it. Interior calls use a scalar root. These tolerances and finite search brackets are for plotting, excluding the noiseless singular endpoint.
* [figure.py](illustrations/figure.py) checks 141 curve entries using 512-node Gauss–Hermite and a 3,200-interval grid on [−10,10]. The maximum absolute discrepancy in margin, error and l was below 10⁻⁷. An independent oracle calculation using 200 Legendre nodes on [0,11] compares peak margin within 10⁻⁶ and true cosine within 10⁻⁵. The observed agreement is a diagnostic with no certified truncation or rounding bound.

### Paired samples

Each of 32 replicates in each model starts NumPy's default generator with [271228, 1024, family index, replicate], indices starting at zero, location first. Use n = 1024 signed rows and d = 512, with truth the first basis vector. The location row has a mean-one first coordinate. The threshold row uses a half-normal coordinate with an independent probability 0.1 of reversal. Fresh risks at cosine c are Φ(−c) and 0.1 + 0.8 arccos(c)/π.

[simulate.py](illustrations/simulate.py) uses the signed mean or 16 known-score steps. [adaptive.py](illustrations/adaptive.py) learns the direction from 992 rows, compares seven candidates on 32 held-out rows and reinstates them for fitting. Ties favor the last candidate. The fixed-height projections use h = 0.0001, 0.05, 0.12, 0.25, 0.5, 1 with a known model and only h = 0.0001 for the estimated model. For maximum margin the center is zero and h = 1. The dual solver uses X/√d, so a solver weight y corresponds to a = y/√d in `height_projection`. The largest observed unnormalized violation was below 6×10⁻⁷. The numerical residual does not establish exact feasibility or complementarity. The plotted x-coordinate is the achieved minimum signed score after normalization.

[report.py](illustrations/report.py) checks all replicate indices, every displayed table mean and standard error to the reported precision in percent, the analytic errors in the known-model CSV within 10⁻¹², and the four paired gains. Standard errors are sample standard deviations (divisor 31) divided by √32. For a gain take the replicate-wise difference before computing its standard error.

### Product rule

[fast.py](illustrations/fast.py) learns the axis internally. Call `train(X, kappa)` on signed rows. The input has no model identifier or true direction. With J = ⌈log n⌉, form A = X/√n, b = (κ+δ)1/√n and M = J^(1/8). The simultaneous ascent and descent stage averages pre-update iterates. The correction tests the quadratic model of **twice** the loss, retains the curvature across trials and stops when the residual norm is below δ/(2√n). After success it explicitly checks every signed margin. The product counter includes this check and validation, and excludes separate evaluation by the diagnostic. A failure returns a default vector and a false success flag.

[paired.py](illustrations/paired.py) uses the exact same 64 samples at zero and at 0.31 or 0.20 respectively. For δ = J^(−1/8), all 128 runs hit the cap J² = 49. At zero, the numerical upper bounds from normalized nonnegative solver weights were below δ/2 in 31 and 32 samples. The optional `small_buffer=True` changes just δ to 1/√n. In this follow-up, 32 and 21 runs passed at zero and none at the larger margins. [diagnose.py](illustrations/diagnose.py) separately uses one replicate per family at d = 512 and 4096, n = 1024. It adds a noiseless threshold, unit-slope logistic and unit-slope probit, using indices 2, 3, 4. Its larger-aspect cases test a successful exit. The experiments do not estimate a convergence rate.

### Direct stopping in §7.1

[stopping.py](illustrations/stopping.py) tests an alternative devised after observing the initial failures. It uses the same 64 samples. For each it runs both stopping rules at 0, 0.1 and the model's near-endpoint target with δ = 1/√n and up to J³ = 343 trials. Starting at trial zero with the averaged vector, it checks the current iterate, including the state after the last allowed trial. The first-success index also determines success at J² = 49. Rejected trials count toward the budget. The full command regenerates [stopping.csv](examples/stopping.csv). To run just this diagnostic in a new directory:

```sh
mkdir ../direct-run
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 illustrations/stopping.py ../direct-run
```

For the norm test the residual column is ‖y‖₂ and the threshold is δ/(2√n). For direct stopping the column is max yᵢ and the threshold is (δ+κ(1−‖w‖))/√n. Both require strict inequality. Failures have an empty margin. The product count on these runs is 35 plus twice the trial count plus one on success, from 13 axis products, seven validation scores computed as products, 14 saddle updates of either type, one initial forward pass and the checks during correction. The extra evaluation of the final margin and the audit callback are excluded.

On each norm-test trajectory the callback compares the raw minimum of Xw to κ‖w‖, requires w ≠ 0 and checks agreement with the residual test at every visit. It also checks the implication from norm success and records the first direct hit. A separate run actually stops there and must agree. Expect 31,155 state comparisons on the recorded platform. [report.py](illustrations/report.py) checks both caps, strict margins, paired direction indices, the overlap with the earlier 49-trial runs and the counts below. These are diagnostic comparisons on the same samples used to choose the rule.

| Model | κ | Norm 49 | Direct 49 | Norm 343 | Direct 343 |
|---|---:|---:|---:|---:|---:|
| Location | 0 | 32 | 32 | 32 | 32 |
| Location | 0.10 | 3 | 32 | 32 | 32 |
| Location | 0.31 | 0 | 2 | 5 | 13 |
| Flips | 0 | 21 | 32 | 32 | 32 |
| Flips | 0.10 | 0 | 23 | 28 | 32 |
| Flips | 0.20 | 0 | 0 | 7 | 14 |
