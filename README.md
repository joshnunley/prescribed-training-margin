# Optimal Generalization at a Prescribed Training Margin

Proof checks and reproducible examples for Joshua Nunley's paper. Under a spherical prior, how small can the fresh error of a linear classifier be if it must fit every training point at a prescribed margin? The paper answers this question in a proportional limit. The construction uses an estimated direction and all the training constraints on the same sample.

**Scope.** The paper gives analytical proofs. Lean proves Theorems 1, 2, 3 and 6, Corollaries 4 and 5 and Propositions 8 and 9 as stated in the paper, and Theorem 7 without its count of operations. Theorem 1 ([Full.theorem1](lean/Full/Theorem1.lean)) replaces the observed matrix by a Gaussian reference matrix with an estimated axis and gives the prediction rule for every direction computed from the data. Theorem 2 ([Full.theorem2](lean/Full/Theorem2.lean)) gives the sharp test error at each training margin below the largest one, with rules that attain it, and the limit of the largest margin. Theorem 3 ([Full.theorem3](lean/Full/Theorem3.lean)) describes classifiers near the largest margin, with the square root law for the error and the projection rule. Corollary 4 ([Full.corollary4](lean/Full/Corollary4.lean)) compares with a classifier that knows the true direction. Section 4.2 ([Full.normal_integral](lean/Full/NormalIntegral.lean)) and Corollary 5 ([Full.corollary5](lean/Full/Corollary5.lean)) give the optimal curve for two Gaussian classes and its behavior for strong signals. Theorem 6 ([Full.theorem6](lean/Full/Theorem6.lean)) gives one rule that attains the sharp error without knowing the distribution. Theorem 7 ([Full.theorem7](lean/Full/Theorem7.lean)) proves the same guarantee for the fast learning rule under the scalar condition (24), and [Full.fast_examples](lean/Full/Theorem7.lean) proves this condition and a unique p at every ratio for two Gaussian classes, logistic and probit links and the hard threshold with or without flips. Proposition 8 ([Full.proposition8](lean/Full/Prop8.lean)) gives the limits of the relative entropy and of the log likelihood of the observations. Proposition 9 ([Full.proposition9](lean/Full/Proposition9.lean)) gives the limit of the empirical law of the fitted column and the prediction rule for the rows. The example of §6.5, where the scalar iteration stalls, is [Full.stalling](lean/Full/Stall.lean). The count of operations in Theorem 7 remains a written argument. The illustrations supply no numerical hypotheses for the proofs. See the [theorem guide](SCOPE.md) for the exact boundary and the [statement display](logs/statements.log) for the quantified assumptions.

## Run

With Python 3.10 or newer, Git and [elan](https://github.com/leanprover/elan) on the path, run this from a clean checkout or extracted archive.

```sh
python3 verify.py
```

This checks the [file inventory](SHA256SUMS), reproduces the table and diagnostic counts from saved observations, obtains the pinned dependencies, runs eight negative tests and rebuilds all 324 project modules with fresh outputs. Expect 109 named theorem types and axiom reports and 183 definitions or structures. The [full inspection](logs/inspection.log) includes generated entries and checks 6794 declarations. The first run needs network access and space for Lean and Mathlib unless their caches are supplied. See [reproduction details](REPRODUCE.md).

To regenerate the six CSV files and [Figure 1](examples/margin.pdf) in a **new** directory, install [the numerical dependencies](requirements.txt) in a Python 3.12 environment and run the full command below. This includes the Lean verification.

```sh
python3 -m pip install -r requirements.txt
python3 verify.py --reproduce ../margin-run
```

For a lightweight inspection of the saved evidence, `python3 verify.py --audit` requires only Python. It skips Lean and simulation.

## Using the examples

* [fast.py](illustrations/fast.py) takes the signed matrix and desired margin. Check `result.success` before using the returned direction. At finite sizes the correction cap can be exhausted even at zero margin.
* [simulate.py](illustrations/simulate.py) and [adaptive.py](illustrations/adaptive.py) use fixed-height quadratic programs for the paper's figure and table. They record achieved margins after normalization.
* For the post hoc variant in §7.1 use `train(X, kappa, small_buffer=True, direct=True, cubic=True)` from [fast.py](illustrations/fast.py). It tests the requested strict margin directly, using the residual. [stopping.py](illustrations/stopping.py) compares both tests and trial caps. At the two near-endpoint targets fewer than half the samples passed even with this change.
* [paired.py](illustrations/paired.py) runs the actual product procedure on the same samples. [diagnose.py](illustrations/diagnose.py) covers all four named families, with separate tests for flipped and noiseless thresholds.

OpenAI Codex (GPT-6) assisted extensively with mathematical development, implementation, Lean proofs, exposition and testing. Claude (Anthropic) formalized Theorems 1 to 3, 6 and 7, Corollaries 4 and 5, Section 4.2, the example of Section 6.5 and Propositions 8 and 9 in Lean (308 of 324 modules), building on the written proofs in the paper. The [guide](SCOPE.md) identifies which conclusions require the paper's written arguments.
