# Optimal Generalization at a Prescribed Training Margin

Proof checks and reproducible examples for Joshua Nunley's paper. Under a spherical prior, how small can the fresh error of a linear classifier be if it must fit every training point at a prescribed margin? The paper answers this question in a proportional limit. The construction uses an estimated direction and all the training constraints on the same sample.

**Scope.** The paper gives analytical proofs. Lean proves Proposition 8, the limits of the relative entropy and of the log likelihood of the observations, as stated in the paper ([Full.proposition8](lean/Full/Prop8.lean)). It also proves the first limits needed for Theorem 1 when the densities are smooth: the law of large numbers for the marks and fitted values, the equation of the posterior mean, and the coupling with a Gaussian reference matrix when a weak side observation is present. For the other numbered results it checks selected reductions and deterministic bounds, and their probability limits remain written arguments. The illustrations supply no numerical hypotheses for the proofs. See the [theorem guide](SCOPE.md) for the exact boundary and the [statement display](logs/statements.log) for the quantified assumptions.

## Run

With Python 3.10 or newer, Git and [elan](https://github.com/leanprover/elan) on the path, run this from a clean checkout or extracted archive.

```sh
python3 verify.py
```

This checks the [file inventory](SHA256SUMS), reproduces the table and diagnostic counts from saved observations, obtains the pinned dependencies, runs eight negative tests and rebuilds all 119 project modules with fresh outputs. Expect 67 named theorem types and axiom reports and 26 definitions or structures. The [full inspection](logs/inspection.log) includes generated entries and checks 2553 declarations. The first run needs network access and space for Lean and Mathlib unless their caches are supplied. See [reproduction details](REPRODUCE.md).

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

OpenAI Codex (GPT-6) assisted extensively with mathematical development, implementation, Lean proofs, exposition and testing. Claude (Anthropic) formalized Proposition 8 and the first steps of Theorem 1 in Lean (103 of 119 modules), building on the written proofs in the paper. The [guide](SCOPE.md) identifies which conclusions require the paper's written arguments.
