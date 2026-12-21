"""Diagnostic for the actual learning procedure. The plotted QPs are separate."""
import csv
import sys
import numpy as np
from scipy.special import expit, ndtr
from fast import budget, direction, train

FAMILIES = ("location", "flips", "threshold", "logistic", "probit")


def signed(n, d, family, rep=0):
    rng = np.random.default_rng([271228, n, FAMILIES.index(family), rep])
    X = rng.standard_normal((n, d))
    g = X[:, 0]
    if family == "location":
        g += 1.
    elif family in ("threshold", "flips"):
        g[:] = np.abs(g)*np.where(rng.random(n) < (.10 if family == "flips" else 0.), -1., 1.)
    else:
        p = expit(g) if family == "logistic" else ndtr(g)
        g *= np.where(rng.random(n) < p, 1., -1.)
    return X


def diagnostic(out):
    n = 1024
    with open(out, "w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow("family n d rep kappa chosen delta threshold residual accepted trials products success margin".split())
        for d, kappa in [(512, 0.), (4096, .1)]:
            for family in FAMILIES:
                X = signed(n, d, family)
                result = train(X, kappa)
                J = budget(n)
                retrain = n-int(np.sqrt(n))
                assert result.trials <= J**2 and 0 <= result.accepted <= result.trials
                assert result.products <= 3*budget(retrain)-1+2*J+2+2*result.trials
                assert abs(np.linalg.norm(result.w)-1.) < 1.e-10
                margin = None
                if result.success:
                    margin = np.min(X@result.w)
                    assert result.residual < result.threshold
                    assert margin > kappa + result.delta/2
                else:
                    assert result.trials == J**2 and result.residual >= result.threshold
                row = [family, n, d, 0, kappa, result.chosen, result.delta, result.threshold,
                       result.residual, result.accepted, result.trials, result.products,
                       int(result.success), margin]
                print(*row, flush=True)
                writer.writerow(row)


if __name__ == "__main__":
    diagnostic(sys.argv[1])
