"""Use the same samples as the figure. Do not use the QP inside train."""
from pathlib import Path
import csv
import sys
import numpy as np
from diagnose import signed
from fast import train, budget
from simulate import nearest


def check(folder, small_buffer=False):
    rows = np.genfromtxt(folder/"observed.csv", delimiter=",", names=True, dtype=None,
                         encoding="utf-8")
    with open(folder/("small.csv" if small_buffer else "paired.csv"), "w", newline="") as f:
        wr = csv.writer(f)
        wr.writerow("family n d rep kappa chosen delta threshold residual accepted trials products success upper".split())
        for family, near in [("location", .31), ("flips", .20)]:
            prior = rows[rows["family"] == family]
            assert np.array_equal(prior["rep"], np.arange(32))
            upper, targets = [], [0., near]
            counts = [0, 0]
            for rep in range(32):
                X = signed(1024, 512, family, rep)
                # This a posteriori diagnostic is kept out of the rule's product count.
                cap = nearest(X, np.zeros(512), 1., witness=True)
                upper.append(cap)
                for j,k in enumerate(targets):
                    r = train(X, k, small_buffer=small_buffer)
                    assert r.chosen == prior["iteration"][rep]
                    assert r.trials <= budget(1024)**2
                    if r.success:
                        assert k + r.delta/2 < np.min(X@r.w) <= cap + 1.e-10
                        counts[j] += 1
                    else:
                        assert r.trials == budget(1024)**2
                    wr.writerow([family,1024,512,rep,k,r.chosen,r.delta,r.threshold,r.residual,
                                 r.accepted,r.trials,r.products,int(r.success),cap])
            print(family, "targets", targets, "success counts", counts,
                  "max convex-combination norm", max(upper),
                  "caps below half buffer", sum(u < r.delta/2 for u in upper), flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
    check(Path(sys.argv[1]), True)
