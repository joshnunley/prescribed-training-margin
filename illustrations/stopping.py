"""Post hoc first-order diagnostic for §7.1. No optimizer or test data in training."""
import csv
from pathlib import Path
import sys
import numpy as np
from diagnose import signed
from fast import budget, train, stops


def check(folder):
    n, d = 1024, 512
    J = budget(n)
    states = 0
    with open(folder/"stopping.csv","w",newline="") as f:
        out = csv.writer(f,lineterminator="\n")
        out.writerow("family rep kappa test delta chosen accepted trials products residual threshold success margin".split())
        for family, near in (("location",.31),("flips",.20)):
            for rep in range(32):
                X = signed(n, d, family, rep)
                for k in (0.,.1,near):
                    first = []
                    def audit(w, y, trials, delta):
                        nonlocal states
                        states += 1
                        r = np.linalg.norm(w)
                        assert r <= 1+1.e-14 and delta == 1/32
                        direct = r > 0. and np.min(X@w) > k*r
                        assert direct == stops(y,w,k,delta,True)[0]
                        assert direct or not stops(y,w,k,delta,False)[0]
                        if direct and not first:
                            first.append(trials)
                    for direct in (False,True):
                        result = train(X,k,small_buffer=True,cubic=True,direct=direct,
                                       audit=None if direct else audit)
                        assert result.success or result.trials == J**3
                        if direct:
                            assert first == ([result.trials] if result.success else [])
                        margin = None
                        if result.success:
                            margin = np.min(X@result.w)
                            assert margin > k + (0. if direct else result.delta/2)
                        out.writerow([family,rep,k,"direct" if direct else "norm",
                                      result.delta,result.chosen,result.accepted,result.trials,
                                      result.products,result.residual,result.threshold,
                                      int(result.success),margin])
            print("Checked",family,"including rejected trials",flush=True)
    print("Raw and residual-based direct tests agree at",states,"visited states.")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
