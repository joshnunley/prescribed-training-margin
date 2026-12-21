"""Direction estimation without the scalar channel, on the same samples as simulate.py."""
import csv
import sys
import numpy as np
from scipy.special import ndtr
from simulate import nearest
from fast import direction


def estimate(X):
    axis, step, _ = direction(X)
    return axis, step


def run(n, reps, output, seed=271228):
    d = n//2
    with open(output,"w",newline="") as f:
        out = csv.writer(f)
        out.writerow(["family","n","d","rep","iteration","free","fit","margin",
                      "max_violation","dual_slack"])
        for family in ["location","flips"]:
            scores = []
            for rep in range(reps):
                gen = np.random.default_rng([seed,n,int(family=="flips"),rep])
                X = gen.standard_normal((n,d))
                if family=="flips":
                    X[:,0] = np.abs(X[:,0])*np.where(gen.random(n)<.10,-1.,1.)
                    risk = lambda c: .1+.8*np.arccos(c)/np.pi
                else:
                    X[:,0] += 1.
                    risk = lambda c: ndtr(-c)
                axis,which = estimate(X)
                w, margin, steps, violation, slack = nearest(X,axis,.0001)
                out.writerow([family,n,d,rep,which,risk(axis[0]),risk(w[0]),margin,
                              violation,slack])
                scores.append((risk(axis[0]),risk(w[0]),margin))
                f.flush()
            print(family,"mean",np.mean(scores,axis=0),
                  "se",np.std(scores,axis=0,ddof=1)/np.sqrt(reps),flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
