"""Finite-sample check of the Gaussian direction and empirical margin calculation."""
import csv
import sys
import numpy as np
from scipy.optimize import minimize
from scipy.special import ndtr
from curves import FlippedThreshold


def estimate_signed(X, model):
    """Fixed iteration count, known flip rate. Only the observed signed rows enter."""
    n,d = X.shape
    a = d/n
    if model is None:
        axis = X.mean(axis=0)
    else:
        score = np.full(n,model.mu)
        s = 0.
        axis = np.zeros(d)
        for step in range(16):
            info = model.info(s)
            norm = np.sqrt(info*(info+a))
            axis = (X.T@score/n + np.sqrt(s)*info*axis)/norm
            y = X@axis - (a/norm)*score
            s = info/(info+a)
            score = model.smoothed(s,y)[1]/np.sqrt(s)
    return axis/np.linalg.norm(axis)


def nearest(X, center, h, *, witness=False):
    """Project center onto Xw >= h and check primal and dual residuals."""
    n,d = X.shape
    B = X/np.sqrt(d)
    offset = (X@center-h)/np.sqrt(d)
    def value_gradient(y):
        z = B.T@y
        return .5*(z@z)+offset@y, B@z+offset
    opt = minimize(value_gradient,np.zeros(n),method='L-BFGS-B',jac=True,
                   bounds=[(0.,None)]*n,
                   options=dict(ftol=1.e-15,gtol=1.e-11,maxiter=3000,maxcor=12))
    y = opt.x
    v = center + B.T@y
    r = X@v - h
    violations = np.max(np.maximum(-r,0.))
    slack = np.abs(r @ y) / np.sqrt(d)
    if violations>5.e-5 or slack>5.e-5:
        raise ValueError((opt.message,h,violations,slack))
    w = v/np.linalg.norm(v)
    margin = np.min(X@w)
    assert margin > 0.
    if witness:
        if np.min(y) < 0 or y.sum() <= 0:
            raise ValueError('invalid convex weights')
        return np.linalg.norm(X.T@(y/y.sum()))
    return w, margin, opt.nit, violations, slack


def run(n, reps, output, seed=271228):
    d = n//2
    assert n == 2*d
    model = FlippedThreshold(.10, d/n)
    with open(output, "w",newline="") as f:
        out = csv.writer(f)
        out.writerow(["family","n","d","rep","rule","margin","risk",
                      "cosine","iterations","max_violation","dual_slack"])
        for family in ["location","flips"]:
            for rep in range(reps):
                gen = np.random.default_rng([seed,n,int(family=="flips"),rep])
                X = gen.standard_normal((n,d))
                if family=="flips":
                    X[:,0] = np.abs(X[:,0])*np.where(gen.random(n)<model.eta,-1.,1.)
                    risk = model.risk
                    axis = estimate_signed(X,model)
                else:
                    X[:,0] += 1.
                    risk = lambda c: ndtr(-c)
                    axis = estimate_signed(X,None)
                out.writerow([family,n,d,rep,"predict",np.min(X@axis),
                              risk(axis[0]),axis[0],0,0.,0.])
                for h in [.0001,.05,.12,.25,.5,1.,None]:
                    target = 1. if h is None else h
                    center = np.zeros(d) if h is None else axis
                    w, margin, steps, violation, slack = nearest(X,center,target)
                    rule = "svm" if h is None else str(h)
                    out.writerow([family,n,d,rep,rule,margin,risk(w[0]),w[0],
                                  steps,violation,slack])
                f.flush()
                if rep%8 == 0:
                    print("completed",family,n,rep+1,flush=True)
    return output


def summary(output):
    data=np.genfromtxt(output,names=True,dtype=None,delimiter=",",encoding="utf-8")
    for family in ["location","flips"]:
        risks = {}
        for rule in ["predict","0.0001","0.05","0.12","0.25","0.5","1.0","svm"]:
            sl = data[(data["family"]==family) & (data["rule"]==rule)]
            r = sl["risk"]
            risks[rule] = r
            print(f"{family} {rule}: margin {sl['margin'].mean():.6f} "
                  f"risk {r.mean():.6f} se {r.std(ddof=1)/np.sqrt(len(r)):.6f} "
                  f"iters {sl['iterations'].mean():.1f}")
        dr = risks["svm"]-risks["0.0001"]
        print("paired diff",dr.mean(),"se",dr.std(ddof=1)/np.sqrt(len(dr)))
    print("max residuals", data["max_violation"].max(), data["dual_slack"].max())


if __name__ == "__main__":
    summary(run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]))
