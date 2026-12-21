"""Reproducible evaluation of the optimal margin tradeoff, flipped Gaussian halfspace."""
from functools import lru_cache
import numpy as np
from scipy.special import ndtr, roots_hermitenorm, roots_legendre
from scipy.optimize import brentq, minimize_scalar


def pdf(x):
    return np.exp(-x*x/2)/np.sqrt(2*np.pi)


def moments(loc, sd):
    """First two moments of (loc + sd Z)_+ for a fresh standard normal Z."""
    z = loc/sd
    q = ndtr(z)
    mean = loc*q + sd*pdf(z)
    return mean, loc*mean + sd**2*q


@lru_cache(maxsize=1)
def half_normal():
    x, w = roots_legendre(200)
    x = (x+1)*5.5
    return x, 11*w*pdf(x)


class FlippedThreshold:
    def __init__(self, eta, aspect, resolution=256, method="hermite"):
        self.eta = eta
        self.aspect = aspect
        self.alpha = 1-2*eta
        self.mu = np.sqrt(2/np.pi)*self.alpha
        if method == "hermite":
            x, prob = roots_hermitenorm(resolution)
        elif method == "grid":
            x = np.linspace(-10, 10, resolution+1)
            prob = pdf(x)
        else:
            raise ValueError(method)
        self.x = x
        self.prob = prob/prob.sum()
        self.p = brentq(lambda s: self.info(s)*(1-s)-aspect*s, 1.e-10, 1.-1.e-6)
        self.beta = (1-self.p)/self.p
        ratio, self.f = self.smoothed(self.p, x)
        self.w = self.prob*ratio
        self.z = x + self.beta*self.f
        self.a = self.w @ self.f**2
        assert abs(self.w.sum()-1.)<1.e-10
        assert abs(self.beta*self.a - self.p*aspect)<1.e-8
        self.mean_limit = self.p*aspect/(self.w @ self.f)
        self.peak_l = self.peak_margin = self.zero_l = None

    def smoothed(self, s, x):
        c = np.sqrt(s/(1-s))
        ratio = 2*self.eta+2*self.alpha*ndtr(c*x)
        return ratio, 2*self.alpha*c*pdf(c*x)/ratio

    def info(self, s):
        if s == 0:
            return self.mu**2
        h, f = self.smoothed(s,self.x)
        return self.prob @ (h*f*f)/s

    def risk(self, c):
        return self.eta + self.alpha*np.arccos(c)/np.pi

    def excess(self, kappa, l):
        """Minimum scalar cost minus budget, in unit-vector coordinates."""
        sd = np.sqrt(1-l*l)
        raw = kappa-l*self.z
        upper = kappa-l*self.mean_limit
        if upper > 1.e-12:
            return np.inf
        if upper >= -1.e-10:
            return float(self.w @ raw**2 + sd**2*(1-self.aspect))

        def weighted(lam):
            pos, _ = moments(raw-lam*self.f,sd)
            return self.w @ (self.f*(pos+lam*self.f))

        lo = -1.
        while weighted(lo)>0:
            lo *= 2
            if lo < -1.e10:
                raise ArithmeticError("multiplier")
        lam = brentq(weighted,lo,0.)
        loc = raw-lam*self.f
        low = ndtr(-loc/sd)
        mean_sq = ((raw**2+sd**2)*ndtr(loc/sd) +
                   sd*(raw+lam*self.f)*pdf(loc/sd)+(lam*self.f)**2*low)
        return self.w @ mean_sq-self.aspect*sd**2

    def oracle_excess(self, kappa, c):
        """Separate quadrature on a signed half-normal, independent of the fitted axis."""
        x, w = half_normal()
        sd = np.sqrt(1-c*c)
        val = ((1-self.eta)*moments(kappa-c*x,sd)[1]+
               self.eta*moments(kappa+c*x,sd)[1])
        return w @ val-self.aspect*sd**2

    def margin(self, l):
        hi = self.mean_limit*l
        if self.excess(hi,l)<=0:
            return hi
        return brentq(lambda k:self.excess(k,l), -12., hi, xtol=1.e-11)

    def compute(self, steps=80):
        opt = minimize_scalar(lambda l:-self.margin(l),
                              bounds=(.00001,.99999),method="bounded",
                              options={"xatol":1.e-11})
        self.peak_l, self.peak_margin = opt.x, -opt.fun
        if self.peak_margin <= 0:
            raise ValueError("nonseparable")
        self.zero_l = brentq(lambda l:self.excess(0.,l),opt.x,1.-1.e-10)
        def oracle(c):
            return brentq(lambda k:self.oracle_excess(k,c),-12.,10.)
        oracle_opt = minimize_scalar(lambda c:-oracle(c), bounds=(0.,.999),
                                     method="bounded",options={"xatol":1.e-10})
        assert abs(opt.fun-oracle_opt.fun)<1.e-6
        assert abs(self.peak_l*np.sqrt(self.p)-oracle_opt.x)<1.e-5
        ls = np.linspace(self.zero_l,self.peak_l,steps+1)
        kappas = np.array([self.margin(l) for l in ls])
        return np.stack([kappas, self.risk(ls*np.sqrt(self.p)),ls],axis=1)


if __name__ == "__main__":
    for eta in [.05,.10,.20]:
        for aspect in [.5,1.]:
            c = FlippedThreshold(eta,aspect,512)
            d = FlippedThreshold(eta,aspect,3200,"grid")
            a = c.compute(8)
            b = d.compute(8)
            print("eta, d/n",eta,aspect,"p",c.p,"max, Bayes, fit, SVM",
                  a[-1,0],c.risk(np.sqrt(c.p)),a[0,1],a[-1,1],
                  "check",np.max(np.abs(a-b)),flush=True)
