"""Scalar normal location frontier and test accuracy, at fixed d/n."""
import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr


def curve(mu, aspect, steps=100):
    m0 = np.sqrt(mu**2 + aspect)

    def first(x):
        return x*ndtr(x)+np.exp(-x*x/2)/np.sqrt(2*np.pi)

    def variance(x):
        return ndtr(x)+x*first(x)-first(x)**2

    def cosine(x):
        return np.sqrt(np.maximum(0, 1-variance(x)/aspect))

    def margin(x):
        return m0*cosine(x)-first(-x)

    def risk(x):
        return ndtr(-mu**2*cosine(x)/m0)

    peak = brentq(lambda x: first(x)-aspect*cosine(x)/m0, -16., 16.)
    if margin(peak) <= 0:
        return None
    zero = brentq(margin, -max(16., m0+1.), peak)
    x = np.linspace(zero,peak,steps+1)
    return np.stack([margin(x),risk(x),cosine(x),x],axis=1), ndtr(-mu**2/m0)


if __name__ == "__main__":
    print("mu  d/n    max margin   Bayes    fit    SVM   gap pp")
    for mu in [0.6,1.,1.5,2.,2.5]:
        for aspect in [.25,.5,.75,1.,1.5]:
            pair = curve(mu,aspect)
            if pair is None:
                continue
            table, bayes = pair
            print(f"{mu:.1f} {aspect:.2f}     {table[-1,0]:.4f}    {bayes:.5f}  "
                  f"{table[0,1]:.5f}  {table[-1,1]:.5f}  {100*(table[-1,1]-table[0,1]):.4f}")
