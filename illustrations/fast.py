"""First-order learning rule. Inputs are signed rows and a margin. No QP solver."""
from dataclasses import dataclass
import numpy as np


def empirical_score(y,variance):
    """Approximate the squared Gaussian-kernel distance projection by conditional gradients."""
    n = len(y)
    m = int(np.ceil(n**0.25))
    x = np.arange(-m*m,m*m+1)/m
    diff = y[:,None]-x[None,:]
    gram = np.exp(-(x[:,None]-x[None,:])**2/(4*(1+variance)))/np.sqrt(2+2*variance)
    target = np.exp(-diff**2/(4+2*variance)).mean(axis=0)/np.sqrt(2+variance)
    w = np.zeros(len(x))
    w[m*m]=1
    for j in range(m**3):
        best = np.argmin(gram@w-target)
        w *= j/(j+2)
        w[best] += 2/(j+2)
    active = w>0
    log = np.log(w[active])[None,:]-diff[:,active]**2/(2*variance)
    posterior = np.exp(log-log.max(axis=1,keepdims=True))
    posterior /= posterior.sum(axis=1,keepdims=True)
    m1 = posterior @ x[active]
    var = posterior @ (x[active]**2) - m1**2
    return y+(m1-y)/variance, 1-1/variance+var.mean()/variance**2


def budget(n):
    return int(np.ceil(np.log(n)))


def direction(X):
    """Return a unit direction, the selected one-based step and the product count."""
    if X.ndim != 2 or len(X) < 4 or X.shape[1] == 0:
        raise ValueError("need at least four signed rows and a positive dimension")
    X0 = X[:-int(np.sqrt(len(X)))]
    valid = X[len(X0):]
    n, d = X0.shape
    w, b, slope = np.zeros(d), np.ones(n), 0.
    vectors = []
    products = 0
    for step in range(budget(n)):
        wt = X0.T@b/n - slope*w
        products += 1
        norm = np.linalg.norm(wt)
        if norm == 0:
            break
        w = wt/norm
        vectors.append(w)
        if step+1 == budget(n):
            break
        y = X0@w - (d/n)/norm*b
        products += 1
        variance = np.clip((d/n)*np.mean(b*b)/norm**2, 1/n, 1.)
        b, slope = empirical_score(y, variance)
    if not vectors:
        w[0] = 1.
        return w, 0, products
    val = (valid@np.array(vectors).T > 0).sum(axis=0)
    selected = len(val)-np.argmax(val[::-1])-1
    return vectors[selected], int(selected)+1, products+len(val)


@dataclass
class Result:
    w: np.ndarray
    success: bool
    chosen: int
    delta: float
    threshold: float
    residual: float
    accepted: int
    trials: int
    products: int


def project(x, radius=1.):
    return x / max(1., np.linalg.norm(x)/radius)


def stops(y, w, kappa, delta, direct):
    """The direct test reuses the residual. No extra product is needed."""
    scale = np.sqrt(len(y))
    if direct:
        r = np.linalg.norm(w)
        threshold = (delta + kappa*(1.-r))/scale
        residual = np.max(y)
        return r > 0. and residual < threshold, threshold, residual
    threshold = delta/(2*scale)
    residual = np.linalg.norm(y)
    return residual < threshold, threshold, residual


def train(X, kappa, *, small_buffer=False, direct=False, cubic=False, audit=None):
    """Return a flagged result. direct selects the componentwise test and cubic the J³ cap.

    The optional audit callback observes each visited state. Extra products for
    this diagnostic are outside the learning rule's count. Inspect success
    before using w. The fallback on failure is only a placeholder direction.
    """
    if kappa < 0 or not np.isfinite(kappa) or not np.isfinite(X).all():
        raise ValueError("nonfinite input or negative margin")
    axis, chosen, products = direction(X)
    n, d = X.shape
    J = budget(n)
    delta = 1./np.sqrt(n) if small_buffer else J**(-1/8)
    M = J**(1/8)
    A = X / np.sqrt(n)
    b = (kappa+delta)/np.sqrt(n)
    limit = J**3 if cubic else J**2

    w, y = np.zeros(d), np.zeros(n)
    total = np.zeros(d)
    for _ in range(J):
        total += w
        dw, dy = axis+A.T@y, b-A@w
        products += 2
        w = project(w+dw/np.sqrt(J))
        y = project(np.maximum(0., y+dy/np.sqrt(J)), M)

    w = total/J
    y = np.maximum(0., b-A@w)
    products += 1
    K = 1.
    accepted = trials = 0
    while True:
        passed, threshold, residual = stops(y, w, kappa, delta, direct)
        if audit is not None:
            audit(w, y, trials, delta)
        if passed or trials == limit:
            break
        grad = -(A.T@y)
        w1 = project(w-grad/K)
        s = w1-w
        y1 = np.maximum(0., b-A@w1)
        products += 2
        trials += 1
        if y1@y1 <= y@y + 2*(grad@s) + K*(s@s):
            w, y = w1, y1
            accepted += 1
        else:
            K *= 2.
    ok = passed and np.linalg.norm(w) > 0.
    if ok:
        w = w / np.linalg.norm(w)
        # A posterior check for floating point error. Count this extra product.
        ok = np.min(X@w) > kappa
        products += 1
    if not ok:
        w = np.zeros(d)
        w[0] = 1.
    return Result(w, bool(ok), chosen, delta, threshold, residual, accepted, trials, products)
