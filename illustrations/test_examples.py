"""Illustration self-tests only. No floating point predicate is a theorem assumption."""
import math
import numpy as np
from fast import direction, project, train, stops
from curves import FlippedThreshold, moments
from diagnose import signed


def run():
    zeros = np.zeros((16, 8))
    axis, i, count = direction(zeros)
    assert i == 0 and count == 1 and np.linalg.norm(axis) == 1.
    failure = train(zeros, 0.)
    assert not failure.success and failure.trials == 9
    delta = 1/4
    assert not stops(np.full(16,delta/4),np.zeros(8),0.,delta,True)[0]
    # Test strictness exactly on the boundary and on either side.
    w = np.array([.5])
    k = .25
    tied_y = np.full(16,(delta+k*.5)/4)
    assert not stops(tied_y,w,k,delta,True)[0]
    assert not stops(np.nextafter(tied_y,1.),w,k,delta,True)[0]
    assert stops(np.nextafter(tied_y,0.),w,k,delta,True)[0]
    no = train(zeros,0.,small_buffer=True,cubic=True,direct=True)
    assert not no.success and no.trials==27
    yes = train(np.ones((16,1)),k,small_buffer=True,cubic=True,direct=True)
    assert yes.success and yes.w[0]==1. and yes.trials==0
    for x in (-1., float("nan")):
        try:
            train(zeros,x)
        except ValueError:
            continue
        raise ValueError("bad margin accepted")
    # All validation scores vanish so the final normalized candidate wins the tie.
    tied = signed(64,32,"location")
    tied[-8:] = 0.
    assert direction(tied)[1] == math.ceil(math.log(56))
    assert np.allclose(project(np.array([3.,4.])),[.6,.8])
    mean, second = moments(0.,1.)
    assert abs(mean-1/math.sqrt(2*math.pi)) < 1.e-12 and second == .5
    model = FlippedThreshold(.1,.5,512)
    assert np.isinf(model.excess(.5*model.mean_limit+1.e-6,.5))
    assert abs(model.risk(0)-.5) < 1.e-14
    print("Passed illustration edge cases and failures.")


if __name__ == "__main__":
    run()
