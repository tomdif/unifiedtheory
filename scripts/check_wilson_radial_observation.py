"""Finite tests for two moving observation planes on a single periodic law."""
import argparse
from fractions import Fraction as F
import json
import os

import numpy as np


if not __debug__:
    raise RuntimeError("Do not disable the checks")


def check(x, y, tol=2.e-9):
    assert np.allclose(x, y, atol=tol, rtol=tol), (x, y)


def variance(p, f):
    return p@((f-p@f)**2)


def radial(n, rng):
    R = rng.uniform(.03, .7, (n, n+1))
    R[:, :n] += rng.uniform(.1, 6.)*np.eye(n)
    R /= np.linalg.norm(R, 2)
    Q = R@R.T
    T = 36
    power = lambda j: np.linalg.matrix_power(Q, j)
    norm = np.trace(power(T))
    B = np.kron(R, R)
    check(B@B.T, np.kron(Q, Q))
    read = rng.uniform(-1., 1., n*n)
    v = []
    hi = []
    for i in range(12):
        w = 2+2*i
        past = power(w).ravel()
        future = power(T-w-2).ravel()
        joint = np.outer(past, future)*(B@B.T)/norm
        p = joint.sum(axis=1)
        q = joint.sum(axis=0)
        check(p, past*power(T-w).ravel()/norm)
        check(q, power(w+2).ravel()*future/norm)
        check(p.sum(), 1.)
        mid = (B.T@past)*(B.T@future)/norm
        ph = (past[:, None]*B)*(B.T@future)[None, :]/norm
        hy = B.T*future[None, :]*(B.T@past)[:, None]/norm
        check((ph/mid[None, :])@hy, joint)
        after = (read@joint)/q
        predicted = (read@ph)/mid
        a = variance(p, read)
        b = variance(mid, predicted)
        c = variance(q, after)
        if i:
            check(v[-1], a)
        else:
            v.append(a)
        assert a+1.e-10 >= b >= c-1.e-10
        v.append(c)
        hi.append(b)
        # The two-step chain that redraws the inner pair via the outer pair.
        conduct = (joint/q[None, :])@joint.T
        check(conduct.sum(axis=0), p)
        check(.5*np.sum(conduct*(read[:, None]-read[None, :])**2), a-c)
        for test in (read > np.median(read), rng.uniform(size=n*n) >= .4):
            mass = p@test
            if not 1.e-10 < mass < 1.-1.e-10:
                continue
            hx = (test@ph)/mass
            hn = ((~test)@ph)/(1.-mass)
            aff = np.sqrt(hx)@np.sqrt(hn)
            loss = conduct[np.ix_(test, ~test)].sum()
            assert loss+1.e-10 >= mass*(1.-mass)*aff**2
        read = after

    # Blocks of four radial transitions. Verify telescoping and product bounds.
    product = v[0]
    for i in (0, 4, 8):
        avg = np.mean(hi[i:i+4])
        assert v[i]+1.e-11 >= avg >= v[i+4]-1.e-11
        assert 0 <= np.mean(v[i:i+4])-avg+1.e-11 <= (v[i]-v[i+4])/4+2.e-11
        if v[i] > 1.e-12:
            product *= avg/v[i]
            assert v[i+4] <= product+1.e-10


def signed_tests(n, rng):
    # A cut insertion of width one and translations by one lattice tick.
    R = rng.uniform(.05, .5, (n, n+1))
    R[:, :n] += np.eye(n)
    R /= np.linalg.norm(R, 2)
    Q = R@R.T
    q, U = np.linalg.eigh(Q)
    T = 24
    H = rng.uniform(-1., 1., Q.shape)*Q
    even, odd = (H+H.T)/2, (H-H.T)/2
    G1 = (even@Q+Q@even)/2
    G2 = (odd@Q-Q@odd)/2
    x = q[:, None]/q[None, :]
    check(G1, G1.T)
    check(G2, G2.T)
    for G, initial, factor in ((G1, even, (1-x*x)/4), (G2, odd, (1-x)**2/4)):
        op = (G@Q-Q@G)/2
        check(op, -op.T)
        check((U.T@op@U)**2*q**(T-6), (U.T@initial@U)**2*q**(T-2)*factor**2)
    # Conditional tilt by positive and negative parts squared on cut pairs.
    B = np.kron(R, R)
    past = np.linalg.matrix_power(Q, 3).ravel()
    future = np.linalg.matrix_power(Q, T-5).ravel()
    joint = (past[:, None]*B)*(B.T@future)[None, :]/np.sum(q**T)
    p = joint.sum(axis=1)
    out = joint.sum(axis=0)
    check(p.sum(), 1.)
    f = (G1@Q-Q@G1).ravel()/past/2
    v = p@(f*f)
    check(p@f, 0.)
    pos = (np.maximum(f, 0.)**2)@joint*2/v
    neg = (np.minimum(f, 0.)**2)@joint*2/v
    check(pos.sum(), 1.)
    check(pos.reshape(n+1, n+1), neg.reshape(n+1, n+1).T)
    aff = np.sqrt(pos)@np.sqrt(neg)
    loss = v-np.sum((f@joint)**2/out)
    assert loss >= v*(1-np.sqrt(max(0., 1-aff**2)))/2-1.e-10


def gaussian(b, tilt):
    # One observed bridge. Both Gaussian identities here hold in any dimension.
    grid = np.arange(-560, 561)[:, None]*.025
    X = np.array([-1., -1., 1., 1.])
    Y = np.array([-1., 1., -1., 1.])
    z = X+Y
    E = (X > 0).astype(float)
    w = np.exp(b*X*Y+tilt*(.27*X+Y))
    w /= w.sum()
    theta = w@E
    v = theta*(1-theta)

    def sample(s):
        A = np.exp(-.5*(grid-np.sqrt(s)*z)**2)*w/np.sqrt(2*np.pi)
        p = A@E/theta
        q = A@(1-E)/(1-theta)
        dens = A.sum(axis=1)
        prob = (A@E)/dens
        post_z = (A@z)/dens
        cov = (A@(E*z))/dens-prob*post_z
        gain = .025*dens@(cov*cov)
        loss = .025*dens@(prob*(1-prob))
        diff = (A@(z*E))/(p*theta)-(A@(z*(1-E)))/(q*(1-theta))
        geo = np.sqrt(p*q)
        affinity = .025*geo.sum()
        check(.025*dens.sum(), 1.)
        assert loss+1.e-9 >= v*affinity**2
        return np.array([gain, loss, affinity, geo@(diff*diff)/geo.sum(), gain/loss])

    t, a = np.polynomial.legendre.leggauss(54)
    out = b/2*a@np.array([sample(b*(j+1)/2) for j in t])
    _, loss, aff, _, _ = sample(b)
    check(v-loss, out[0], 1.e-7)
    check(np.exp(-out[3]/8), aff, 1.e-7)
    check(v*np.exp(-out[4]), loss, 1.e-7)


def arithmetic():
    count = 0
    for i in range(1, 100):
        t = F(i, 100)
        c_squared = t*t/6
        p = 1/t
        assert -(1-1/p)+6*(p-1)*c_squared == -(1-t)**2
        r = 4*t
        assert 2-r+r*r/8 == (r-4)**2/8
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(5901)
    for n in range(2, 7):
        for _ in range(12):
            radial(n, rng)
    for n in range(2, 7):
        for _ in range(12):
            signed_tests(n, rng)
    for b in (.1, .4, .8, 1., 1.6, 2.):
        for tilt in (0., .4, -.7):
            gaussian(b, tilt)
    print(json.dumps(dict(periodic_models=60, reversal_models=60, two_cut_updates=720, gaussian_examples=18,
                          exact_parameters=arithmetic(),
                          scope="Finite checks. No positive uniform contraction inferred."),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaMoments", "ContinuumAudit", "ReplicaBalance", "BalancedWeakStep", "PosteriorWindow", "MidpointTrace", "MidpointWindows", "RadialObservation", "CoupledCorners", "OneShift", "ShiftRelaxation", "ShiftFlow", "ShiftForce", "ShiftSweeps", "ShiftColumns", "RayResponse", "RayStagger", "WindowFine", "Alignment", "Dynamics",
                         "PhysicalFloor", "FejerSweep")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
