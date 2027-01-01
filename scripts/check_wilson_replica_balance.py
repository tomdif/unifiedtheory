"""Finite tests for operator approximation and positive pair rescaling."""
import argparse
from itertools import product
import json
import os

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def scale(K, nu):
    """Positive symmetric scaling, including rare rows with very low weight."""
    v = np.ones(len(nu))
    for _ in range(1000):
        ratio = v*(K@(v*nu))
        if np.max(abs(ratio-1)) < 2.e-13:
            break
        v /= np.sqrt(ratio)
    else:
        raise AssertionError("Scaling failed")
    return K*np.outer(v*nu, v*nu), v


def divergence(p, q):
    return np.sum(p*(np.log(p)-np.log(q)))


def cut(A):
    signs = np.array(list(product((-1., 1.), repeat=len(A))))
    return np.max(abs(signs@A).sum(axis=1))


def exercise(n, loss, rng):
    mu = rng.uniform(.5, 1., n)
    mu[0] = .0002 if loss else .5
    mu /= mu.sum()
    nu = rng.uniform(.85, 1.15, n)*mu
    nu /= nu.sum()
    C = max(nu/mu)
    X = rng.normal(size=(n, 3))
    K = np.exp(.0008*X@X.T)
    d = np.ones(n)
    d[0] = np.exp(-loss)
    K *= np.outer(d, d)
    K /= mu@K@mu
    root = np.sqrt(mu)
    op = K*np.outer(root, root)
    eps = np.linalg.norm(op-np.outer(root, root), 2)
    assert np.linalg.eigvalsh(op)[0] >= -1.e-11
    q = max(0., np.trace(np.linalg.matrix_power(op, 4))-1)
    assert eps <= q**.25+(q/2)**.5+1.e-8
    assert 32*C**2*eps**2 < 1/8

    R = rng.uniform(-.002, .002, (n, n))
    R = (R+R.T)/2
    B = K*np.exp(R)
    pair, _ = scale(B, nu)
    # Start with a positive filter modelling the auxiliary success event.
    keep = rng.uniform(.998, 1., n)
    p = pair*np.outer(keep, keep)
    init = p.sum()
    assert init > 7/8
    worst_log = max(0., -np.log(K.min()))
    iterations = 0
    while True:
        marginal = p.sum(axis=1)
        mass = marginal.sum()
        r = K@marginal
        assert mass >= .75
        assert init-mass <= 32*C**2*eps**2+1.e-10
        assert nu[r < .5].sum() <= 16*C**2*eps**2+1.e-10
        chi = np.clip(3*r-.5, .5, 1.)
        nxt = p*np.outer(chi, chi)
        diff = mass-nxt.sum()
        assert marginal[r <= 1/3].sum() <= 2*diff+1.e-11
        if diff*(1+worst_log) < 1.e-8:
            break
        p = nxt
        iterations += 1
        assert iterations < 128

    rho = marginal/mass
    law = p/mass
    independent = np.outer(rho, rho)
    B_check, _ = scale(B, rho)
    assert np.max(abs(B_check-law)) < 1.e-10
    ref, v = scale(K, rho)
    phi = -2*(rho@np.log(v))
    Z = rho@K@rho
    row_lower = 2*(rho@np.log(K@rho))-np.log(Z)
    assert row_lower-1.e-9 <= phi <= np.log(Z)+1.e-9
    assert abs(Z-1) <= 2*C*eps+1.e-9
    assert phi >= -14*C*eps-1.e-6
    kl = divergence(law, K*independent/Z)
    assert kl <= np.log(Z)-phi+np.sum((law-ref)*R)+1.e-9
    assert -1.e-10 <= kl
    assert cut(law-independent) <= (2*max(kl, 0.))**.5+4*C*eps+1.e-8
    assert cut(pair-np.outer(nu, nu)) <= cut(law-independent)+6*(1-mass)+1.e-8

    # A complete four-cut comparison. A is the normalized ordinary pair kernel.
    Y = rng.normal(size=(n, 5))
    A = np.exp(.1*Y@Y.T)
    Ap, _ = scale(A, nu)
    prod = np.outer(nu, nu)
    AB = (Ap/nu[:, None])@(pair/nu[:, None])
    gap = np.log(np.trace(AB@AB))
    assert -1.e-9 <= gap <= 2*(Ap/prod).max()**2*cut(pair-prod)+1.e-9
    return iterations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(53901)
    rows = [exercise(n, loss, rng) for n in (3, 4, 6, 8)
            for loss in (0, 1, 20, 100, 250) for _ in range(5)]
    assert max(rows) > 0
    print(json.dumps(dict(matrix_models=len(rows), trimmed=sum(k > 0 for k in rows),
                          max_rounds=max(rows), max_row_log_discount=250,
                          scope="floating point tests of the finite pair comparison"),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaBalance")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
