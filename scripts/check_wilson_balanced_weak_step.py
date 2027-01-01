"""Exact rate and repeated-slot checks, plus finite positive-kernel tests."""
import argparse
from fractions import Fraction as R
import json
from math import factorial
import os

import numpy as np
from check_wilson_replica_balance import cut, scale

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rates():
    rows = []
    for beta in (R(1, 80), R(19, 1000), R(57, 2000), R(4, 125)):
        a = -R(3, 8)+beta/4
        assert (16**2)*8 < 64**2
        assert 4*a+R(3, 2) == beta
        six = 6*a+R(17, 8)+beta
        rem = 10*a+3+beta
        assert six <= -R(9, 200) and rem <= -R(319, 500)
        rows.append(dict(beta=str(beta), cutoff=str(a), sixth=str(six), tenth=str(rem)))
    for u, h, j in (("0.10330", "0.30598", "0.09362"), ("0.097382", "0.29789", "0.08874")):
        assert max(R(h)**2, R(j))*(1+R(u)) < R(u)
    return rows


def heat(k, j, variance):
    return R(factorial(k), factorial(k-2*j)*factorial(j))*(variance/2)**j


def inverse():
    # Coefficients of the one-coordinate identity for every monomial.
    # Tensor products cover polynomials in all distinct link coordinates.
    count = 0
    for b in (R(1), R(5, 2), R(21), R(401)):
        r, tau = (b+2)/b, 1/(b+2)
        assert r*tau == 1/b
        for k in range(17):
            for s in range(k//2+1):
                coef = sum(heat(k, j, -tau)*heat(k-2*j, s-j, tau)
                           for j in range(s+1))*r**k/r**(k-2*s)
                assert coef == int(s == 0)
                count += 1
    return count


def exercise(n, rare, rng):
    raw = rng.uniform(.02, 1., (n, n))
    if rare:
        raw[0] *= .001
    raw = raw@raw.T
    lam, U = np.linalg.eigh(raw)
    q = np.maximum(lam, 0.)/lam[-1]
    # N=4, m=2. Use positive powers rather than negative powers of Q.
    z = sum(q**4)
    p = q**4/z
    mu = (U**2)@p
    phi = U/np.sqrt(mu[:, None])
    H, J = [(phi*w)@phi.T for w in (np.sqrt(p), p)]
    tol = 1.e-8
    assert np.max(abs((H*mu)@H-J)) < tol
    assert np.max(abs(J.diagonal()-1)) < tol
    assert np.min(J) >= -tol and np.max(J) <= 1+tol
    assert mu@J@mu <= 1/z+tol
    assert np.max(abs(phi*np.sqrt(p))) <= 1+tol
    for g in (0., .02, .4, 2.5):
        X = rng.normal(size=(n, 3))
        pair, _ = scale(np.exp(g*X@X.T/4), mu)
        centered = pair-np.outer(mu, mu)
        delta = cut(centered)
        a = np.diag(phi.T@centered@phi)
        assert min(a) >= -tol and max(a) <= 1+tol
        assert max(p*a) <= delta+tol
        for power, obs, val in ((.25, H, np.sqrt(p)), (.75, J, p)):
            f = np.sum(centered*obs)
            assert abs(f-a@val) < tol
            assert -tol <= f <= delta**power*q.sum()+tol
        signs = (2/np.pi)*np.arcsin(np.clip(J, 0., 1.))
        assert np.max(signs-J) < tol
        assert -tol <= np.sum(centered*signs) <= delta+tol
        err = np.sum(pair*(1-J))
        assert np.sum(pair*(1-signs)) <= np.sqrt(max(0., err))+tol
        assert np.sum(centered*signs) >= (z-1)/z-np.sqrt(max(0., err))-tol


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(5404)
    runs = 0
    for n in range(2, 9):
        for rare in (False, True):
            for _ in range(6):
                exercise(n, rare, rng)
                runs += 4
    result = dict(rates=rates(), inverse_coefficients=inverse(),
                  finite_pairs=runs, rare_marginal_pairs=runs//2,
                  allowed_signed_changes=["0.09362", "0.08874"])
    print(json.dumps(result, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaMoments", "ContinuumAudit", "ReplicaBalance", "BalancedWeakStep")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
