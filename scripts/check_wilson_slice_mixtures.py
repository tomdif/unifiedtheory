"""Finite matrix diagnostics for the moving slice marginals. No Wilson data."""
import argparse
import json
from math import log
import os

import numpy as np

from check_wilson_fixed_slice_marginals import balance, free_value

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def segment(A, B, m1, mk, j):
    delta = mk-m1

    def solve(t):
        mu = m1+t*delta
        val, v, probs = balance(A, B, mu, j)
        assert np.max(abs(probs-mu)) < 1.e-11
        return val, -4*(delta@np.log(v)), v, mu, t

    left = solve(0.)
    if left[1] <= 1.e-13:
        return left
    right = solve(1.)
    if right[1] >= -1.e-13:
        return right
    for _ in range(36):
        mid = solve((left[4]+right[4])/2)
        if mid[1] < 0:
            right = mid
        else:
            left = mid
    assert abs(mid[1]) < 1.e-10
    return mid


def pair(A, mu):
    # Solve both endpoint constraints by symmetric scaling of the matrix.
    v = np.sqrt(mu)
    for _ in range(300):
        xi = v[:, None]*A*v[None, :]
        marginal = xi.sum(axis=1)
        if np.max(abs(marginal-mu)) < 2.e-14:
            break
        v *= np.sqrt(mu/marginal)
    else:
        raise AssertionError("Pair scaling failed")
    scale = v/np.sqrt(mu)
    mat = scale[:, None]*A*scale[None, :]
    assert abs(np.linalg.eigvalsh(mat)[-1]-1.) < 1.e-9
    return -2*(mu@np.log(scale)), xi


def run(n, m, seed, k):
    rng = np.random.default_rng(100*n+10*m+seed)
    z = rng.uniform(.7, 1., n)
    W = np.outer(z, z)
    R = rng.uniform(0., .2, (n, n))
    V = W*(R@R.T/n+np.diag(rng.uniform(.50, .95, n)))
    assert np.all(V < W) and np.linalg.eigvalsh(V)[0] > 0
    b, N = 5., 2*m
    lam = np.linalg.eigvalsh(W+(np.cosh(b)-1)*V)[-1]

    def step(g):
        return (W+(np.cosh(g)-1)*V)/lam

    Q = step(b)
    power = lambda r: np.linalg.matrix_power(Q, r)
    A = power(m-1)
    m1 = np.diag(power(N))/np.trace(power(N))
    mk = np.diag(power(k*N))/np.trace(power(k*N))
    q = np.linalg.eigvalsh(Q)
    assert q[0] > 0 and abs(q[-1]-1) < 1.e-12
    Y = lambda t: log(np.sum(q**t))
    p = q**N/np.sum(q**N)
    e, H = -p@np.log(q), -p@np.log(p)
    const = Y(N-2)+(N-2)*e
    p2 = q**(N-2)/np.sum(q**(N-2))
    assert abs(const-H-p@np.log(p/p2)) < 1.e-10
    assert -1.e-10 <= const-H <= 4*np.exp(Y(m)-Y(N))/(m-2)**2+1.e-10

    phi, xi = pair(power(m), m1)
    opposite = power(m)**2/np.trace(power(N))
    assert np.max(abs(opposite.sum(axis=1)-m1)) < 1.e-11
    cost = np.sum(xi*np.log(xi/np.outer(m1, m1)))+np.sum(xi*np.log(xi/opposite))
    assert abs(cost-(Y(N)-2*phi)) < 1.e-10
    assert Y(N)-1.e-10 <= cost <= H+1.e-10
    assert phi <= pair(A, m1)[0]+1.e-10

    positive_penalty = balance(A, Q, m1, k)[0] < free_value(A, Q, k)-1.e-7
    interior = derivatives = checks = 0
    previous = {1: -np.inf, k: -np.inf}
    for g in (0., 1., 2.5, 3.5, 4., 4.7, b):
        B = step(g)
        for j in (1, k):
            value, _, v, mu, t = segment(A, B, m1, mk, j)
            interior += int(1.e-4 < t < 1-1.e-4)
            assert value <= free_value(A, B, j)+1.e-9
            if g == b:
                assert abs(value-free_value(A, B, j)) < 1.e-9
            if j == 1:
                f, nu = value, mu
            blk = (v[:, None]*A*v[None, :])@B
            db = v[:, None]*A*v[None, :]@(np.sinh(g)*V/lam)
            score = 2*np.trace(np.linalg.matrix_power(blk, 2*j-1)@db)
            score /= np.trace(np.linalg.matrix_power(blk, 2*j))
            assert previous[j] <= score+1.e-8
            previous[j] = score
            if g in (2.5, 4.7) or 1.e-4 < t < 1-1.e-4:
                h = 1.e-5
                num = (segment(A, step(g+h), m1, mk, j)[0] -
                       segment(A, step(g-h), m1, mk, j)[0])/(2*h)
                assert abs(score-num) < 1.e-6
                derivatives += 1
        fixed = balance(A, B, nu, k)[0]
        edge_bound = Y(N-2)-2*pair(A, nu)[0]
        assert -1.e-9 <= f-value <= f-fixed+1.e-9
        assert f-fixed <= edge_bound+1.e-9 <= const+2.e-9
        if g == b:
            assert abs(f-value-(Y(N)-Y(k*N)/k)) < 1.e-9
        if not g:
            assert abs(f-value) < 1.e-9
        checks += 1
    return int(positive_penalty), interior, derivatives, checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [run(n, m, seed, k) for n in (2, 3, 5) for m in (3, 5)
            for seed in range(3) for k in (2, 4)]
    assert sum(r[0] for r in rows) > 0
    print(json.dumps({"matrix_repeat_settings": len(rows),
                      "old_positive_penalties_over_1e-7": sum(r[0] for r in rows),
                      "new_penalties_over_1e-9": 0,
                      "interior_optima": sum(r[1] for r in rows),
                      "derivative_checks": sum(r[2] for r in rows),
                      "contrasts": sum(r[3] for r in rows)},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
