"""Small positive matrix tests for fixed cut marginals, all floating point."""
import argparse
import json
from math import log
import os

import numpy as np


def free_value(A, B, k):
    return log(np.trace(np.linalg.matrix_power(A @ B, 2*k)))/k


def balance(A, B, mu, k):
    # A and B use counting measure. The two endpoint factors in each
    # period absorb the single-site multipliers once at each vertex.
    u = np.zeros_like(mu)
    for _ in range(6000):
        v = np.exp(u)
        weighted = v[:, None]*A*v[None, :]
        hist = np.linalg.matrix_power(weighted @ B, 2*k)
        probs = np.diag(hist)/np.trace(hist)
        if np.max(abs(probs-mu)) < 2.e-13:
            return log(np.trace(hist))/k-4*(mu@u), v, probs
        u += np.log(mu/probs)/(4*k)
        u -= u@mu
    raise AssertionError("Marginal iteration did not converge")


def model(n, m, kind):
    rng = np.random.default_rng(n*100+m*10+kind)
    unit = np.eye(n)
    z = rng.uniform(.1, .9, size=n)
    W = np.outer(z, z)
    V = rng.uniform(0, .4, size=(n, n))
    V = W*(V@V.T/(2*n)+unit*(.2 if kind == 0 else .92))
    assert np.all(W >= V) and np.linalg.eigvalsh(V)[0] > 0
    # The entrywise log moment is convex. The zero step has rank one.
    b = 4.
    lam = np.linalg.eigvalsh(W + (np.cosh(b)-1)*V)[-1]
    def step(g):
        return (W+(np.cosh(g)-1)*V)/lam
    Q = step(b)
    A = np.linalg.matrix_power(Q, m-1)
    C = np.linalg.matrix_power(Q, m+1)
    H = np.linalg.matrix_power(Q, 2*m)
    z = np.trace(H)
    mu = np.diag(H)/z
    p = np.linalg.eigvalsh(H)/z
    assert p.min() > 0
    entropy = -p@np.log(p)
    edge = A*C/z
    assert np.max(abs(edge.sum(axis=0)-mu)) < 1.e-10
    AC = np.sqrt(mu[:, None]*mu[None, :])
    beta = np.sum(edge*np.log((A/AC)/(edge/(AC**2))))
    bound = 2*(mu@np.log(np.diag(A)/mu)-beta)
    trace_bound = 2*log(np.trace(A)*np.trace(C)/z)
    assert -1.e-8 <= bound <= trace_bound+1.e-8
    count = derivatives = positive_penalty = 0
    previous = [float("-inf")]*4
    for g in (0., .25, .5, 1., 1.5, 2.5, b):
        B = step(g)
        values = []
        for j, k in enumerate((1, 2, 4, 8)):
            value, v, probs = balance(A, B, mu, k)
            assert value <= free_value(A, B, k)+1.e-9
            if g == b:
                full_lower = log(z)-(1-1/k)*entropy
                assert value >= full_lower-1.e-8
            if k == 1:
                short = value
            else:
                contrast = short-value
                assert -1.e-8 <= contrast <= bound+1.e-8
                assert values[-1] >= value-1.e-8
                if g == 0.:
                    assert abs(contrast) < 1.e-8
                if g == b:
                    exact = log(z)-free_value(A, B, k)
                    assert exact-1.e-8 <= contrast <= (1-1/k)*entropy+1.e-8
                    positive_penalty += int(contrast > exact+1.e-7)
                count += 1
            values.append(value)
            weighted = v[:, None]*A*v[None, :]
            block = weighted @ B
            db = (np.sinh(g)/lam)*V
            score = 2*np.trace(np.linalg.matrix_power(block, 2*k-1) @ weighted @ db)
            score /= np.trace(np.linalg.matrix_power(block, 2*k))
            assert score >= previous[j]-1.e-8
            previous[j] = score
            if g in (.5, 1.5):
                h = 1.e-5
                plus = balance(A, step(g+h), mu, k)[0]
                minus = balance(A, step(g-h), mu, k)[0]
                assert abs((plus-minus)/(2*h)-score) < 1.e-7
                derivatives += 1
    return count, derivatives, positive_penalty


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [model(n, m, j) for n in (2, 3, 5) for m in (2, 3) for j in (0, 1)]
    assert sum(row[2] for row in rows) > 0
    print(json.dumps({"matrix_models": len(rows), "contrast_checks": sum(r[0] for r in rows),
                      "finite_difference_checks": sum(r[1] for r in rows),
                      "positive_penalties": sum(r[2] for r in rows)},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
