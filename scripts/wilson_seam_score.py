#!/usr/bin/env python3
"""Finite checks for WILSON_SEAM_SCORE.md using a positive two-state transfer.

The toy transfer tests integer seam positions, conditional scores, the
overlap identities and rigorous quadrature. It is not a Wilson estimate.
"""
import argparse
from itertools import product
import json
from pathlib import Path

from flint import arb as A, arb_mat, ctx

if not __debug__:
    raise RuntimeError("Run without -O to check every inequality")

RECORD = Path(__file__).resolve().parents[1] / "data/wilson_seam_score.json"
DEN = 10**9
PAIRS = list(product((-1, 1), repeat=2))
SWAP = [PAIRS.index((y, x)) for x, y in PAIRS]
INDICES = list(product(range(4), repeat=2))
PANELS = 128


def up(x):
    return int((x * DEN).upper().ceil().unique_fmpz())


def trace(matrix):
    return sum(matrix[i, i] for i in range(matrix.nrows()))


def equal(x, y):
    # Analytic identities are proved in the note. Check enclosure overlap here.
    error = x - y
    assert error.contains(0) and abs(error) < A(1)/10**25


def pair_matrix(beta, t, order=0):
    result = arb_mat(4, 4)
    for i, j in INDICES:
        x, y = PAIRS[i]
        z, w = PAIRS[j]
        score = -beta*(x-y)*(z-w)
        power = [A(1), score, score**2][order]
        result[i, j] = (beta*(x*z+y*w) + t*score).exp() * power
    return result


def experiment(q):
    a, c = (q-1)//2, q-1-(q-1)//2
    assert 2*a+1 + 2*c+1 == 2*q and abs(2*a-2*c) <= 2
    beta = (A(3)/2).log()
    lam = A(1)/2
    cap = 4*beta
    one = arb_mat([[(beta*x*y).exp() for x in (-1, 1)] for y in (-1, 1)])
    two = pair_matrix(beta, A(0))
    left, right = two**a, two**c
    z = trace(one**(2*q))
    cost = -(trace(one**(4*q)) / z**2).log()/2
    assert cost > 0

    def read(t):
        b = pair_matrix(beta, t)
        db = pair_matrix(beta, t, 1)
        ddb = pair_matrix(beta, t, 2)
        amp = left*b*right
        deriv = left*db*right
        second = left*ddb*right
        other = left*pair_matrix(beta, 1-t)*right
        for i, j in INDICES:
            assert amp[i, j] > 0
            equal(amp[SWAP[i], j], other[i, j])
        norm = sum(amp[k]**2 for k in INDICES)
        cross = sum(amp[k]*other[k] for k in INDICES)
        ring = two**(2*c)
        back = two**(2*a)
        equal(norm, trace(b*ring*b*back))
        raw = trace(db*ring*b*back)/norm
        mu = [amp[k]**2/norm for k in INDICES]
        rho = [amp[k]*other[k]/cross for k in INDICES]
        score = [deriv[k]/amp[k] - raw for k in INDICES]
        equal(sum(x*s for x, s in zip(mu, score)), A(0))
        value = -(cross/norm).log()
        equal(sum(y*(y/x).log() for x, y in zip(mu, rho)), value)
        equal(sum(y*y/x for x, y in zip(mu, rho)), (2*value).exp())
        rate = 2*sum(deriv[k]*other[k] for k in INDICES)/cross - 2*raw
        equal(rate, 2*sum(y*s for y, s in zip(rho, score)))
        variance = sum(x*s*s for x, s in zip(mu, score))
        equal(variance, trace(db*ring*db*back)/norm - (raw*raw))
        h2 = 2*sum(deriv[k]*deriv[k] + amp[k]*second[k] for k in INDICES)/norm - 4*(raw*raw)
        assert h2 < 4*cap**2 and h2 > 4*variance
        log_moment = sum(x*(lam*s).exp() for x, s in zip(mu, score)).log()
        # An upper bound using both signs for the positive fourth moment.
        norm4 = sum(x*s*s*s*s for x, s in zip(mu, score)).sqrt().sqrt()
        return value, (norm/z**2).log(), log_moment, norm4, rate

    start, h0, _, _, _ = read(A(0))
    finish, half, _, _, _ = read(A(1)/2)
    equal(start, 2*cost)
    equal(h0, A(0))
    equal(finish, A(0))
    assert half < 0
    delta = A(1)/(2*PANELS)
    mgf_total, fourth_total = A(0), A(0)
    for i in range(PANELS):
        t = (i + A(1)/2)*delta
        loss, _, mgf, fourth, rate = read(t)
        assert rate < 2*(loss+mgf)/lam
        assert rate < 2*(loss/2).exp()*fourth
        mgf_total += mgf*delta
        fourth_total += fourth*delta
    # Midpoint quadrature on length 1/2 with a uniform derivative bound.
    mgf_bound = mgf_total + (4*cap + 2*lam*cap**2)*delta/8
    fourth_bound = fourth_total + 4*cap**2*delta/8
    assert 0 < fourth_bound < 1
    kl_cost = (1/lam).exp() * mgf_bound / lam
    fourth_cost = -(1-fourth_bound).log()
    assert 0 < cost < kl_cost and cost < fourth_cost
    assert cost < -(A(2).exp()/2)*half
    return dict(n=4*q, short_ring=2*q, offsets=[a, c],
                spacings=[2*a+1, 2*c+1], cut_cost_upper=up(cost),
                log_moment_integral_upper=up(mgf_bound),
                positive_l4_integral_upper=up(fourth_bound),
                entropy_cost_upper=up(kl_cost), fourth_cost_upper=up(fourth_cost))


def main():
    ctx.prec = 192
    rows = [experiment(q) for q in (2, 3, 4, 5)]
    return dict(denominator=DEN, model="two-state positive transfer, beta=log(3/2)",
                quadrature_panels=PANELS, moment_order=4, lambda_value="1/2", examples=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="also regenerate the record")
    params = parser.parse_args()
    text = json.dumps(main(), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if params.write:
        RECORD.write_text(text)
    print(text, end="")
