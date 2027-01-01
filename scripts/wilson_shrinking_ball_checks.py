"""Checks for a shrinking Wilson ball, including a non-Wilson counterexample."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_shrinking_ball_checks.json"


def conditional_pair(rho, a, b):
    """Exact probability and the two conditional residuals on a correlated sign pair."""
    states = list(product([-1, 1], repeat=2))
    p = [Q(1 + rho*x*y, 4) for x, y in states]
    h = [Q(x+y, 2) for x, y in states]

    def residual(f, i):
        return [f[k] - sum(2*p[j]*f[j] for j in range(4)
                if states[k][1-i] == states[j][1-i]) for k in range(4)]

    def inner(f, g):
        return sum(px*x*y for px, x, y in zip(p, f, g))

    def apply(f):
        return [a*x+b*y for x, y in zip(residual(f, 0), residual(f, 1))]

    assert sum(p) == 1 and min(p) > 0
    eps = (1-rho**2)/4
    rx, ry = residual(h, 0), residual(h, 1)
    assert inner(rx, rx) == inner(ry, ry) == eps
    assert inner(rx, ry) == -rho*eps
    assert all(x+y == (1-rho)*f for x, y, f in zip(rx, ry, h))
    det = 1+a+b+(1-rho**2)*a*b
    g = [((1+(1+rho)*b)*x+(1+(1+rho)*a)*y)/(2*det) for x, y in states]
    ag = apply(g)
    assert [x+y for x, y in zip(g, ag)] == h
    response = inner(h, ag)
    w, square = inner(h, apply(h)), inner(apply(h), apply(h))
    assert w == eps*(a+b)
    assert square == eps*(a*a+b*b-2*rho*a*b)
    assert response == eps*(a+b+2*(1+rho)*a*b)/det
    assert square-3*w+4*response >= 0
    assert w-response == eps*((a-b)**2 + 2*(1-rho)*a*b
                              + (1-rho**2)*(a+b)*a*b)/det
    return w, square, response


def collar_change(counts):
    ambient, ref = [Q(7, 10), Q(1, 10), Q(1, 5)], [Q(1, 5), Q(1, 2), Q(3, 10)]
    laws = [Q(3, 5), Q(-1, 2), Q(8, 9)]
    for a, b in product(map(Q, [0, 1, 4, 17]), repeat=2):
        obs = [conditional_pair(rho, a, b) for rho in laws]
        for col in zip(*obs):
            before = sum(p*x for p, x in zip(ambient, col))
            after = sum(q*(p/q)*x for p, q, x in zip(ambient, ref, col))
            assert before == after
            counts["exact_collar_tilts"] += 1
    wrong = sum(q*(p/q)**2 for p, q in zip(ambient, ref))
    assert wrong != 1
    counts["full_likelihood_in_place_of_square_root_rejected"] += 1


def ball(radius, counts):
    # s(x) is R^2 p(x/R), v is twice the corresponding link value.
    side = 2*radius+7
    ix = np.arange(side, dtype=np.int64) - side//2
    radii = sum(x**2 for x in np.ix_(ix, ix, ix, ix))
    s = np.maximum(radius**2-radii, 0)
    v = s+np.roll(s, -1, axis=0)
    w = np.roll(v, -1, axis=1)
    total = int(s.sum())
    diag, opp = int((v*v).sum()), int((v*w).sum())
    adj = int((v*(s+np.roll(s, -1, axis=1))).sum())
    tau = Q(diag-opp, 2*opp)
    assert int(v.sum()) == int(w.sum()) == 2*total
    assert (1+tau)*opp == adj == Q(diag+opp, 2)
    assert tau > 0
    counts["exact_endpoint_overlap_profiles"] += 1

    for shift, direction in [((1, 1, 0, 0), 0), ((2, 0, 0, 0), 0),
                             ((0, 0, 2, 0), 1), ((0, 0, 1, 0), 1)]:
        p2 = np.roll(s+np.roll(s, -1, axis=direction), shift, axis=(0, 1, 2, 3))
        loss = adj-(1+tau*int(direction == 0))*int((v*p2).sum())
        assert loss >= 0
        # A deliberately partial set of translations must give a smaller credit.
        inside = int(v[:side//2].sum())
        assert 0 < inside < 2*total
        assert loss*Q(inside, 2*total) < loss
        counts["partial_pair_credits"] += 1

    # At R=sqrt(d), a finite illustration of R/d -> 0.
    d = radius**2
    rho = 1-Q(1, d**2)
    pairs, multiplicities = np.unique(np.stack((v, w), axis=-1).reshape((-1, 2)),
                                      axis=0, return_counts=True)
    agg = [0, 0, 0]
    for (a, b), m in zip(pairs.tolist(), multiplicities.tolist()):
        values = conditional_pair(rho, Q(a, 2), Q(b, 2))
        agg = [x+m*y for x, y in zip(agg, values)]
        counts["exact_weighted_pair_resolvents"] += 1
    energy, square, response = agg
    assert energy == (1-rho**2)*total/2
    assert square/energy == (diag-rho*opp)/(4*total)
    assert 2*response > energy
    return {"R": radius, "d": d, "D_over_W": round(float(response/energy), 8),
            "X_over_W": round(float(square/energy), 8),
            "Y_over_W": round(float((square-3*energy+4*response)/energy), 8)}


def scalars(counts):
    for theta, gamma, near, far, t, y in product(
            [Q(1, 10), Q(1, 2), Q(1)], [Q(0), Q(3, 10), Q(9, 10)],
            [0, 1, 3], [0, 2], [0, 1], [0, 4]):
        width, bonus = Q(12), Q(2, 9)
        square = width+bonus-t-near-far
        response = (y-square+3*width)/4
        lhs = 4*response-2*width-(1-theta)*(t+far+y)-gamma*near
        assert lhs == (1-gamma)*near+theta*(t+far+y)-bonus
        counts["retained_cost_decompositions"] += 1
    for c, e, u, ell in product([Q(1, 2), Q(1), Q(3)], [Q(0), Q(1, 4), Q(1)],
                                 [Q(0), Q(2), Q(7)], [Q(1, 4), Q(1, 16), Q(1, 100)]):
        d, i = Q(2400), Q(5, 3)
        rsq = c*c*d*d*ell
        scale = i*c**6*d**4*ell**4
        assert i*rsq**3*e/d**2*ell == scale*e
        assert i*rsq**4*u/(2*d**4) == scale*c*c*u/2
        counts["physical_normalizations"] += 1
    assert Q(4, 3)*Q(14, 15) == Q(56, 45)
    assert Q(56, 45)*Q(7, 10) == Q(14, 15)**2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    scalars(counts)
    collar_change(counts)
    table = [ball(r, counts) for r in (2, 3, 5, 8, 12)]
    assert table[-1]["D_over_W"] > 0.95
    result = {"counts": counts, "independent_sign_pairs": table,
              "scope": "Finite checks and a non-Wilson negative control. No continuum conclusion."}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
