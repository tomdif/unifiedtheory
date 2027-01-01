"""Checks for an additive gauge control, not a Wilson counterexample."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import exp, expm1
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_gauge_network_test.json"


def shifted(x, j, h):
    return tuple((v+(i == j)) % h for i, v in enumerate(x))


def plaquettes(count):
    length = 4
    points = list(product(range(length), repeat=4))
    eye = np.eye(4, dtype=int)
    field = np.random.default_rng(227).normal(size=(length,)*4)
    for m in range(4):
        active = [i for i in range(4) if i != m]
        for sig in product((-1, 1), repeat=3):
            diag = Counter()
            signs = dict(zip(active, sig))
            for x in points:
                for i, j in combinations(range(4), 2):
                    s = {a: signs[a]*(-1)**x[a] for a in active}
                    if m in (i, j):
                        w = 1+s[j if i == m else i]/4
                    else:
                        w = 1-(s[i]+s[j])/8
                    assert .75 <= w <= 1.25
                    y, z = shifted(x, i, length), shifted(x, j, length)
                    faces = [(x, i), (y, j), (z, i), (x, j)]
                    curl = np.zeros(4, dtype=int)
                    grad = 0.
                    for a, (p, k) in zip((1, 1, -1, -1), faces):
                        diag[p, k] += w
                        grad += a*(field[shifted(p, k, length)]-field[p])
                        curl += a*eye[k]
                    assert np.max(abs(curl)) == 0 and abs(grad) < 1e-12
                    count["curl_rows"] += 1
            assert len(diag) == 4*length**4 and set(diag.values()) == {6}
            count["diagonal_entries"] += len(diag)


def projections(count):
    # Gram of three projections of exp(i Y), in the order I,P_i,P_j.
    for t in (.01, .1, .25, .45):
        a = t*t
        for r in (-1.25/6, -1/6, -.75/6, 0., 1.):
            g = .5*(-expm1(-a))**2 + .5*exp(-2*a)*expm1(a*r)
            wt = [1., exp(-a/2), exp(-a/2)]
            cov = np.array([[0, 0, 0], [0, 1, r], [0, r, 1]])
            norms = np.diag(cov)
            gram = np.outer(wt, wt)*np.exp(-a*(norms[:, None]+norms-2*cov)/2)
            val = np.array([1, -1, 0])@gram@np.array([1, 0, -1])/2
            assert abs(g-val) < 1e-14
            assert abs(g/(-expm1(-a)/2)-r) <= 4*a
            count["residual_covariances"] += 1


def trial(radius, delta):
    # Sum over t, x, y^2+z^2. Average the three independent signs
    # analytically and use symmetry for the three transverse directions.
    r = radius
    v = np.arange(-r-1, r+2)
    m = np.bincount((v[:, None]**2+v**2).ravel(), minlength=r*r+1)[:r*r+1]
    ss = np.nonzero(m)[0]
    mult = m[ss]
    x = v[:, None]
    norm = x*x+ss
    total = penalty = curl = raw = 0.
    for t in range(-r, r):
        a = (np.maximum(0, r*r-norm-t*t)+np.maximum(0, r*r-norm-(t+1)**2))/2
        inside = (norm+t*t <= (r-3)**2).astype(float)
        # r_j(x)=-(-1)^x_j x_j times the interior indicator
        dx = np.diff(a, axis=0)
        flip = (x*inside)[1:]+(x*inside)[:-1]
        others = ss*np.diff(inside, axis=0)**2
        total += (a*mult).sum()
        penalty += (delta**2*inside*norm/np.maximum(a, 1)*mult).sum()
        raw += (dx**2*mult).sum()/2
        curl += ((dx**2+delta**2*(flip**2+others+2*dx*flip))*mult).sum()/2
    # In units of sum(a), the trial residuals 1/2 q_i Q_i h give
    # 4D/w - 2 >= 1 - penalty/total - curl/total + O(R^6/d^6).
    return dict(radius=r, delta=delta, raw_ratio=round(raw/total, 9),
                penalty=round(penalty/total, 9), corrected_ratio=round(curl/total, 9),
                leading_excess=round(1-(penalty+curl)/total, 9),
                limiting_excess=delta**2)


def explicit(radius, delta):
    r = radius
    grid = np.ogrid[tuple(slice(-r-1, r+2) for _ in range(4))]
    a2 = sum(x**2 for x in grid)
    p = np.maximum(0., r*r-a2)
    a = (p+np.roll(p, -1, axis=0))/2
    mask = a2 <= (r-3)**2
    total = a.sum()
    scores = []
    for sig in product((-1, 1), repeat=3):
        s = [sig[i-1]*(1-2*(grid[i] % 2)) for i in (1, 2, 3)]
        q = a-delta*mask*sum(u*x for u, x in zip(s, grid[1:]))
        assert not np.any(q[a == 0])
        penalty = (((q-a)**2)/np.maximum(1., a)).sum()
        energy = sum(((1+delta*u)*(np.roll(q, -1, axis=i)-q)**2).sum()/6
                     for i, u in enumerate(s, 1))
        scores.append(1-(penalty+energy)/total)
    return np.mean(scores)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    plaquettes(counts)
    projections(counts)
    for radius in (5, 8):
        for delta in (0., .125, .25):
            assert abs(explicit(radius, delta)-trial(radius, delta)["leading_excess"]) < 1e-8
            counts["explicit_sign_averages"] += 1
    records = [trial(r, .25) for r in (8, 16, 32, 64)]
    assert records[-1]["leading_excess"] > .04
    out = {"scope": "Additive gauge example only. Leading variational term, not a Wilson measurement.",
           "counts": counts, "trials": records}
    record = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
