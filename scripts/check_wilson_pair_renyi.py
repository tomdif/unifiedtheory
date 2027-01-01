"""Replay the single-pair conditions. All threshold inequalities use rational bounds."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import factorial, lcm
import os
from pathlib import Path

import check_wilson_fractional_shifts as powers
from check_wilson_quarter_pair import spectral_basis

ROOT = Path(__file__).resolve().parents[1]
D = powers.D
Q = 10**10
HALF = F(3, 2)


def up_power(v, p):
    """Upper bound at a grid point, with final integer power verification."""
    y = v * D
    assert y.denominator == 1
    return F(powers.power(y.numerator, p), D)


def log_band(v):
    assert 0 <= v <= F(1, 10)
    # Alternating Taylor series for log(1+v).
    lower = sum((-1)**(j-1)*v**j/j for j in range(1, 15))
    return lower, lower + v**15/15


def gap(v, k):
    """Lower bound for k log(1+v) - log(1+v^k)."""
    assert 0 < v < 1 and k > 1
    return k*log_band(v)[0]-log_band(up_power(v, k))[1]


def retreat(v, k):
    """Pick a smaller box allowance and independently certify it."""
    target = gap(v, k)
    l, h = 0, int(v*Q)
    while h-l > 1:
        mid = (l+h)//2
        if HALF * log_band(F(mid, Q))[1] < target:
            l = mid
        else:
            h = mid
    assert l > 0
    return F(l, Q)


def row(r, alpha, extra, seed=3880000, rounded=False, chain=None):
    theta = 1-1/alpha
    order = 1+F(r-2, r)*theta
    assert r >= 4 and r % 2 == 0 and 1 < alpha < 2 and 1 < order < HALF
    k = F(729, 625) if rounded else order
    assert k <= order
    if rounded:
        assert order == F(7, 6) and (F(1, k)-F(1, order))*20412 == 4
    u = F(seed, 10**8)
    values = [u]
    if chain:
        values = list(map(F, chain)) + [u]
    else:
        for _ in range(3):
            values.insert(0, retreat(values[0], k))
    # Binary conversion on the starting cube plus three spatial exchanges.
    left = [log_band(extra)[1]/alpha] + [HALF*log_band(v)[1] for v in values[:-1]]
    margins = [gap(v, k)-a for v, a in zip(values, left)]
    assert len(margins) == 4 and min(margins) > 0
    # Smallest period divisible by r with a multiple of four at time s/order.
    step = lcm(r, (1/(4*order)).denominator)
    assert (F(step, order)/4).denominator == 1
    scale = 10**18
    margin = int(min(margins)*scale)
    assert margin > 0
    return {"observed_separation": "s/"+str(r), "alpha": str(alpha), "order": str(order),
            "used_order": str(k), "required_multiple": r if rounded else step,
            "minimum_side": 20412 if rounded else step, "moment_excess": str(extra),
            "allowances_e10": [int(x*Q) for x in values], "min_log_slack_e18": margin}


def table():
    rows = [row(4, HALF, F(".00375"), chain=(".00320", ".00658", ".01482")),
            row(4, HALF, F(".00375"), rounded=True)]
    records = json.loads((ROOT / "data/wilson_fractional_shifts.json").read_text())["rows"]
    integer = json.loads((ROOT / "data/wilson_fractional_integer.json").read_text())["rows"]
    rates = []
    for seed, excess, rate in [(3880000, ".00375", 8481591), (3800000, ".00372", 40180609),
                               (3521400, ".00356", 79973448), (3000000, ".00323", 129244183),
                               (2000000, ".00250", 211996289)]:
        rec, = (v for v in records if v["seed_e8"] == seed and v["aspect_min"] == "3/2")
        check, = (v for v in integer if v["seed_e8"] == seed and v["aspect"] == "3/2")
        assert check["first_power"] == rec["new_time_min"] == "2"
        assert rate*9 <= 7*rec["rate_e8"]["16"]
        assert rec["early_rate_e8"] >= 5801602
        if seed != 3880000:
            rows.append(row(4, HALF, F(excess), seed))
        rates.append({"seed_e8": seed, "moment_excess": str(F(excess)),
                      "rate_per_side_e8": rate, "integer_rate": str(F(7, 9*check["rate_denominator"]))})
    for alpha, excess in [(F(101, 100), "0.000000042"), (F(11, 10), ".000070"),
                          (F(5, 4), ".00079"), (F(4, 3), ".00156"), (F(7, 4), ".00832")]:
        rows.append(row(4, alpha, F(excess)))
    for r, e, h in [(6, ".00780", ".01679"), (8, ".01041", ".02220"),
                    (12, ".01343", ".02842"), (24, ".01686", ".03545"),
                    (60, ".01911", ".04007")]:
        rows.extend((row(r, HALF, F(e)), row(r, F(7, 4), F(h))))
    return rows, rates


def exponential_lower(x):
    return sum(F(x)**j/factorial(j) for j in range(42))


def exponential_upper(x):
    assert 0 < x < 42
    return exponential_lower(x) + x**42 / factorial(42) / (1-x/43)


def rough_clock():
    assert exponential_upper(F("6.9")) < 1000 < exponential_lower(F(7))
    assert exponential_lower(F(5)) > 100
    assert exponential_upper(F("3.17")) < 24
    assert exponential_upper(F("3.2")) < 25
    assert F(".010")*F(".007")**2/1000 < F("0.000001")
    assert 1/(1-F("0.000001")) < F("1.0001")
    assert F("3.08") * (1 + 3*F(".007") + F(".005")) < F("3.17")
    assert F(".010")*24*F("1.0001") < F(".25")
    assert F(".15") < F(".0388")/F("1.0388") * (1+F("3.2")/(1+F(".0015")*F("3.2")))
    assert F(".14") < F(".15")/(F("1.001")*(1+F(".0105")))
    assert F(".25") < F(".14")*F("1.9")/(F("1.001")*(1+F("1.9")*F(".0105")))
    assert F(".10904903")/HALF > F(".07269935")
    assert F(".0049")*2/(1-F(".000001")) < F(".010")
    assert F(".010")*F("6.9")**2/F(".0049") > 97
    return {"min_L": 1000, "min_s_over_L": 100, "coefficient": "1/100",
            "gain_over_old_above": 97, "rate": ".07269935"}


def labels():
    """Finite analogue of monotone density layers, coding and independent decoding."""
    n = 8
    atoms = list(range(n))
    base = [F(1, n)]*n
    # A predictor shared by the two regions. Two independent draws given it.
    distributions = [[F(1)+F((2*i-(n-1))*sign, n) for i in atoms] for sign in (1, -1)]
    conditional, decoders = [], {}
    for f in distributions:
        prob = {}
        old = [F(0)]*n
        for j in range(4):
            size = n // (2**j)
            cur = [min(f[i//size*size:(i//size+1)*size]) for i in atoms]
            for k in range(2**j):
                ids = list(range(k*size, (k+1)*size))
                key = (j, k)
                prob[key] = sum(base[i]*(cur[i]-old[i]) for i in ids)
                assert prob[key] >= 0
                decoders[key] = [F(int(i in ids), len(ids)) for i in atoms]
            old = cur
        assert sum(prob.values()) == 1
        assert all(sum(prob[l]*decoders[l][i] for l in prob) == f[i]*base[i] for i in atoms)
        conditional.append(prob)
    fine = [sum(f[i]*f[j] for f in distributions)*base[i]*base[j]/2
            for i, j in product(atoms, repeat=2)]
    events = 0
    for h in range(4):
        flag = (-1, -1)
        names = [key for key in decoders if key[0] <= h]+[flag]
        def encode(dist, key):
            if key == flag:
                return sum((v for k, v in dist.items() if k[0] > h), F(0))
            return dist[key]
        pr = {(a, b): sum(encode(w, a)*encode(w, b) for w in conditional)/2
              for a, b in product(names, repeat=2)}
        dec = dict(decoders)
        overflow = sum(pr[flag, b] for b in names)
        dec[flag] = [sum(w[l]*decoders[l][i] for w in conditional for l in w if l[0] > h)
                     /(2*overflow) for i in atoms] if overflow else base
        out = [sum(v*dec[a][i]*dec[b][j] for (a, b), v in pr.items())
               for i, j in product(atoms, repeat=2)]
        assert all(sum(out[i::n]) == sum(fine[i::n]) for i in atoms)
        assert sum(abs(a-b) for a, b in zip(out, fine))/2 <= 2*overflow - pr[flag, flag]
        events += 1
    return events


def reverse():
    # Use (2/3) log z(s/4) <= (2/3)(3584/15) exp(-gn), gn >= 11.
    a = F(2, 3)*F(3584, 15)/exponential_lower(11)
    assert a < log_band(F(".00267"))[0]
    src = json.loads((ROOT / "data/wilson_fractional_shifts.json").read_text())["rows"]
    parent, = (r for r in src if r["seed_e8"] == 6330000)
    assert parent["early_rate_e8"] == 8413863 and parent["aspect_min"] == "17/10"
    assert 896 % 28 == 0 and F(".08413863")*224 >= 11 * F("1.7")
    assert F(".05801602") * 100 >= F("5.8") and (36 * 100) % 60 == 0
    assert 56 < F(".19337")*exponential_lower(F("5.8"))
    assert F(1, 3)*F(".006") + F(4, 10000) < F(2, 3)*log_band(F(".00375"))[0]
    out = []
    for g in (F(".59162"), F(".00966")):
        s = 28
        while s*g < 44:
            s += 28
        out.append({"assumed_rate": str(g), "side_multiple_of_28": s})
    return out


def models():
    """Directed finite-matrix controls. They do not enter the rational table."""
    from flint import arb, arb_mat, ctx

    ctx.prec = 224

    def A(x):
        y = F(x)
        return arb(y.numerator) / y.denominator

    def test(weights, top, r, alpha):
        n = len(weights)
        proj = spectral_basis(weights)
        cells = list(product(range(n), repeat=2))
        eig = [F(1)] + [top*F(n-i, n-1) for i in range(1, n)]
        Z = sum(x**r for x in eig)
        assert Z > 1

        def K(j):
            return [sum(eig[i]**j*proj[i][c] for i in range(n)) for c in range(n*n)]

        pi = [v/Z for v in K(r)[::n+1]]
        null = [pi[i]*pi[j] for i, j in cells]
        raw = K(1)
        joint = [u*v/Z for u, v in zip(raw, K(r-1))]
        assert min(joint) > 0 and [sum(joint[i*n:(i+1)*n]) for i in range(n)] == pi
        m = [p/q for p, q in zip(joint, null)]
        theta = 1-1/alpha
        p = F(r)/(r-theta)
        k = 1+F(r-2, r)*theta
        q = r/k
        eta = (r-q)/(q-1)
        T = sum(A(x)**A(q) for x in eig)/A(Z)**A(1/k)
        B = sum(eig)
        edge = [A(u)/A(Z)**A(F(1, r))/A(w).sqrt() for u, w in zip(raw, null)]
        endpoint = 2-F(1, r)
        upper = sum(A(w)*A(u)**A(endpoint) for w, u in zip(null, m))
        assert upper < A(B)/A(Z)**A(F(1, r))
        stats["upper_moment"] += 1
        for cutoff in (None, F(1), F(9, 10)):
            kept = [min(u, cutoff) if cutoff is not None else u for u in m]
            mask = [x/y for x, y in zip(kept, m)]
            delta = 1-sum(u*v for u, v in zip(kept, null))
            b = [a*A(z) for a, z in zip(edge, mask)]
            M = sum(A(w)*A(u)**A(alpha) for w, u in zip(null, kept))
            # Matrix of the integral operator with pointwise-powered kernel in L2(pi).
            matrix = arb_mat(n, n, [A(w).sqrt()*u**A(p) for w, u in zip(null, b)])
            cycle = matrix**r
            J = sum(cycle[i, i] for i in range(n))
            C = sum(A(w)*u**A(p) for w, u in zip(null, b))
            I = sum(A(w)*A(v)*z**A(p*theta) for w, v, z in zip(null, kept, b))
            assert C**r < J and J < I and I < M**A(1/alpha)*C**A(theta)
            assert J < M**A(p/alpha)
            stats["cycle_bounds"] += 1
            if cutoff is None:
                assert delta == 0 and T**A(k) < M**A(1/alpha)
                stats["spectral_moment"] += 1
                if r == 4 and alpha == HALF:
                    assert T**14 < J**11 and J**11 < M**8
                    if M <= 1+A(".00375"):
                        assert (sum(A(v)**A(q) for v in eig)-1) < A(".00320")
                        stats["small_pair"] += 1
            else:
                assert 0 < delta < 1
                error = (A(delta)*A(B)**A(eta))**A(F(1, r))
                assert T**A(1/q) < M**A(1/(r*alpha)) + error
                stats["deletions"] += 1

    stats = Counter()
    for n in (2, 3, 5):
        for weights in (list(range(1, n+1)), [1]*(n-1)+[7]):
            for top in (F(1, 10), F(1, 3), F(11, 20), F(4, 5)):
                for r in (4, 6, 8):
                    for alpha in (F(11, 10), HALF, F(7, 4)):
                        test(weights, top, r, alpha)
    assert stats["small_pair"] > 0
    # Rank-one background with N equal excited quarter-transfer eigenvalues.
    N = 10**12
    a = F(1, 10**6)
    z = 1+N*a**4
    diag = (1+N*a)*(1+N*a**3)/z
    off = (1-a)*(1-a**3)/z
    moment = (A(diag)**A(HALF) + N*A(off)**A(HALF))/(N+1)
    assert N*a*a == 1 and (diag-1)**2/N > 1
    assert A("1.00099") < moment < A("1.00101")
    return dict(stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check only the Lean source and axiom list")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Checks require assertions")
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("PairRenyi",)
        replay.verify_lean(os.environ.copy())
        return
    rows, rates = table()
    print(json.dumps({"scope": "Conditional threshold arithmetic and finite models. No Wilson trajectory sampled.",
                      "rows": rows, "quarter_rates": rates, "pressure_examples": reverse(),
                      "rough_clock": rough_clock(), "label_cutoffs": labels(), "arb_controls": models()}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
