#!/usr/bin/env python3
"""Small deterministic checks for WILSON_SWAP_COUPLING.md."""
import argparse
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
import json
from math import comb, factorial, sqrt
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")

TOL = D("1e-44")


def close(x, y):
    assert abs(x - y) < TOL, (x, y)


def swap_score(q, r):
    # Pair indices are 2*x+y. Enumerate the mixture draw in (4).
    affinity = D(0)
    mean = D(0)
    for x, y, u, v in product(range(2), repeat=4):
        f, g = q[2*x+y]*r[2*u+v], q[2*x+v]*r[2*u+y]
        score = 2*(f*g).sqrt()/(f+g)
        assert 0 <= score <= 1+TOL
        mean += (f+g)/2*score
        affinity += (f*g).sqrt()
    close(mean, affinity)
    return mean


def mixtures():
    scores = {}
    pairs = 0
    for noise in (D("0.125"), D("0.25"), D("0.375")):
        # Latent fair bit. Each observed bit flips independently given it.
        row = (1-noise, noise)
        kernel = [a*b for a in row for b in row]
        reverse = kernel[::-1]

        def mix(k, m):
            return [(k*x+(m-k)*y)/m for x, y in zip(kernel, reverse)]

        q = mix(1, 2)
        purity = swap_score(q, q)
        close(purity, 1-2*((q[0]*q[3]).sqrt()-(q[1]*q[2]).sqrt())**2)
        assert purity < 1
        # Reusing one input for both empirical factors would give 1 at M=1.
        close(swap_score(kernel, kernel), D(1))
        j = sum((u*u+v*v)/(2*w) for u, v, w in zip(kernel, reverse, q))
        assert 1 < j <= 4*max(kernel)
        earlier = D(0)
        values = {}
        for m in range(1, 9):
            averaged = D(0)
            for k, l in product(range(m+1), repeat=2):
                weight = D(comb(m, k)*comb(m, l))/4**m
                averaged += weight*swap_score(mix(k, m), mix(l, m))
                pairs += 1
            assert earlier < averaged < purity
            assert purity - averaged <= 2*(2*(j-1)/m).sqrt()
            if m == 1:
                # For the identity coupling the two second-bit overlaps multiply.
                close(averaged, (1+4*noise*(1-noise))/2)
            earlier = averaged
            if m in (1, 2, 4, 8):
                values[str(m)] = format(averaged, ".12f")
        values["purity"] = format(purity, ".12f")
        scores[str(noise)] = values
    return {"batch_count_pairs": pairs, "expected_scores_by_flip_probability": scores}


def log_z(t_squared):
    # Series for log Z_1(sqrt(t_squared)).
    term = total = D(1)
    for j in range(1, 200):
        term *= t_squared/(4*j*(j+1))
        total += term
        if term < D("1e-55"):
            return total.ln()
    raise AssertionError("Series cutoff reached")


def fields():
    count = 0
    same_radius = 0
    for a, b in product(map(D, ("0", "0.5", "4", "9", "30")), repeat=2):
        for t in map(D, ("-1", "-0.75", "0", "0.6", "1")):
            diff2 = a*a+b*b-2*t*a*b
            mid2 = (a*a+b*b+2*t*a*b)/4
            loss = (log_z(a*a)+log_z(b*b))/2-log_z(mid2)
            assert -TOL <= loss <= diff2/32+TOL
            count += 1
            if a == b:
                assert loss <= log_z(a*a)*(1-t)/2+TOL
                same_radius += 1
    return {"midpoint_losses": count, "equal_radius_chords": same_radius}


def mul(x, y):
    a, b, c, d = x
    w, u, v, t = y
    return (a*w-b*u-c*v-d*t, a*u+b*w+c*t-d*v,
            a*v-b*t+c*w+d*u, a*t+b*v-c*u+d*w)


def inv(x):
    a, b, c, d = x
    return (a, -b, -c, -d)


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def distance(x, y):
    return sqrt(sum((u-v)**2 for u, v in zip(x, y)))


def staples():
    # A periodic (4,8,8,8) Wilson stencil. All link and plaquette operations
    # are dyadic, exact in binary floating point on these small examples.
    shape = (4, 8, 8, 8)
    units = list(product((-0.5, 0.5), repeat=4))
    units += [tuple(s*int(i == j) for i in range(4))
              for j in range(4) for s in (-1, 1)]
    rng = Random(20261221)
    sites = list(product(*(range(k) for k in shape)))
    old, other, fresh = [
        {(x, i): rng.choice(units) for x in sites for i in range(4)}
        for _ in range(3)
    ]

    def shift(x, i, sign=1):
        y = list(x)
        y[i] = (y[i]+sign) % shape[i]
        return tuple(y)

    tests = 0
    edges = 0
    for time, space, i in product((0, 2), ((0, 0, 0), (3, 0, 7),
                                          (1, 2, 3), (7, 7, 7)), (1, 2, 3)):
        x = (time,) + space
        fields = []
        mismatches = []
        for source in (old, other):
            def read(y, j):
                # Shared proposal prefix within the current cut.
                if j and y[0] == time and (y, j) < (x, i):
                    return fresh[y, j]
                if source is old:
                    mismatches.append(distance(old[y, j], other[y, j]))
                return source[y, j]

            neighbors = []
            for j in range(4):
                if i == j:
                    continue
                lo = shift(x, j, -1)
                a, b, c = read(x, j), read(shift(x, j), i), read(shift(x, i), j)
                d, e, f = read(lo, j), read(lo, i), read(shift(lo, i), j)
                neighbors.append((a, b, c, d, e, f))
            values = []
            for a, b, c, d, e, f in neighbors:
                values.extend((mul(mul(a, b), inv(c)), mul(mul(inv(d), e), f)))
            h = tuple(map(sum, zip(*values)))
            assert dot(h, h) <= 36
            fields.append(h)
            for u in units:
                action = 0
                for a, b, c, d, e, f in neighbors:
                    action += mul(mul(u, c), mul(inv(b), inv(a)))[0]
                    action += mul(mul(e, f), mul(inv(u), inv(d)))[0]
                assert action == dot(h, u)
                tests += 1
        assert len(mismatches) <= 18
        assert distance(*fields) <= sum(mismatches) + 1e-12
        edges += 1
    return {"six_staple_identities": tests, "shared_prefix_bounds": edges}


def thresholds():
    tau = D("0.9369")
    info = D("0.04")
    s = D("0.6")
    c = (2*s).ln()
    m = (info-s*c)/(1-s)
    assert c > info and m > (2*(1-s)).ln()
    close(s*c+(1-s)*m, info)
    affinity = (s/2).sqrt()+(1-s)*(-m/2).exp()
    bound = affinity**4
    rounded = D("0.93739887")
    assert bound > rounded > tau > (-2*info).exp()
    root_floor = F("0.5477225575")
    assert root_floor**2 < F(3, 10)
    log_floor = sum((-1)**(k+1)*F(1, 5)**k/k for k in range(1, 13))
    t = F(3, 4)*log_floor-F(1, 20)
    assert t > 0
    exp_floor = sum(t**k/factorial(k) for k in range(7))
    assert (root_floor + F(2, 5)*exp_floor)**4 > F(rounded)
    eps = D("2.4e-7")
    assert (1-rounded).sqrt()+2*eps.sqrt() < (1-tau).sqrt()
    assert -4*tau.ln() > D("0.26071")
    return {"purity_target": str(tau), "sign_bound": format(bound, ".12f"),
            "admissible_l1_error": str(eps), "transport_budget": format(-4*tau.ln(), ".12f")}


def run():
    with localcontext() as ctx:
        ctx.prec = 60
        return {"scope": "Finite mixture and Wilson local algebra checks only.",
                "mixtures": mixtures(), "staples": staples(),
                "fields": fields(), "thresholds": thresholds()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = json.dumps(run(), sort_keys=True, indent=2, allow_nan=False)+"\n"
    if args.write:
        path = Path(__file__).resolve().parents[1]/"data"/"wilson_swap_coupling.json"
        path.write_text(output)
    print(output, end="")
