"""Rational finite transfer checks for WILSON_QUARTER_PAIR.md, with optional Lean replay."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import factorial
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def linked_constants():
    arb = json.loads((ROOT / "data/wilson_fractional_shifts.json").read_text())
    integers = json.loads((ROOT / "data/wilson_fractional_integer.json").read_text())
    seed = 9590000
    row, = (r for r in arb["rows"] if r["seed_e8"] == seed)
    other, = (r for r in integers["rows"] if r["seed_e8"] == seed)
    assert row["aspect_min"] == other["aspect"] == "2"
    assert row["new_time_min"] == other["first_power"] == "8/3"
    assert row["rate_e8"]["16"] == 9424558 and row["early_rate_e8"] == 5089688
    assert other["steps"] == 8 and other["rate_denominator"] == 256
    previous, = (r for r in arb["rows"] if r["seed_e8"] == 6330000)
    assert previous["aspect_min"] == "17/10" and previous["early_rate_e8"] == 8413863
    assert 972 % 12 == 0 and 243 * F(previous["early_rate_e8"], 10**8) > 12 * F(17, 10)
    assert 120 * row["early_rate_e8"] > 6 * 10**8
    assert 56 < F(".19337") * sum(F(6**j, factorial(j)) for j in range(15))
    target, t, eta = F(seed, 10**8), F(".0915"), F(".00044")
    assert t / (1 - t/2) == F(366, 3817) < target
    eps, a = F(1, 10**6), t + F(3, 10**6)
    assert a < F(1, 9) and a / (1-a/2) + eps < target
    assert 2*eta / (1-eta)**2 < target**3
    e, a2 = F(".011"), F(".076")
    assert F(".050") + F(4, 1000) + 2*e == a2
    assert a2 / (1-a2/2) + e < target
    assert (1-F(".091501"))/6 > F(".091501") + F(8, 297)
    assert F(4, 3)*F(100, 99) < F(11, 10)**4
    return {"trace_target": str(target), "exact_bound": str(t / (1-t/2)),
            "rounded_bound": str(a / (1-a/2) + eps), "tv_bound_cubed": str(2*eta / (1-eta)**2),
            "integer_rate": "1/256", "arb_rate": ".09424558", "arb_early_rate": ".05089688"}


def pressure_cases():
    # e^j is bounded below by its Taylor polynomial. If log(1+b) <= d < 1,
    # then b <= d/(1-d) by the integral lower bound for log(1+b).
    for j, r in ((12, 600), (14, 5000)):
        lower = sum(F(j**k, factorial(k)) for k in range(41))
        d = F(3584, 15) / lower
        assert 0 < d < 1 and d/(1-d) < F(1, r)
    b = F(1, 600)
    assert (2*b*b+b+b**3)**2 + 2*200**4*b**4 < F(".025")
    b = F(1, 5000)
    assert (2*b*b+b+b**3+b**4)/2 < F(".00011")
    out = []
    for g, first, second in ((F(".59162"), 84, 96), (F(".00966"), 4980, 5808)):
        for n, j in ((first, 12), (second, 14)):
            assert n % 12 == 0 and n//4 >= 6 and (n-12)*g < 4*j <= n*g
        out.append({"input_rate": str(g), "score_side": first, "tv_side": second})
    return out


def spectral_basis(weights):
    """Nested weighted averages. Each successive difference has rank one."""
    n = len(weights)
    cells = list(product(range(n), repeat=2))

    def project(k):
        norm = sum(a*a for a in weights[:k])
        return [F(weights[i]*weights[j], norm) if i < k and j < k else F(i == j)
                for i, j in cells]

    last = project(n)
    basis = [last]
    for k in reversed(range(1, n)):
        this = project(k)
        basis.append([b-a for a, b in zip(last, this)])
        last = this
    # Check orthogonal projectors and identity without relying on a numerical eigensolver.
    for i, p in enumerate(basis):
        assert sum(p[::n+1]) == 1
        for j, r in enumerate(basis):
            assert all(sum(p[a*n+k]*r[k*n+b] for k in range(n)) ==
                       (p[a*n+b] if i == j else 0) for a, b in cells)
    assert [sum(entries) for entries in zip(*basis)] == project(1)
    return basis


def score(joint, null, cap):
    g = [min(cap, p/r) for p, r in zip(joint, null)]
    return sum(2*p*x-r*x*x for p, r, x in zip(joint, null, g))-1


def trial(weights, eig, s, counts):
    n = len(eig)
    cells = list(product(range(n), repeat=2))
    basis = spectral_basis(weights)
    assert eig[0] == 1 and all(a >= b > 0 for a, b in zip(eig, eig[1:]))

    def kernel(clock, m):
        return [sum(eig[i]**clock * basis[i][c] for i in range(m)) for c in range(n*n)]

    assert min(kernel(1, n)) > 0
    diag = kernel(s, n)[::n+1]
    Z = sum(diag)
    assert Z == sum(q**s for q in eig)
    pi = [d/Z for d in diag]
    null = [pi[i]*pi[j] for i, j in cells]
    den = [diag[i]*diag[j] for i, j in cells]
    overlap = [[sum(p*r/d for p, r, d in zip(a[::n+1], b[::n+1], diag))
                for b in basis] for a in basis]
    for lag in range(1, s//2+1):
        x = [q**lag for q in eig]
        y = [q**(s-lag) for q in eig]
        U = sum(a*a for a in x)-1
        R = [[x[i]*y[j]*overlap[i][j] for j in range(n)] for i in range(n)]
        assert all(sum(a*b for a, b in zip(r, x)) == v for r, v in zip(R, x))

        def pair(m):
            return [a*b for a, b in zip(kernel(lag, m), kernel(s-lag, m))]

        full = pair(n)
        joint = [a/Z for a in full]
        assert [sum(joint[i*n:(i+1)*n]) for i in range(n)] == pi
        t = sum((a-b)**2/b for a, b in zip(joint, null))
        assert 1+t == sum(a*a/d for a, d in zip(full, den))
        counts["lag_cases"] += 1
        tv = sum(abs(a-b) for a, b in zip(joint, null))/2
        assert Z * (1-tv)**2 <= 1
        if t <= F(1, 9):
            assert U*(1-t) <= t
            counts["small_second_moment"] += 1
            if 4*lag >= s:
                assert U*(1-t/2) <= t
                counts["stronger_bound"] += 1
        if 4*lag == s:
            B = sum(x)
            b = B-1
            small = 2*b*b+b+b**3
            assert 2*tv <= small+b**4
            for cap in (F(1), F(3, 2), F(25)):
                assert score(joint, null, cap) <= small**2 + 2*cap*b**4
                counts["upper_bounds"] += 1
            assert U**3 <= (B-1)**2 * (Z-1)
            counts["quarter_examples"] += 1
            if tv*B**2 <= F(".00044"):
                assert U < F(".09590")
                counts["tv_hypothesis_met"] += 1
            if t <= F(".0915"):
                assert U < F(".09590")
                counts["quarter_hypothesis_met"] += 1
        for m in range(1, n+1):
            cut = pair(m)
            gram = R[0][0]**2
            for i in range(1, m):
                z = y[i]/x[i]
                gram += (1+4*z+z*z)*R[i][0]**2 + R[i][i]**2
                gram += sum((R[i][j]+R[j][i])**2 for j in range(1, i))
            norm = sum(a*a/d for a, d in zip(cut, den))
            mixed = sum(a*b/d for a, b, d in zip(cut, full, den))
            assert gram <= norm <= mixed <= 1+t
            u = sum(a*a for a in x[1:m])
            e = 1+u - sum(x[i]*x[j]*R[i][j] for i, j in product(range(m), repeat=2))
            assert 0 <= e <= sum(q**s for q in eig[m:]) * x[m-1]/y[m-1]
            if m == n:
                assert e == 0 and norm == 1+t
            a = max(F(0), norm-1)+2*e
            if a <= F(1, 9):
                assert u*(1-a/(2 if 4*lag >= s else 1)) <= a
                counts["truncated_small"] += int(m < n)
            counts["gram_comparisons"] += 1
            if 4*lag == s:
                r = x[m-1]
                assert e <= r*B and U-u <= r*B
                cap = Z/r**4
                assert all(abs(v*Z) <= cap*d for v, d in zip(cut, den))
                assert norm-1 <= 2*mixed-norm-1 <= score(joint, null, cap) <= t
                counts["quarter_capped"] += 1


def rare_records():
    # c=1, N=k^2. Compute by orbit types, with no large arrays.
    rows = []
    for k in (10, 100, 1000, 10000):
        N, a = k*k, F(1, k)
        Z = 1+N*a**4
        cd = (1+N*a)*(1+N*a**3)/Z
        co = (1-a)*(1-a**3)/Z
        assert cd + N*co == N+1
        tv = (cd-1)/(N+1)
        chi = (cd-1)**2/N
        p, q = 1/Z, a**4/Z
        rare = 1-p*p-N*q*q
        assert rare <= F(2, N)
        assert 1 <= rare*(1+N*a)**2 <= 3
        assert 1 < chi <= 1+F(3, k)
        assert 0 < tv <= F(2, k)
        rows.append({"N": N, "B": k+1, "U": 1, "uniform_TV": float(tv),
                     "uniform_chi_squared": float(chi), "rare_TV": float(rare)})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check the Lean source and axiom list")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Checks require Python assertions")
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("QuarterPairBounds",)
        replay.verify_lean(os.environ.copy())
        return
    counts = Counter()
    for n in (2, 3, 4, 6):
        for weights in ([1]*n, list(range(1, n+1)), [1]*(n-1)+[9]):
            for top in (F(1, 5), F(1, 2), F(7, 10), F(9, 10)):
                eig = [F(1)] + [top * F(n-i, n-1) for i in range(1, n)]
                for clock in (5, 8, 12):
                    trial(weights, eig, clock, counts)
                    counts["transfers_and_clocks"] += 1
    assert 0 < counts["quarter_hypothesis_met"] < counts["quarter_examples"]
    assert counts["truncated_small"] > 0 and counts["tv_hypothesis_met"] > 0
    print(json.dumps({"scope": "Rational finite transfer checks. No physical Wilson probability estimate.",
                      "counts": counts, "constants": linked_constants(),
                      "conditional_pressure_checks": pressure_cases(),
                      "examples_rounded_for_display": rare_records()}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
