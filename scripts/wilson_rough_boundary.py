#!/usr/bin/env python3
"""Exact geometry, rational transfer bounds and Arb enclosures for WILSON_ROUGH_BOUNDARY.md."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from flint import ctx, arb
from wilson_ball_shell import U, check, INPUT, transfer
from wilson_exit_masks import cap

OUT = Path(__file__).resolve().parents[1] / "data/wilson_rough_boundary.json"
from itertools import product
from collections import Counter


def inc(i):
    # doubled midpoint coordinates
    axis = next(j for j, d in enumerate(i) if d % 2)
    for j in range(4):
        if j == axis:
            continue
        for d in [-1, 1]:
            o = list(i)
            o[j] += 2 * d
            m = list(i)
            m[j] += d
            m[axis] -= 1
            p = m.copy()
            p[axis] += 2
            yield (i, tuple(o), tuple(m), tuple(p))


def around(edges):
    return {j for e in edges for p in inc(e) for j in p}


def active(rr, shift=0):
    # center at 0 if shift=0, else at (1/2,...,1/2)
    m = (rr + 9) // 10

    def inside(q):
        return 25 * sum((t - shift) ** 2 for t in q) < rr**2

    B = (
        tuple(2 * t + (axis == j) for j, t in enumerate(u))
        for u in product(range(-m - 1, m + 2), repeat=4)
        for axis in range(4)
    )
    B = {p for p in B if inside(p)}
    A = around(B) - B
    P = {tuple(sorted(p)) for i in A for p in inc(i) if set(p) <= A}
    W = {i for p in P for i in p}

    def color(i):
        axis = next(j for j, d in enumerate(i) if d % 2)
        return (axis, sum(k // 2 for j, k in enumerate(i) if j != axis) % 2)

    hist = Counter(color(i) for i in W)
    n = max(hist.values(), default=0)

    if n:
        c = min(t for t in hist if hist[t] == n)
        I = {i for i in W if color(i) == c}
        assert all(len(set(p) & I) == 1 for i in I for p in inc(i))
        assert all(25 * sum((t - shift) ** 2 for t in i) <= (rr + 10) ** 2 for i in A)
    return B, A, P, W, n


def excluded(inside, faces):
    deg = Counter(j for face in faces for j in face)
    assert sum(deg.values()) == 4 * len(faces)

    def touching(e):
        t = next(i for i in range(4) if e[i] % 2)
        for s in (-1, 1):
            for axis in range(4):
                for w in (-1, 1):
                    q = list(e)
                    q[t] += s
                    q[axis] += w
                    yield tuple(q)

    def lost(i):
        # All incident spokes, all successors and the link itself.
        return sum(deg[j] for j in set(j for x in touching(i) for j in touching(x)))

    def group(i):
        return tuple([abs(x) for x in i if x % 2] + sorted(abs(x) for x in i if not x % 2))

    pts = {group(i): i for i in inside}
    return max(deg.values()), max(lost(i) for i in pts.values())


def lo(x, scale=U):
    return int((x.lower() * scale).floor().unique_fmpz())


def hi(x, scale=U):
    return -lo(-x, scale)


def as_arb(x):
    return arb(x.numerator) / x.denominator


def rare(P, m, M, k, h):
    assert 0 < k <= P and 0 < h
    u = arb("0.16105")
    n = (P - arb(M) / 4) / m
    x = (k - arb(M) / 4) / m
    z = (1 + 1 / n).log()
    r = x * (1 - u) / (u * (n - x)) if k < P else arb(70)
    t = r.log()
    assert z < t and 0 < x

    def logmg(s):
        return s * x - n * (1 + u * s.expm1()).log()

    def sig(s):
        return -(1 - u) * (-s).expm1() + u * s.expm1()

    l = logmg(t)
    B = l.exp()
    # x-n*p_s >= 0 up to t by the choice of r.
    J = arb(0)
    prev = z
    for j in range(1, 513):
        s = z + (t - z) * j**2 / 512**2
        assert s > prev
        J += (s - prev) * (logmg(s) - l).exp() / sig(prev)
        prev = s
    Q = as_arb(h)
    C = 12 * arb(1).exp()
    denom = (12 - Q * J) * B - C
    assert denom > 0
    err = C * Q / denom
    return err, dict(
        k=k,
        price=str(h),
        logB_down=lo(l),
        J_up=hi(J),
        minus_log10_error_down=lo(-err.log() / arb(10).log()),
    )


# Rounded sufficient inputs. The primary rows omit all boundaries with Z>=k.
benchmarks = {
    16: [(1, 1, "9.570967")],
    21: [(1, 2, "6.415807")],
    26: [(1, 2, "5.016150")],
    31: [(1, 2, "3.613993"), (1, 3, "3.61401")],
    36: [(1, 3, "2.934870"), (3, 10, "3")],
    40: [(1, 3, "2.476493"), (3, 10, "2.5")],
    43: [(1, 3, "2.135149"), (3, 10, "2.2"), (1, 4, "2.25"), (1, 3, "3")],
    50: [(1, 3, "1.675486"), (1, 4, "1.7")],
    60: [(1, 4, "1.211849"), (1, 4, "1.25")],
}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bits", type=int, default=192)
    args = parser.parse_args()
    ctx.prec = args.bits
    u = cap(arb("13.8"), arb("0.06").sqrt())
    assert u < arb("0.16105")
    profiles = json.loads(INPUT.read_text())
    out = dict(scale=U, cap_upper=hi(u), rows={})
    for rr, cases in benchmarks.items():
        stats, _ = check(rr, profiles[str(rr)])
        inside, a, faces, w, anchors = active(rr)
        assert len(inside) == stats["links"]
        p = len(faces)
        m, M = excluded(inside, faces)
        assert anchors % 2 == 0
        power = -(arb(4) * u * (1 - u)).log() * (anchors // 2) / arb(10).log()
        data = dict(
            active=len(a),
            faces=p,
            participating=len(w),
            max_incidence=m,
            excluded=M,
            anchors=anchors,
            anchor_minus_log10_down=lo(power),
            cases=[],
        )
        for aa, bb, l in cases:
            k = (p * aa + bb - 1) // bb
            value = F(l)
            err, row = rare(p, m, M, k, 2 * value)
            G = F(stats["scalar_efficiency_down"], U) * (value - F(stats["scalar_threshold_up"], U))
            assert G > 0
            net = as_arb(G) - err / 2
            assert net > 0
            row.update(local=l, Gamma_down_trillionths=lo(net, 10**12))
            assert row["Gamma_down_trillionths"] > 0
            if net > arb(".001"):
                rate, d = transfer(F(lo(net), U))
                row.update(gamma_down=rate, Q_minus_Gamma=d)
            data["cases"].append(row)
            print(
                rr,
                p,
                m,
                M,
                k,
                l,
                "loss log",
                row["minus_log10_error_down"] / U,
                "G",
                lo(net, 10**12) / 1e12,
                "g",
                row.get("gamma_down", 0) / U,
                flush=True,
            )
        out["rows"][str(rr)] = data
    if args.write:
        OUT.write_text(json.dumps(out, indent=2) + "\n")
    else:
        assert out == json.loads(OUT.read_text())


if __name__ == "__main__":
    main()
