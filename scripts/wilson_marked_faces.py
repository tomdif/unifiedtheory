"""Conditional estimates for a marked square and a six-link polygon on the six-cube."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial
from pathlib import Path
import json
from flint import arb
from wilson_loop_orbits import step, edge, face, NEAR, FACES, SITES, up, vmax
import wilson_loop_orbits as orbits
import wilson_magnetic_hexagons as mh
from wilson_eigenvalue_budget import record, extraction
from wilson_bent_paths import amp, gauss_eighth
from wilson_two_slice_square import char
import wilson_two_slice_square as z

OUT = Path(__file__).resolve().parents[1] / "data/wilson_marked_faces.json"
origin = (0, 0, 0)
DIRECTIONS = (1, -1, 2, -2, 3, -3)
VERT = [frozenset([x, step(x, i)]) for x in SITES for i in (1, 2, 3)]
INCIDENT = {x: frozenset(edge(x, i) for i in DIRECTIONS) for x in SITES}
ADJ = {x: frozenset(step(x, i) for i in DIRECTIONS) for x in SITES}
assert all(len(g) == 6 and all(x in VERT[i] for i in g) for x, g in INCIDENT.items())


def union(it):
    return frozenset().union(*it)


def face_options(bent):
    p = face(origin, 1, 2)
    q = face(origin, 1, 3) if bent else face(step(origin, -2), 1, 2)
    hinge = p & q
    assert len(hinge) == 1
    r = p ^ q
    assert len(r) == 6
    hist = Counter()
    for f in FACES:
        if r & f:
            continue
        sides = f - hinge
        # All sides of r with no cofacial contact with any selected side of f.
        options = set()
        for k in range(0, len(sides) + 1):
            for a in combinations(sorted(sides), k):
                h = r - union(NEAR[i] for i in a)
                # Selected endpoints that retain a second selected link in a corner.
                contacts = {i: (NEAR[i] & h) - {i} - g for g in (p, q) for i in g & h}
                assert all(len(v) <= int(bent) for v in contacts.values())
                costs = []
                for g in (p, q):
                    cnt = sum(bool(contacts[i]) for i in g & h)
                    costs.append((len(g & h) - cnt, cnt))
                # The positive weight after integrating the r sides.
                spatial = p | q | union(NEAR[i] for i in h)
                temporal = union(VERT[i] for i in h)
                assert all(i not in spatial for i in a)

                def depth(i):
                    # Exactly the links in its three undeleted spatial detours.
                    det = NEAR[i] - f
                    assert len(det) == 9
                    if det & spatial:
                        return 0
                    choices = VERT[i] - temporal
                    if not choices:
                        return 1
                    gs = det | {i}
                    if any(NEAR[j] & spatial or VERT[j] & temporal for j in gs):
                        return 2
                    if all(INCIDENT[x] & spatial or ADJ[x] & temporal for x in choices):
                        return 2
                    return 3

                tiers = tuple(sorted(depth(i) for i in a))
                t = (*sorted(costs), tiers)
                options.add(t)
        hist[tuple(sorted(options))] += 1
    assert sum(hist.values()) == (630 if bent else 628)
    return hist


def setup(bits):
    global b, u, w, t, cc, mass, v0, rho
    orbits.setup(bits)
    b = z.B = orbits.b
    u, w, t, cc, rho = orbits.u, orbits.w, orbits.t, orbits.cc, orbits.z
    v0 = b / (2 * b.bessel_i(1))
    mass = (2 - 2 * u) * b.exp() * v0


def paths():
    d = record("bent_paths")["dressed"]
    W, X = [arb(x) / 10**10 for x in d["gaussian_e10"][3:5]]
    end = arb(285) / 10**12 * (gauss_eighth(0) + (gauss_eighth(25) - gauss_eighth(0)) * X / 25)
    assert X < 25
    mid = arb(74) / 10**8 * W
    root = arb(1) / 6
    total = sum(amp(j) * arb(j + 1).sqrt() for j in range(1, 13))
    tail = 8 * 14**2 * (b / 2) ** 12 / factorial(13)
    result = {}
    # k=0, both layers together, Frobenius norm, no character expansion.
    assert u / (1 - u) ** 2 < b
    result[0, 0] = 2 * (1 - u) ** 2 * v0**2 * (2 * b).exp()
    for n in range(1, 4):
        for ne in range(min(n, 2) + 1):
            nm = n - ne
            value = tail * (2 * total + tail)
            for k in range(1, 13):
                for j in range(1, k + 1):
                    D = arb((j + 1) * (k + 1))
                    if k <= 2:
                        M, E = [arb(x) / 10**10 for x in d["terms"][str((j, k))][:2]]
                    else:
                        M = D * min(mid, char(k, 4 * b) ** 6)
                        E = D * end
                    value += (1 + (j != k)) * amp(j) * amp(k) * (D ** (3 - n) * M**nm * E**ne) ** root
            result[nm, ne] = value
    return result


def tower():
    e = arb(".0144")
    assert 4 * w / (1 - 16 * w**2).sqrt() < e

    def loss(n):
        return (n * e**2 / (4 * (1 - e))).sinh()

    delta = arb("1.114") * 3 * (1 + e) ** 2 * w * (1 + 3 * char(2, 4 * b)) / (1 - e) ** 3

    def perturb(x):
        return (x.sqrt().sqrt() + delta) ** 4

    def V(y):
        return arb(".35") + arb(".0175") * (y - arb("10.321"))

    x = 4 * e / b
    assert 4 + x < arb("4.1")

    def spatial(v, h):
        d = e / (1 - e**2).sqrt() + loss(8)
        R = ((arb(".07952") + arb(".01070") * v + arb(".0099") * h).sqrt() + d) ** 2
        P = ((arb(".00404") + arb(".00330") * v + arb(".00317") * h).sqrt().sqrt() + d) ** 4
        return R, P

    def price(R, P, M, N, H):
        s = 3 + 6 * R
        h = 9 + 36 * R + 24 * ((P**3 * N).sqrt().sqrt() + 3 * e) + 12 * ((N * P).sqrt() + 4 * e)
        diff = (P * H).sqrt() if H is not None else R
        o = 6 * diff + 3 * (R * M).sqrt() + 9 * e
        return perturb((595000 + 6800 * s + 80500 * h + 345000 * o) / 10**8)

    R, P = spatial((4 + x) ** 2, (4 + x) ** 2)
    M = (char(1, 5 * b + 4 * e) + loss(4)) ** 2
    N = M**2
    H = char(1, 6 * b) ** 2
    J = (
        (arb(".08952") + arb(".00530") * ((4 + x) ** 2 + 25) + arb(".00790") * 5 * (4 + x)).sqrt()
        + loss(4)
    ) ** 2
    r = vmax(R, J) + e
    v = 4 + 6 * (r + R)
    h = 13 * (R * N).sqrt() + 3 * (R * M).sqrt() + 16 * e
    R2, P2 = spatial((v.sqrt() + x) ** 2, h + 2 * x * v.sqrt() + x * x)
    y = (b * (5 + 12 * R + 8 * r).sqrt() + 5 * e) ** 2
    M2 = (V(y).sqrt() + loss(5)) ** 2
    N2 = ((arb(".0119") * y).sqrt().sqrt() + loss(5)) ** 4
    H2 = V(b**2 * (6 + 30 * r))
    return [
        perturb(arb(".102817")),
        price(R, P, M, N, None),
        price(R, P, M, N, H),
        price(R2, P2, M2, N2, H2),
    ]


def sum_marks(hist, P, F):
    @lru_cache(None)
    def fee(option):
        i, j, tier = option
        y = P[i] * P[j] * mass.sqrt() ** (4 - len(tier))
        for a in tier:
            y *= F[a].sqrt().sqrt()
        return up(y, 10**13)

    chosen = Counter()
    for options, n in hist.items():
        chosen[min(options, key=fee)] += n
    total = sum(n * fee(o) for o, n in chosen.items())
    return w / cc**2 * total / 10**13, dict(sorted((str(o), n) for o, n in chosen.items()))


def partial_orbits():
    shapes = orbits.census()

    # Geometry of the active part of a polygon when a mark is present.
    @lru_cache(None)
    def signature(r, h):
        v = orbits.contact(h) if h else dict(faces=[0] * 4, degrees=[0] * 5)
        assert v["faces"][3] == 0
        return (len(r - h), v["faces"][2], tuple(v["degrees"]))

    blocks = []
    for row in shapes:
        r = orbits.edges(row["word"])
        cts = Counter()
        for f in FACES:
            if f & r:
                continue
            avail = set()
            # All links of f can be conditioned, but any contacts then have
            # to be omitted from the smoothing on the other polygon.
            for i in range(1, 5):
                for a in combinations(f, i):
                    h = r - union(NEAR[j] for j in a)
                    avail.add((i, *signature(r, h)))
            cts[tuple(sorted(avail))] += 1
        blocks.append(cts)
    return blocks


def marked_orbits(blocks):
    d = record("loop_orbits")
    rows = record("link_dilation")["rows"]

    @lru_cache(None)
    def price(i, n, j, D):
        def one(row):
            R = rows[row]
            A = R["simple_e9"]
            t = arb(0)
            for k in range(2):
                y = arb(1 if k == 0 else 3)
                for e, g in enumerate(D):
                    y *= (arb(A[e][k]) / 10**9) ** g
                t += y
            y = (arb(R["majorant_e6"][2]) / 10**6) ** j
            m = 3 if j else 2
            # These use the deleting estimate only.
            factor = d["marked_e9"][row + "_" + str(m)][i]
            assert i >= 2 and factor < d["marked_e9"][row + "_" + str(m)][0]
            return up(rho * t * y * u**n * factor / 10**9, 10**20)

        return min(one(row) for row in rows)

    results = []
    for s, hist in zip(d["orbits"], blocks):
        assert sum(hist.values()) == sum(s["extra"])
        cost = 0
        dropped = Counter()
        for choices, num in hist.items():
            i, n, j, D = min((o for o in choices if o[0] >= 2), key=lambda opt: price(*opt))
            cost += num * price(i, n, j, D)
            dropped[(i, n)] += num
        results.append(
            [
                min(s["extra_e12"], (cost * s["count"] + 10**8 - 1) // 10**8),
                dict(sorted((str(k), n) for k, n in dropped.items())),
            ]
        )
    assert len(results) == 12
    return results


def diagonal():
    # Scalar Haar moments of v^p x^k by multiplying the fundamental character.
    def ev(p, k):
        counts = Counter({0: 1})
        for _ in range(k):
            counts = Counter(
                j + h for j in counts for h in (-1, 1) if j + h >= 0 for _ in range(counts[j])
            )
        y = p * b
        return (
            v0**p
            * (2 * y.bessel_i(1) / y)
            * sum(n * (j + 1) * char(j, y) for j, n in counts.items())
            / 2**k
        )

    a0, a1, a2, a3 = [ev(1, k) for k in range(4)]
    A = 2 * (a2 - 2 * u * a1 + u * u * a0)
    B = 2 * (a0 - a2) / 3
    I = A**2 + 3 * B**2
    p = 2 * (a3 - 2 * u * a2 + u * u * a1)
    q = 2 * (a1 - a3) / 3
    s = q - u * B
    J = 4 * (p * p + 3 * q * q + 6 * s * s)
    d = [ev(2, k) for k in range(5)]
    K = 4 * ((1 + u * u) ** 2 * d[0] - 4 * u * (1 + u * u) * d[1] + 4 * u * u * d[2]) - I - J
    poly = [2 * (u * u * A + B), -4 * u * A, 2 * (A - B)]
    V = sum(x * y * d[i + j] for i, x in enumerate(poly) for j, y in enumerate(poly)) - I**2
    assert V > 0 and K > 0

    def tail(k):
        r = 3 * b
        # Starting at j=12 use the exponential series bound on I_{j+1}.
        s = sum((j + 1) ** 2 * (char(j, r) / char(1, r)) ** (2 * k) for j in range(2, 12))
        t = (r / 2) ** 13 * (r**2 / 56).exp() / factorial(13) / r.bessel_i(2)
        assert (arb(14) / 13) ** 2 * (r / 28) ** (2 * k) < arb(1) / 2
        return (s + 2 * 13**2 * t ** (2 * k)).sqrt()

    d4 = arb(".0486")
    U = char(1, 3 * b)
    lin = (V * (4 + tail(3) ** 2)).sqrt() * d4.sqrt() ** arb("1.5")
    tests = []
    for k in [3, 2]:
        quad = (2 * J.sqrt() + tail(k) * K.sqrt()) ** 2 * d4 * U ** (2 * k - 4)
        tests.append(up(I + 2 * lin + quad))
    return dict(terms_e9=[up(a) for a in (I, J, K, V, tail(2), tail(3), lin)], diag_e9=tests)


def gram(tab, mixed):
    v = mh.constants(mixed)
    d = diagonal()
    # k=0 improves by monotonicity of (1+u^2-uX) exp(bX).
    v["f"][0] = up((1 - u) * b.exp() * v0 * (1 + 2 * t), 10**10)
    v["diag"] = max(d["diag_e9"]) * 10
    d["gram_e10"] = mh.matrix(tab, v)
    return d


def cubic(gram, P, marks):
    sig = [arb(".785"), arb("1.72")]
    eps = [arb(".011"), arb(".012")]
    margins = [extraction(v, e) for v, e in zip(sig, eps)]
    b0 = [1 + 1 / v + e for v, e in zip(sig, eps)]
    mat = [[arb(x) * e / 10**10 * u**6 / arb(".97796") ** 2 for e, x in zip(b0, r)] for r in gram]
    a, b1 = mat[0]
    c1, d = mat[1]
    cap = (a + d + ((a - d) ** 2 + 4 * b1 * c1).sqrt()) / 2
    t0 = arb(".022504")
    assert cap < t0
    pre = [1296 * (j + 1) * u**6 * rho / cc**2 * v for j, v in enumerate(b0)]
    trace = sum(x * y * y for x, y in zip(pre, [P[3, 0], P[1, 2]]))
    marked = sum(x * y for x, y in zip(pre, marks))
    assert trace < arb(".043084") and marked < arb(".009815")
    # Weighted quadratic bound in the square degrees, with a new positive vector.
    v = [arb(0), arb(1), arb(".55"), arb(".415"), arb(".345"), arb(".026")] + [arb(".035")] * 646
    t0s = 2 * u**3
    A = t0s * arb(3888).sqrt()

    def B(i):
        return 2 * arb(6 * i).sqrt()

    def C(i):
        return (2 * t0s + t0s**3) * arb(6 * i).sqrt()

    def row(i):
        return A * v[i] + B(i + 1) * v[i + 1] + C(i + 2) * v[i + 2]

    gain = [arb(0)]
    for i in range(1, 649):
        y = A * row(i) + B(i) * row(i - 1)
        if i >= 2:
            y += C(i) * row(i - 2)
        gain.append(1 + (1 + (sig[0] + 2 * sig[1]) / 3) * w / cc**2 * y / v[i])
    D = [arb(x) / 10**10 for x in record("eigenvalue_budget")["caps"]]
    p, q, r, m = map(arb, (".010622", ".000507", ".024420", ".16270"))

    def f(j):
        return p * j * 2 ** (j - 1)

    assert all(f(i) * gain[i + 1] < f(i + 1) * gain[i] for i in range(1, 648))
    assert q * gain[1] < f(1)
    assert f(2) < r * gain[2] and r * gain[3] < f(3)
    assert 0 < q < m and 0 < r < m
    s = arb(".24")
    assert f(5) < s * gain[5] and s * gain[6] < f(6)
    moves = [(gain[i] * D[i - 1], f(i) * D[i - 1]) for i in range(1, 6)]
    t1 = arb(".03215")
    moves.insert(2, (t1, r * t1))
    moves.insert(0, (t0, q * t0))
    X = Y = arb(0)
    pts = []
    H = arb(".31858")
    assert H**4 > arb(".01030") and H ** 3 < m * H
    for x, y in moves + [(None, None)]:
        if x is None:
            assert X < H
            Y += s * (H - X)
            X = H
        else:
            X += x
            Y += y
        assert X**3 < Y and H**3 < Y + m * (H - X), (X, Y, X**3 - Y, H**3 - Y - m * (H - X))
        pts.append([up(X, 10**10), -up(-Y, 10**10)])
    assert 2 * arb(".004532") / 3 + arb(".000454") + arb(".05") / arb("1.67219") < m
    cost = p * arb(".191773") + q * arb(".043084") + (m - q) * arb(".009815")
    cost += r * arb(".04667") + (m - r) * arb(".005960") + m * arb(".00146") + arb(".004532") ** 2 / 3
    budget = (arb(".01030") - cost) * arb("1.67219") / m - arb(".000876")
    assert arb(".04476") < budget
    return dict(
        margins=margins,
        gram_e10=[[up(x, 10**10) for x in row] for row in mat],
        cap_e10=up(cap, 10**10),
        trace_e10=up(trace, 10**10),
        marked_e10=up(marked, 10**10),
        gains_e10=[up(x, 10**10) for x in gain[1:7]],
        pts_e10=pts,
        budget_low_e10=-up(-budget, 10**10),
    )


def run(bits, blocks, hists, tab, mixed):
    setup(bits)
    paths0 = paths()
    tiers = tower()
    prices, choices = zip(*(sum_marks(h, paths0, tiers) for h in hists))
    part = marked_orbits(blocks)
    assert sum(v for v, _ in part) < 5960000000 and part[0][0] < 2379000000
    d = gram(tab, mixed)
    return dict(
        partial_e12=part,
        paths_e10={str(k): up(v, 10**10) for k, v in paths0.items()},
        prices_e10=[up(v, 10**10) for v in prices],
        tiers_e10=[up(v, 10**10) for v in tiers],
        choices=list(choices),
        diagonal=d,
        cubic=cubic(d["gram_e10"], paths0, prices),
    )


def main():
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    geom = (partial_orbits(), [face_options(b) for b in [False, True]], mh.geom(), mh.contact()[0])
    d = run(160, *geom)
    assert run(256, *geom) == d
    if args.write:
        OUT.write_text(json.dumps(d, indent=2, sort_keys=True) + "\n")
    assert d == json.loads(OUT.read_text())
    print("160/256 bits agree", d["cubic"])


if __name__ == "__main__":
    main()
