"""Deterministic finite tests for the sampled edge and periodic filters.

The rational identities are exact. Remaining tests use stable cosine
evaluation, numerical Fourier quadrature and high-precision arithmetic
for a cancellation check. None is a numerical Yang-Mills gap claim.
Run with a single BLAS thread from the top of the repository.
"""

from fractions import Fraction as Q
from math import comb, pi, sqrt, acos, exp, log
from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigvalsh
from scipy.integrate import quad
import mpmath as mp


def determinant(a):
    b = [row[:] for row in a]
    d = Q(1)
    for i, row in enumerate(b):
        v = row[i]
        assert v > 0
        d *= v
        for j in range(i + 1, len(b)):
            u = b[j][i] / v
            for k in range(i + 1, len(b)):
                b[j][k] -= u * row[k]
    return d


def exact_checks():
    count = 0
    for n in range(2, 11):
        H = [[Q(comb(2 * (i + j), i + j), 4 ** (i + j)) for i in range(n)] for j in range(n)]
        den = determinant(H)
        assert den == Q(1, 2 ** ((n - 1) * (2 * n - 1)))
        for terms in [
            [(Q(1), Q(3, 5))],
            [(Q(3, 4), Q(1, 5)), (Q(1, 4), Q(4, 5))],
            [(Q(5, 8), Q(0)), (Q(1, 8), Q(1, 4)), (Q(1, 4), Q(1))],
        ]:
            q = max(s for _, s in terms)
            moments = [sum(w * s**j for w, s in terms) for j in range(2 * n - 1)]
            ratio = (
                determinant([[H[i][j] * moments[i + j] for i in range(n)] for j in range(n)]) / den
            )
            assert moments[n - 1] ** n <= ratio <= 2 ** (n - 1) * q ** (n * (n - 1))
            if len(terms) == 1:
                assert ratio == q ** (n * (n - 1))
            count += 1
    # Exact folded periodic moments with an added zero mode.
    for N in (12, 34, 60, 123):
        ts = [(Q(2, 3), Q(1, 5)), (Q(1, 4), Q(2, 5)), (Q(9, 10), Q(1, 5))]
        C = [Q(1, 8) + sum(w * (s**j + s ** (N - j)) for s, w in ts) for j in range(N)]
        for j in range(2 * (N // 6) - 1):
            u = sum(
                (-1) ** a
                * comb(j, a)
                * 2 ** (j - a)
                * (C[j + a + 1] - 2 * C[j + a + 2] + C[j + a + 3])
                for a in range(j + 1)
            )

            def g(s):
                return s * (1 - s) ** 2 * (s * (2 - s)) ** j

            assert u == sum(w * (g(s) + s**N * g(1 / s)) for s, w in ts)
            count += 1
    return count


def D(q):
    return 2 * acos(sqrt(q)) / pi


def basis(n, x):
    a = np.arccos(np.clip(2 * np.asarray(x) - 1, -1, 1))
    c = np.cos(np.arange(n)[:, None] * a[None, :])
    c[1:] *= sqrt(2)
    return c


def gram(n, atoms):
    nodes = np.cos((np.arange(n) + 0.5) * pi / (2 * n)) ** 2
    g = np.zeros((n, n))
    for w, s in atoms:
        c = basis(n, nodes * s)
        g += w * (c @ c.T) / n
    return g


def trial(n, r):
    a = 2 * acos(sqrt(r))
    i = np.arange(n)
    v = np.full(n, sqrt(2))
    v[0] = 1.0

    def sinc(k):
        return np.sinc(k * a / pi) * a / pi

    return (
        v[None, :]
        * v[:, None]
        * (sinc(i[None, :] + i[:, None]) + sinc(i[None, :] - i[:, None]))
        * 0.5
    )


def edge_checks():
    rows = []
    for n in (20, 60, 120, 240):
        r = 0.68
        W = trial(n, r)
        f = eigvalsh(W)
        assert f.min() > -1e-11 and f.max() < 1 + 1e-11
        assert np.max(np.abs(gram(n, [(1, 1)]) - np.eye(n))) < 2e-11
        for name, atoms in [
            ("single", [(1.0, 0.54)]),
            ("two", [(0.96, 0.36), (0.04, 0.87)]),
            ("trace_tail", [(1 - 1 / n, 0.54), (1 / n, 1)]),
            ("faint", [(1 - 1e-7, 0.54), (1e-7, 1)]),
            ("continuous", [(1 / n, (i + 0.5) / n) for i in range(n)]),
        ]:
            G = gram(n, atoms)
            vals = eigvalsh(G)
            assert vals[0] > -1e-10 and vals.sum() < 2 * n
            z = float(np.sum(W * G) / n)
            reference = sum(w * D(r / s) for w, s in atoms if s > r)
            assert abs(z - reference) < 1.5 / n**0.5
            for rp, rr in ((0.19, 0.34), (0.52, 0.54), (0.65, 0.88), (0.83, 0.92), (0.98, 1)):
                count = np.count_nonzero(np.cos((np.arange(n) + 0.5) * pi / (2 * n)) ** 2 > rp)
                if count < n:
                    assert vals[count] + 1e-11 >= (1 - rp / rr) * sum(w for w, s in atoms if s >= rr)
            for d, u, v in [(n // 4, 0.55, 0.7), (n // 3, 0.44, 0.74), (n // 2, 0.66, 0.82)]:
                ell = n - d
                count = np.count_nonzero(np.cos((np.arange(ell) + 0.5) * pi / (2 * ell)) ** 2 > v)
                assert (
                    vals[:count].sum() / n
                    <= 2 * ell * (u / v) ** (2 * d) + 2 * sum(w for w, s in atoms if s > u) + 1e-11
                )
            rows.append(
                dict(
                    n=n,
                    case=name,
                    fraction_below_inverse_square=float(np.mean(vals <= n**-2)),
                    low_sum_30pct=round(float(vals[: (3 * n) // 10].sum() / n), 12),
                    trial=round(z, 10),
                    target=round(reference, 10),
                )
            )
    return rows


def clock_checks():
    """Thermal backward mass, including partners beyond s=2."""
    record = []
    for N in (12, 24, 42, 60, 120, 300, 600):
        n = N // 6
        nodes = np.cos((np.arange(n) + 0.5) * pi / (2 * n)) ** 2

        def cost(z):
            s = exp(z)
            y = s * (2 - s)
            if s <= 2:
                trace = np.sum(basis(n, nodes * y) ** 2) / n**2
                return trace * s * (1 - s) ** 2 * exp(-N * z)
            t = np.arccosh(1 - 2 * nodes * y)
            # Work with bounded exponents, including the detailed balance factor.
            h = np.arange(n)[:, None]
            g = np.exp(h * t - N * z / 2) + np.exp(-h * t - N * z / 2)
            g[0] /= sqrt(2)
            return float(np.sum(g * g) * s * (1 - s) ** 2 / (2 * n**2))

        lo = max(cost(z) for z in np.linspace(0, log(2), 80).tolist() + [2 / N])
        hi = max(cost(z) for z in np.linspace(log(2) + 0.0001, 9, 50))
        assert lo * N * N < 16 * 4 * exp(-2) + 1e-10 and hi < 2 ** (1 - N / 9)
        record.append(dict(ticks=N, near_scaled=round(float(lo * N * N), 7), far=float("%.6g" % hi)))
    return record


def bump(E):
    if 0 < E < 2:
        return np.exp(2.0 - 1 / E - 1 / (2 - E))
    return 0.0


def series(delta, N):
    """Compute real coefficients of T_{2h}(1-s) by cosine quadrature."""
    u = np.arcsin(-np.expm1(-2 * delta)) / delta

    def F(w):
        g = -np.log1p(-np.sin(delta * w)) / delta
        return np.exp(delta * g / 2) * bump(g)

    a = []
    for h in range(N // 6 + 1):
        c, e = quad(
            F, 0, u, weight="cos", wvar=2 * h * delta, epsabs=1.0e-13, epsrel=1e-13, limit=100
        )
        assert e < 2e-11
        a.append(2 * c * delta / pi * (2 if h else 1) * (-1) ** h)
    return a


def polynomial(a):
    """Ascending monomial coefficients. The subtraction R(1) is exact at the chosen precision."""
    p = mp.mpf
    out = [p(0)] * (2 * len(a) - 1)
    t = [p(1)]
    prev = []
    for j in range(len(out)):
        if j % 2 == 0:
            for i, v in enumerate(t):
                out[i] += p(float(a[j // 2])) * v
        nxt = [p(0)] * (len(t) + 1)
        for i, v in enumerate(t):
            nxt[i] += v * (1 if j == 0 else 2)
            nxt[i + 1] -= v * (1 if j == 0 else 2)
        for i, v in enumerate(prev):
            nxt[i] -= v
        prev, t = t, nxt
    out[0] -= sum(out)
    c = [p(0)] * (2 * len(out))
    for i, v in enumerate(out):
        for j, u in enumerate(out):
            c[i + j + 1] += v * u
    return c


def signal_checks():
    rows = []
    mp.mp.dps = 235
    E = [mp.mpf(str(v)) for v in (0.5, 1, 1.4, 2.2, 6)]
    for delta, N in ((0.5, 96), (0.25, 192), (0.5, 192), (0.25, 384)):
        a = series(delta, N)
        c = polynomial(a)
        D = mp.mpf(delta)
        assert len(c) - 1 == 1 + 4 * (N // 6) < N and abs(sum(c)) < mp.mpf("1e-72")

        def R(s):
            return sum(
                mp.mpf(float(v)) * (mp.chebyt(2 * j, 1 - s) - (-1) ** j) for j, v in enumerate(a)
            )

        for name, w in (("gapped", [0, 0, 0, 0.08, 0.05]), ("mixed", [0.03, 0.07, 0.06, 0.02, 0.05])):
            # Large constant simulates a degenerate transition, no vacuum subtraction.
            ts = [(mp.exp(-D * x), mp.mpf(str(v))) for x, v in zip(E, w)]
            C = [mp.mpf(".7") + sum(v * (s**j + s ** (N - j)) for s, v in ts) for j in range(len(c))]
            val = sum(v * x for v, x in zip(C, c))
            fwd = sum(v * s * R(s) ** 2 for s, v in ts)
            back = sum(v * s ** (N - 1) * R(1 / s) ** 2 for s, v in ts)
            gt = sum(v * bump(float(x)) ** 2 for x, v in zip(E, w))
            assert abs(val - fwd - back) < mp.mpf("1e-68")
            assert float(val) > -1.0e-50 and abs(float(val) - gt) < 0.005
            rows.append(
                dict(
                    step=delta,
                    ticks=N,
                    case=name,
                    target=gt,
                    measurement=float(val),
                    backward=float(back),
                    cancellation_digits=round(float(mp.log10(max(map(abs, c)))), 1),
                    error=float(abs(val - gt)),
                )
            )
    return rows


def bernstein_checks():
    """Nonsymmetric slab kernels, both time orientations, and rational finite errors."""
    count = 0
    for n in (1, 3, 5, 7, 10, 17):
        N = 5 * n + 7
        w, p = 3, 1
        K = [Q(1), Q(4, 5), Q(1, 2), Q(1, 10), Q(1, 2)]
        Z = sum(t ** (N + 2 * (w + 2 * p)) for t in K)
        for r in (Q(1, 10), Q(2, 5), Q(1, 2), Q(3, 5), Q(9, 10)):
            v = [Q(0)] * (n + 1)
            for i in range(n + 1):
                for j in range(n - i + 1):
                    v[i + j] += max(Q(i, n) - r, Q(0)) * comb(n, i) * comb(n - i, j) * (-1) ** j
            c = [Q(0)] * (2 * n + 4)
            for i, x in enumerate(v):
                for j, y in enumerate(v):
                    c[1 + i + j] += x * y
                    c[2 + i + j] -= 2 * x * y
                    c[3 + i + j] += x * y
            assert sum(c) == 0 and sum(map(abs, c)) <= 4 * 9**n
            for rev in (0, 1):
                D = len(K)
                m = [
                    [Q((i + 1) * (j + 3) % 13 - 6, 7) * (K[i] * K[j]) ** p for j in range(D)]
                    for i in range(D)
                ]
                if rev:
                    m = list(zip(*m))
                C = [
                    sum(
                        m[j][i] ** 2 * t ** (N - l) * u**l / Z
                        for i, t in enumerate(K)
                        for j, u in enumerate(K)
                    )
                    for l in range(N + 1)
                ]
                Y = sum(x * y for x, y in zip(c, C))
                exact = Q(0)
                I = Q(0)
                for i, t in enumerate(K):
                    for j, u in enumerate(K):
                        s = u / t
                        mass = t**N * m[j][i] ** 2 / Z
                        ramp = max(s - r, Q(0))
                        B = sum(x * s**a for a, x in enumerate(v))
                        if s <= 1:
                            assert ramp**2 <= B**2 <= ramp**2 + s * (1 - s) / n
                            I += mass * s * (1 - s) ** 2 * ramp**2
                        else:
                            assert abs(B) <= s ** (2 * n)
                        exact += mass * s * (1 - s) ** 2 * B**2
                # 4/e^2 < 1.
                assert exact == Y and I <= Y <= I + C[0] / (4 * n) + C[-1] / (N - 4 * n - 3) ** 2
                count += 1
    return count


if __name__ == "__main__":
    data = dict(
        exact=exact_checks(),
        bernstein=bernstein_checks(),
        edge=edge_checks(),
        thermal=clock_checks(),
        signal=signal_checks(),
    )
    path = Path(__file__).resolve().parents[1] / "data" / "wilson_periodic_filters.json"
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    print(data["exact"], len(data["edge"]), len(data["thermal"]), len(data["signal"]))
    print(data["signal"][-2:])
