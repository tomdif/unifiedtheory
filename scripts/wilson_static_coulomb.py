"""Finite independent checks of WILSON_STATIC_COULOMB.md and WILSON_PERIMETER_HEAT.md.

These calculations do not establish uniform estimates or an infrared gap.
"""

import json
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import ive, roots_legendre


def green_integral(z):
    # Laplace representation, substituting t=x^2 at the origin.
    def integrand(x):
        return 2 * x * ive(z, 2 * x * x) * ive(0, 2 * x * x) ** 2

    def at_infinity(y):
        if y < 1.0e-4:
            # Expansion of exp(-u) I_n(u) at u=2/y^2.
            return (2 / (4 * np.pi) ** 1.5) * (1 + (3 - 4 * z * z) * y * y / 16)
        return integrand(1 / y) / (y * y)

    return sum(quad(f, 0, 1, epsabs=3e-14, epsrel=3e-14)[0] for f in (integrand, at_infinity))


def green_fourier(z, n=96):
    # Integrate one angle explicitly and split the other two into triangles.
    x, w = roots_legendre(n)
    a = (x + 1) * np.pi / 2
    b = np.outer(a, (x + 1) / 2)
    r = 2 * np.arcsinh(np.sqrt(np.sin(a[:, None] / 2) ** 2 + np.sin(b / 2) ** 2))
    return np.sum(np.outer(w, w) * a[:, None] * np.exp(-z * r) / np.sinh(r)) / (4 * np.pi)


def cubical(m, h, bc):
    # Delta source in [-m+1,m-1]^3, unit sink at (h,0,0).
    # Diagonalize free and wired problems separately.
    N = 2 * m - 1
    if bc == "open":
        modes = np.arange(N)
        angle = np.pi * modes / N

        def entries(x):
            return np.sqrt(np.where(modes == 0, 1.0, 2.0) / N) * np.cos((x + m - 0.5) * angle)

    else:
        angle = np.pi * np.arange(1, N + 1) / (2 * m)

        def entries(x):
            return np.sin((x + m) * angle) / np.sqrt(m)

    lam = 4 * np.sin(angle / 2) ** 2
    p = entries(0) ** 2
    u = entries(0) - entries(h)
    a = lam[:, None] + lam[None, :]
    wt = np.outer(p, p)
    val = 0.0
    g = 0.0
    for ell, w, v in zip(lam, u * u, p):
        den = a + ell
        den[den == 0] = np.inf
        r = np.sum(wt / den)
        val += w * r
        g += v * r
    return float(val / 2), float(g)


def lattice_checks():
    greens = []
    bounds = []
    for h in [0, 1, 2, 3, 5, 10]:
        a = green_integral(h)
        c = green_fourier(h)
        assert abs(a - c) < 2.0e-13
        greens.append(dict(h=h, bessel=a, angle=c))
        if h == 0:
            origin = a
            continue
        d = origin - a
        if h == 1:
            assert abs(6 * d - 1) < 5.0e-14
        last = (0, 1)
        for m in [4, 8, 16, 32, 64]:
            if h >= m:
                continue
            low, g = cubical(m, h, "wired")
            high, _ = cubical(m, h, "open")
            assert last[0] < low < d < high < last[1]
            last = (low, high)
            bounds.append(dict(h=h, radius=m, g_m=g, lower=low, infinite=d, upper=high))
    return dict(
        greens=greens,
        brackets=bounds,
        square_fundamental_t1=np.exp(-6 * origin),
        strip_fundamental_t1=np.exp(-0.5),
        strip_adjoint_t1=np.exp(-4 / 3),
    )


def conditional_pair(b):
    # Two adjacent free spins and five fixed identity neighbors each.
    # Integrate over g=q1 q2^-1 via Haar polar angle theta.
    # The remaining q2 has radial normalizer 2 I1(10 b cos(theta/2)) / r.
    x, w = roots_legendre(320)
    th = (x + 1) * np.pi / 2
    t = 10 * b * np.cos(th / 2)
    mass = w * np.sin(th) ** 2 * ive(1, t) / t * np.exp(b * (np.cos(th) - 1) + t - 10 * b)
    mass /= mass.sum()
    out = []
    for j in (1, 2, 3, 5):
        mean = mass @ (np.sin((j + 1) * th) / ((j + 1) * np.sin(th)))
        # At the singlet test vector the two score directions are opposite.
        # For the common diagonal ellipse use the exact expected negative Hessian.
        mean_site = mass @ (np.cos(th / 2) * ive(2, t) / ive(1, t))
        mean_pair = mass @ np.cos(th)
        c = j * (j + 2)
        upper = (1 + 2 * c / (b * (5 * mean_site + 2 * mean_pair))) ** (-0.5)
        bound = (1 + 2 * c / (7 * b)) ** (-0.5)
        assert 0 < mean <= upper <= bound < 1
        out.append(
            dict(
                b=b,
                j=j,
                mean=mean,
                score=upper,
                dirichlet=bound,
                effective=-b * np.log(mean),
                asymptote=c / 7,
            )
        )
    return out


def mul(p, q):
    return np.r_[p[0] * q[0] - p[1:] @ q[1:], p[0] * q[1:] + q[0] * p[1:] + np.cross(p[1:], q[1:])]


def exp(v):
    t = np.linalg.norm(v)
    return np.r_[np.cos(t), np.sinc(t / np.pi) * v]


def score_checks():
    # Test the mixed-color second variation with and without a spatial link error.
    gen = np.random.default_rng(91381)
    maximum = 0.0
    mixed = 0.0
    for _ in range(256):
        p, q = gen.normal(size=(2, 3))
        p /= np.linalg.norm(p)
        q /= np.linalg.norm(q)
        u = exp(gen.normal(size=3))
        a = np.dot(p - q, p - q) * u[0] + 2 * np.cross(p, q) @ u[1:]
        mixed = max(mixed, abs(2 * np.cross(p, q) @ u[1:]))

        def v(h):
            return mul(mul(exp(h * p), u), exp(-h * q))[0]

        t = 0.002
        value = (v(-2 * t) - 16 * v(-t) + 30 * v(0) - 16 * v(t) + v(2 * t)) / (12 * t * t)
        maximum = max(maximum, abs(a - value))
        for delta in (0.003, 0.25):
            r = exp(delta * gen.normal(size=3))
            exact = 2 * mul(u, r)[0] + 2 * mul(mul(mul(np.r_[0, p], u), np.r_[0, q]), r)[0]
            assert abs(exact - a) <= 4 * np.linalg.norm(r - np.r_[1.0, 0.0, 0.0, 0.0]) + 1e-12
    assert maximum < 2e-9 and mixed > 1.0
    return dict(trials=256, maximum_error=maximum, largest_mixed_term=mixed)


def heat_law_checks(origin):
    # Overlap test on the central SU(2) heat kernel, independently quadrature on S^3.
    table = []
    x, w = roots_legendre(256)
    t = (x + 1) * np.pi / 2
    for time in [0.1, 0.5, 1.0, 3.0]:
        modes = np.arange(1, 65)
        chi = np.sin(modes[:, None] * t) / np.sin(t)
        coeff = np.exp(-origin * time * (modes * modes - 1))
        rho = (coeff * modes) @ chi
        check = chi @ (w * np.sin(t) ** 2 * rho)
        deviation = np.max(abs(check - modes * coeff))
        assert deviation < 1e-11
        table.append(
            dict(
                time=time,
                abs_err=deviation,
                minimum=float(rho.min()),
                fundamental=float(check[1] / 2),
                adjoint=float(check[2] / 3),
            )
        )
    return table


if __name__ == "__main__":
    data = lattice_checks()
    data["conditional_pairs"] = sum(
        [conditional_pair(b) for b in (1.0, 5.0, 20.0, 100.0, 512.0, 2048.0)], []
    )
    data["second_variation"] = score_checks()
    data["heat_law"] = heat_law_checks(data["greens"][0]["bessel"])
    output = Path(__file__).resolve().parents[1] / "data/wilson_static_coulomb.json"
    output.write_text(json.dumps(data, indent=2) + "\n")
    print(data["greens"][0], data["square_fundamental_t1"], data["second_variation"])
    print("brackets", len(data["brackets"]), "two-site tests", len(data["conditional_pairs"]))
    print(data["conditional_pairs"][-4])
