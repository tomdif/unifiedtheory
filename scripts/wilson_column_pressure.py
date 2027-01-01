"""Free column determinants, scalar response and wall cost.

Check the gauge-fixed curl as an explicit matrix without using a Hodge split
to build it. Integer identities are exact. Complex phases and integrations
are floating diagnostics separate from the proof.
"""

from itertools import product
import json
from pathlib import Path
import math
from flint import fmpz_mat, fmpq_mat
import numpy as np
from scipy.special import roots_legendre
from scipy.linalg import cho_factor, cho_solve

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_column_pressure.json"


def box(n):
    sites = list(product(range(n), repeat=3))

    def plus(x, j):
        y = list(x)
        y[j] += 1
        return tuple(y)

    edges = [(x, j) for x in sites for j in range(3) if x[j] + 1 < n]
    vindex = {x: i for i, x in enumerate(sites)}
    eindex = {e: i for i, e in enumerate(edges)}
    d = np.zeros((len(edges), len(sites)), dtype=int)
    tree = []
    for i, (x, j) in enumerate(edges):
        y = plus(x, j)
        d[i, vindex[x]] = -1
        d[i, vindex[y]] = 1
        # Tree reaches each vertex in order 0,1,2.
        if sum(y[j + 1 :]) == 0:
            tree.append(i)
    assert len(tree) == len(sites) - 1
    curls = []
    for x, j in edges:
        for k in range(j + 1, 3):
            if (x, k) not in eindex:
                continue
            r = np.zeros(len(edges), dtype=int)
            for e, s in (((x, j), 1), ((plus(x, j), k), 1), ((plus(x, k), j), -1), ((x, k), -1)):
                r[eindex[e]] = s
            curls.append(r)
    curls = np.array(curls)
    assert np.all(curls @ d == 0)
    return d[:, 1:], curls, tree


def curl(n, m, z):
    d, c, tree = box(n)
    E, U = d.shape
    dim = E * m
    T = []
    cut = 0
    for j in range(m):
        A = np.zeros((E, dim), dtype=int if isinstance(z, int) else complex)
        for ei in range(E):
            if j or ei not in tree:
                A[ei, cut] = 1
                cut += 1
        T.append(A)
    assert cut + U == dim
    height = np.eye(dim, dtype=T[0].dtype)[cut:]
    B = [c @ A for A in T] + [B - A for A, B in zip(T, T[1:])] + [T[-1] - z * T[0] + d @ height]
    C = np.concatenate(B, axis=0)
    return C.conj().T @ C, d


def free_log(n, m, theta):
    out = 0
    for j in product(range(n), repeat=3):
        a = sum(i > 0 for i in j) - 1
        if a <= 0:
            continue
        lam = 4 * sum(math.sin(i * math.pi / (2 * n)) ** 2 for i in j)
        w = math.acosh(1 + lam / 2)
        out += a * math.log(2 * (math.cosh(m * w) - math.cos(2 * theta)))
    return out


def exact_case(n, m, z):
    A, d = curl(n, m, z)
    E, K = d.shape
    M = fmpz_mat(A.tolist())
    det = int(M.det())
    C = fmpz_mat((box(n)[1].T @ box(n)[1]).tolist())
    # Compute 2 T_m(I + C/2) by integer recurrence on all edges.
    I = fmpz_mat(np.eye(E, dtype=int).tolist())
    P = 2 * I
    Q = 2 * I + C
    for _ in range(1, m):
        P, Q = Q, (2 * I + C) * Q - P
    # Remove gradient zero modes by evaluating the characteristic polynomial.
    poly = (Q - 2 * int(z) * I).charpoly()
    if z == 1:
        predicted = (-1) ** (E - K) * int(poly[K])
    else:
        value = (-1) ** E * int(poly[0])
        predicted, rem = divmod(value, 4**K)
        assert rem == 0
    assert det == predicted and det > 0
    if z == 1:
        inv = fmpq_mat(M).inv()
        chol = fmpq_mat(fmpz_mat((d.T @ d).tolist())).inv()
        for i in range(K):
            for j in range(K):
                assert inv[E * m - K + i, E * m - K + j] == m * chol[i, j]
    th = 0 if z == 1 else math.pi / 2
    assert abs(math.log(det) - free_log(n, m, th)) < 1e-10
    return dict(
        n=n,
        m=m,
        phase=z,
        dimension=E * m,
        determinant=str(det),
        height_entries=K * K if z == 1 else 0,
    )


def complex_case(n, m, theta):
    A, d = curl(n, m, np.exp(2j * theta))
    fac = cho_factor(A, lower=True)
    actual = 2 * np.log(np.diag(fac[0]).real).sum()
    err = abs(actual - free_log(n, m, theta))
    assert err < 2e-9
    return dict(n=n, m=m, theta=theta, dimension=len(A), error=float(err))


def potential(m, ntheta=128, order=54):
    # Symmetry reduces the octant to 3 subdomains where component 1 is largest.
    # Integrate each subdomain with Duffy variables, q1 scaled by m.
    z, w = roots_legendre(order)
    u = (z + 1) * 0.5
    w = w * 0.5
    a, v = roots_legendre(ntheta)
    thetas = (a + 1) * (np.pi / 2)
    amp = np.sin(thetas) ** 2
    I = np.zeros(ntheta + 1)
    hs = np.r_[amp, 1.0]
    stops = [t for t in (0, 1, 4, 12, 28, 60, 100) if t < m * np.pi] + [min(m * np.pi, 100)]
    for low, high in zip(stops, stops[1:]):
        if high <= low:
            continue
        for qx, wx in zip(low + (high - low) * u, (high - low) * w):
            x = qx / m
            y = x * u
            l = np.sin(y / 2) ** 2
            lam = np.sin(x / 2) ** 2 + l[:, None] + l[None, :]
            omega = 2 * np.arcsinh(np.sqrt(lam))
            r = (1 / np.sinh(0.5 * m * omega) ** 2).ravel()
            wt = (6 * wx * qx**2 / np.pi**3) * (w[:, None] * w[None, :]).ravel()
            I += np.log1p(hs[:, None] * r) @ wt
    tau = np.sqrt(2) * (v @ np.sqrt(I[:-1])) * np.pi / 2
    return dict(m=m, spatial_order=order, scaled_V_half_pi=float(I[-1]), scaled_tension=float(tau))


def main():
    integers = [exact_case(n, m, z) for n in (2, 3) for m in (2, 3, 4) for z in (1, -1)]
    complexes = [
        complex_case(n, m, th) for n, m in ((2, 2), (3, 3), (4, 3)) for th in (0.27, 0.67, 1.46)
    ]
    vals = []
    for m in (2, 3, 4, 6, 8, 12, 24, 64):
        a = potential(m, 48, 18)
        b = potential(m, 72, 26)
        b["quadrature_difference"] = abs(b["scaled_tension"] - a["scaled_tension"])
        vals.append(b)
    obj = dict(
        integer_checks=integers,
        complex_checks=complexes,
        diagnostic_quadrature=vals,
        scaled_V_limit=math.pi**2 / 12,
        scaled_tension_limit=math.pi**2 * math.sqrt(2 / 3) / 3,
    )
    OUT.write_text(json.dumps(obj, indent=2) + "\n")
    print(
        "exact",
        len(integers),
        "height entries",
        sum(c["height_entries"] for c in integers),
        "complex",
        len(complexes),
        "max error",
        max(c["error"] for c in complexes),
    )
    print("m     m^3 V(pi/2)   m^2 tau/sqrt(b)   quadrature check")
    for v in vals:
        print(
            "{:3} {:14.9f} {:14.9f} {:13.3g}".format(
                v["m"], v["scaled_V_half_pi"], v["scaled_tension"], v["quadrature_difference"]
            )
        )
    print("limit", obj["scaled_V_limit"], obj["scaled_tension_limit"])


if __name__ == "__main__":
    main()
