"""Small finite checks for the moving-cut change of gauge representative."""
import json

import numpy as np


if not __debug__:
    raise RuntimeError("Do not disable the checks")


def close(a, b, tol=2.e-9):
    assert np.allclose(a, b, atol=tol, rtol=tol), (a, b)


def mul(p, q):
    a, b = p[0], q[0]
    x, y = p[1:], q[1:]
    return np.r_[a*b-x@y, a*y+b*x+np.cross(x, y)]


def unit(x):
    return x/np.linalg.norm(x)


def exp_pure(v):
    r = np.linalg.norm(v)
    return np.r_[np.cos(r), np.sinc(r/np.pi)*v]


def adj(q):
    return q*np.array([1., -1., -1., -1.])


def finite_block(rng, q):
    # A path with both ends pinned. The two pinned vertices are distinct.
    a = q+1
    n = 4*a
    directions = np.array([unit(rng.normal(size=4)) for _ in range(a)])
    noise = rng.normal(size=n)
    rad = np.zeros((n, n))
    for j, v in enumerate(directions):
        rad[4*j:4*j+4, 4*j:4*j+4] = np.outer(v, v)

    def pad(x):
        return np.vstack([np.zeros(3), x.reshape(q, 3), np.zeros(3)])

    def orbit(m, x):
        u = np.column_stack((np.zeros(q+2), pad(x)))
        return np.array([mul(u[i], m[i])-mul(m[i], u[i+1])
                         for i in range(a)]).ravel()

    def transport(arr, x):
        u = [exp_pure(v) for v in pad(x)]
        return np.array([mul(mul(u[i], arr[i]), adj(u[i+1]))
                         for i in range(a)])

    def ordered_product(arr):
        out = np.array([1., 0., 0., 0.])
        for row in arr:
            out = mul(out, row)
        return out

    prices = rng.uniform(.1, 2., size=(a, 1))
    for t in (10., 40., 160.):
        m = (2*t-prices/t)*directions
        eps = .08/t
        L = np.column_stack([orbit(m, e) for e in np.eye(3*q)])
        assert np.linalg.matrix_rank(L) == 3*q
        K = np.linalg.pinv(L)
        Pg = L@K
        P = np.eye(n)-rad-Pg
        close(rad@Pg, 0.)
        close(P.T, P)
        close(P@P, P)
        close(np.trace(P), 3*a-3*q)

        def change(x, check=False):
            assert np.linalg.norm(x) < t  # Within the cutoff plateau.
            y = m+(1.+eps)*x.reshape(a, 4)
            sq = (y*y).sum(axis=1, keepdims=True)
            processed = y*(1.-eps*(sq-4*t*t)/(sq+4*t*t))
            out = transport(processed, -eps*(K@x))
            if check:
                close(ordered_product(out/(2*t)), ordered_product(processed/(2*t)))
                close(np.linalg.norm(out, axis=1), np.linalg.norm(processed, axis=1))
            return (out-m).ravel()

        y = change(noise, True)
        W = (y-noise)/eps
        h = 1.e-3
        DT = np.column_stack([(change(noise+h*e)-change(noise-h*e))/(2*h)
                              for e in np.eye(n)])
        J = (DT-np.eye(n))/eps
        sign, logdet = np.linalg.slogdet(DT)
        assert sign > 0
        ell = .5*(y@y-noise@noise)-logdet
        A = noise@W-np.trace(J)
        B = W@W+np.trace(J@J)
        assert abs(ell-eps*A-.5*eps**2*B) < (2*n*eps**3+1.e-12)
        err = np.linalg.norm(W-P@noise)+np.linalg.norm(J-P)
        if t > 10.:
            assert err < .41*prev
        prev = err


def gaussian_identity(rng):
    # Non-symmetric Jacobians, so Tr(J^2) and the squared HS norm can differ.
    x, w = np.polynomial.hermite_e.hermegauss(8)
    c, d = rng.normal(size=(2, 2)), rng.normal(size=(2, 2))
    offset = rng.normal(size=2)
    first = second = mixed = 0.
    for i, u in enumerate(x):
        for j, v in enumerate(x):
            z = np.array([u, v])
            W = offset+c@z+d@(z*z)
            J = c+2*d*z
            A = z@W-np.trace(J)
            B = W@W+np.trace(J@J)
            p = w[i]*w[j]/(2*np.pi)
            first += p*A
            second += p*A**2
            mixed += p*B
    close(first, 0.)
    close(second, mixed)


def main():
    rng = np.random.default_rng(6011)
    for q in (1, 2, 4):
        for _ in range(6):
            finite_block(rng, q)
    for _ in range(60):
        gaussian_identity(rng)
    print(json.dumps(dict(pinned_paths=18, changes_of_variables=54,
                          gaussian_polynomial_fields=60,
                          scope="Finite checks only. No Wilson mass estimate."),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
