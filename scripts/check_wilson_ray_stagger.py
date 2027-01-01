"""Finite algebra for the staggered odd-trace argument."""
from collections import Counter
import json
import math

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rng = np.random.default_rng(80322)
checks = Counter()


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2.e-12, rtol=1.e-9)


def schatten(A, p):
    sv = np.linalg.svd(A, compute_uv=False)
    if sv[0] == 0:
        return 0.
    return sv[0] * np.sum((sv/sv[0])**p)**(1./p)


def le(a, b):
    assert a <= b + 1.e-10*(1.+abs(b)), (a, b)


def test(n, P, w, g, t):
    E = rng.exponential(.04, n)
    E[0] = 0.
    E[1:n//2] = rng.uniform(0., 18./P, n//2-1)
    eps = rng.choice([-1., 1.], n)
    eps[0], eps[1] = 1., -1.
    odd = eps < 0

    def Q(a):
        assert a >= 0
        return np.exp(-a*E)

    def random_matrix():
        return (rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))/math.sqrt(2*n)

    Z = sum(Q(P))
    R, G = random_matrix(), random_matrix()
    A = eps[:, None]*R*eps-R
    for q in (4, 6, 10):
        h = 2.
        def norm(p, offset=h):
            return schatten(Q(offset)[:, None]*A*Q(P/p-w-offset), p)/Z**(1./p)
        f = 1./(q-1)
        le(norm(q), norm(2)**f * norm(2*q)**(1.-f))
        le(norm(2*q), max(norm(2*q, 0.), norm(2*q, P/(2*q)-w)))
        checks["transverse_interpolation"] += 1

    q = 2*math.ceil(P/(2*w))
    assert w-1 <= P/q <= w
    extended = R*Q(P/q-(w-1))
    le(schatten(R*Q(1), P/w)/Z**(w/P), schatten(extended, q)/Z**(1./q))
    checks["slab_padding"] += 1

    W = 2*w+g
    F = (R*Q(g)) @ G
    Fp = (R*Q(g)) @ (eps[:, None]*G*eps)
    Fodd = (R*(Q(g)*odd)) @ G
    close(2*Fodd, F-Fp*eps)
    u, B = 1.2*math.log(P), .033
    U = Q(u)[odd].sum()*math.exp(u*B)
    for K in (.125, 1.1, 7., 64.):
        cut = max(0., math.log(K*U/Z))
        high = P*E >= cut
        if cut > 0:
            le(np.sum(~high), K*U)
        else:
            assert high.all()
        def dressed(X):
            return Q(t/2)[:, None]*X*(Q(P/2-W-t/2)*high)/math.sqrt(Z)
        lhs, rhs = dressed(F), dressed(Fp)
        val = schatten(dressed(Fodd), 2)**2
        mixed = np.vdot(lhs, rhs*eps).real
        close(4*val, np.sum(abs(lhs)**2+abs(rhs)**2)-2*mixed)
        le(np.sum(abs(lhs)**2), 4*val+2*abs(mixed))
        checks["parity_projections"] += 1

        def probe(p):
            return (Q(g)*odd)[:, None]*G*(Q(P/p-w-g)*high)
        def T(p):
            return schatten(probe(p), p)/Z**(1./p)
        p = P/(w+t/2)
        ell = 1./(.5-1./p)
        lam = 4./p
        le(T(ell), T(2)**(1-lam)*T(4)**lam)
        le(math.sqrt(val), schatten(Q(t/2)[:, None]*R, p)/Z**(1./p)*T(ell))
        checks["source_interpolation"] += 1
        theta = 1.-2*w/P
        assert theta*P > u+2*g
        small = E[:, None] - E[None, :] < B
        mass = abs(probe(2))**2/Z
        close(T(2)**2, mass.sum())
        zero = np.sum(abs(G*Q(P/2-w))**2)/Z
        le(mass[~small].sum(), zero*math.exp(-2*g*B))
        row_factor = np.linalg.norm(G, ord=2)**2/Z**(2*w/P)
        cap = U*math.exp(-theta*(math.log(Z)+cut)+(u+2*g)*cut/P)
        le(mass[small].sum(), row_factor*cap)
        le(cap, math.exp((1.-theta)*math.log(K*U)+(u+2*g)*cut/P)/K)
        checks["energy_truncation"] += 1


def delays():
    for k in (2, 4, 8, 16, 32, 64):
        for j in (1, 2, 5, 17):
            t, shift = 8, k*j
            rows = t+2*shift*np.eye(k, dtype=int)
            while len(rows) > 1:
                a, b = rows[::2], rows[1::2]
                assert ((a-b) % 4 == 0).all()
                origin = (a-b)//4
                rows = (a+b)//2
                assert (a//2-origin == rows//2).all()
                assert (-b//2-origin == -rows//2).all()
                checks["midpoint_pairs"] += len(rows)
            assert (rows == t+2*j).all()
        for m in (.1, .5, 1., 3.):
            mp = 1.01*m
            a0 = .5*(mp+m)
            b, B = (k+math.sqrt(k))*mp, (1+math.sqrt(k))*mp
            close(k/b+1/B, 1/mp)
            close(b+B, (math.sqrt(k)+1)**2*mp)
            r = .5*(k*a0/(B-a0)+b/a0-k)
            assert (k+r)*a0 < min(b, r*B)
            checks["energy_parameters"] += 1


if __name__ == "__main__":
    for n in (6, 10, 16):
        for P in (512, 1024, 4096):
            for w in (3, 5, 7):
                for g in (1, 5, 13):
                    test(n, P, w, g, 8)
    delays()
    print(json.dumps(dict(scope="Finite algebra only. No Wilson upper bound.",
                          checks=dict(checks)), sort_keys=True, indent=2))
