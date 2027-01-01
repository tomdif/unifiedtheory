"""Exact posterior identities and quadrature for WILSON_ROTATION_STABILITY.md."""
from fractions import Fraction as Q
from math import factorial, sqrt
from random import Random
import json

import numpy as np

if not __debug__:
    raise RuntimeError('Run without -O for the checks')


def posterior():
    """Arbitrary unnormalized neighbor weights, with two independent draws."""
    rng = Random(7839)
    for _ in range(256):
        n = rng.randrange(2, 10)
        weights = [Q(rng.randint(1, 12), 10**rng.randrange(1, 8)) for _ in range(n)]
        h = sum(weights)
        g = [rng.randrange(-100, 100) for _ in range(n)]
        u = [rng.randrange(-70, 71) for _ in range(n)]

        def mean(f):
            return sum(w*y for w, y in zip(weights, f))/h

        m, l = mean(g), mean(u)
        v = mean([(x-m)**2 for x in g])
        c = mean([(s-l)**2 for s in u])
        grad = mean([(x-m)*(s-l) for x, s in zip(g, u)])
        assert grad**2 <= v*c
        # Differentiate h^2 Var(g) both before and after normalizing the rows.
        w = h*h*v
        derivative = 2*l*w + h*h*mean([(x-m)**2*(s-l) for x, s in zip(g, u)])
        records = [(weights[i]*weights[j]*(g[i]-g[j])**2/2, u[i]+u[j])
                   for i in range(n) for j in range(n)]
        assert w == sum(a for a, _ in records)
        assert derivative == sum(a*s for a, s in records)
        assert derivative**2 <= w*sum(a*s*s for a, s in records)
    assert 304*176 < sum(Q(11**j, factorial(j)) for j in range(18))
    assert 4*352 < 38**2
    assert 4*24 + 4*4 + 2*96 == 304
    return 256


def quadrature():
    """An even two-well circle kernel. The mesh only samples the orbit identities."""
    n = 96
    x = (2*np.pi/n)*np.arange(n)
    t = x[:, None]
    y = x[None, :]
    checks = 0
    rows = []
    for b in [1, 2, 4, 6]:
        H = 3*b
        log_kernel = b*(np.cos(t-y)+(np.cos(2*t)+np.cos(2*y))/2-2)
        U = -b*(np.sin(t-y)+np.sin(2*t))
        XU = -b*(np.cos(t-y)+2*np.cos(2*t))
        assert np.max(abs(XU)) <= H+1e-12
        K = np.exp(log_kernel)
        m = n//2
        eig, vec = np.linalg.eigh(K[:m, :m]+K[:m, m:])
        h = np.tile(abs(vec[:, -1]), 2)/sqrt(2)
        K /= eig[-1]
        assert np.min(h) > 0
        assert np.max(abs(K@h-h)) < 1e-13
        # Define row weights independently of any Perron roundoff error.
        r = K*h[None, :]
        r /= r.sum(axis=1)[:, None]
        L = np.sum(r*U, axis=1)
        C = np.sum(r*(U-L[:, None])**2, axis=1)
        XL = np.sum(r*(U**2+XU), axis=1)-L**2
        assert np.min(XL) >= -H-1e-11
        assert np.max(abs(C-XL+np.sum(r*XU, axis=1))) < 1e-11
        for name, a in [('slow', np.tanh(b*np.cos(x))),
                        ('rare', np.eye(n)[n//4]),
                        ('complex', np.sin(2*x)+1j*np.cos(3*x))]:
            g = a/np.linalg.norm(h*a)
            F = r@g
            G = np.sum(r*(U-L[:, None])*(g[None, :]-F[:, None]), axis=1)
            V = np.sum(r*abs(g[None, :]-F[:, None])**2, axis=1)
            assert np.max(abs(G)**2 - C*V) <= 1e-9*max(1., np.max(C*V))
            w = h**2*V
            loss = w.sum()
            assert abs(loss-(1-np.linalg.norm(h*F)**2)) < 3e-14
            # Conditional two-copy weights and the exact directional derivative.
            r1 = h[:, None]*r
            w_pair = np.zeros(n)
            xw = np.zeros(n)
            for i in range(n):
                pair = r1[:, i, None]*r1*abs(g[i]-g[None, :])**2/2
                w_pair += np.sum(pair, axis=1)
                xw += np.sum(pair*(U[:, i, None]+U), axis=1)
            np.testing.assert_allclose(w_pair, w, rtol=1e-10, atol=2e-15)
            assert np.sum(abs(xw)) <= sqrt(2*H)*loss + 1e-13
            grad = np.dot(h**2, abs(G)**2)
            assert grad <= 40*H*loss*sqrt(1+np.log(1/loss))
            for step in [1, 2, 3, 6]:
                d = step*2*np.pi/n
                shift = (np.arange(n)+step) % n
                D = np.dot(np.minimum(h**2, h[shift]**2), abs(F-F[shift])**2)/4
                B = 4*sqrt(H)
                assert D <= np.exp(2*B*d+H*d*d)*(d*d*grad/4+80*np.exp(-B*B/(16*H)))
                checks += 1
            if name == 'slow':
                rows.append(dict(b=b, loss=float(f'{loss:.8g}'),
                                 squared_derivative=float(f'{grad:.8g}')))
    return dict(orbit_points=n, accepted_checks=checks, rows=rows)


if __name__ == '__main__':
    print(json.dumps(dict(exact_pairs=posterior(), circle=quadrature()),
                     indent=2, sort_keys=True))
