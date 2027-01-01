"""Numerical checks for WILSON_SHIFT_PAIR_FORCE.md. No refining mass estimate."""
import json
from math import pi
import numpy as np

if not __debug__:
    raise RuntimeError("Checks require assertions")


def rule(right, order):
    points, weights = np.polynomial.legendre.leggauss(order)
    return right * (1 + points) / 2, right * weights / 2


def langevin(u):
    small = u < 0.002
    result = np.empty_like(u)
    x = u[small]
    result[small] = x * (1/3 - x*x/45 + 2*x**4/945)
    x = u[~small]
    result[~small] = 1 + 2 / np.expm1(2*x) - 1/x
    return result


def pair(beta, order):
    # a=b=5 times the north pole. Integrate the relative S^2 angle exactly.
    root = np.sqrt(beta)
    t, w = rule(min(pi, 11/root), order)
    h = np.sin(t)
    z = np.cos(t)
    m = -2 * np.sin(t/2)**2
    base = h*h*w
    q = beta * np.outer(h, h)
    exponent = beta*(6*(m[:,None]+m[None,:])+np.outer(m,m)) + q
    p = np.outer(base, base) * np.exp(exponent) * (-np.expm1(-2*q))/(2*q)
    p /= p.sum()
    np.testing.assert_allclose(p, p.T, atol=1e-14)
    v = p.sum(axis=0)
    k = p / v[None,:]
    cond_h = h @ (k * langevin(q))
    # One radial reading f=beta*(1-x_0), and one transverse f=sqrt(beta)*x_1.
    f = -beta*m
    d_rad = v @ (f**2 - (f @ k)**2)
    j_rad = (beta/6) * (v @ (cond_h**2))
    d_lin = (beta/3) * (v @ (h**2 - cond_h**2))
    j_lin = (v @ ((z @ k)**2 + (2/3)*cond_h**2))/6
    assert 0 < j_rad <= d_rad and 0 < j_lin <= d_lin
    # The one-link spectral lower bound at the exact conditional staple.
    ab = np.sqrt(36 + 10*m)
    lam = np.maximum(beta*ab + 0.5, 3 - beta*ab)
    lhs_rad = v @ (lam * (f**2 @ k - (f @ k)**2))
    lhs_lin = (beta/3) * (v @ (lam * (h**2 @ k - cond_h**2)))
    assert lhs_rad <= beta**2 * (v @ (h**2)) + 1e-8
    assert lhs_lin <= beta * (1 - (v @ (h**2))/3) + 1e-8
    return j_lin/d_lin, j_rad/d_rad


def one_link(t):
    x, w = rule(min(pi, 14/np.sqrt(max(1,t))), 100)
    z = np.cos(x)
    v = w * np.sin(x)**2 * np.exp(-2*t*np.sin(x/2)**2)
    v /= v.sum()
    lb = max(t+0.5, 3-t)
    # Three radial polynomials with their means removed.
    u = max(1,t) * 2*np.sin(x/2)**2
    du = max(1,t) * np.sin(x)
    ps = np.array([u**j for j in range(1,4)])
    dp = np.array([j*u**(j-1)*du for j in range(1,4)])
    c = ps - (ps @ v)[:,None]
    def verify(a, b):
        assert np.linalg.eigvalsh(a-lb*b)[0] >= -1e-8
    verify((dp*v) @ dp.T, (c*v) @ c.T)
    # Degree-one angular sector with a polynomial radial multiplier.
    ps = np.array([u**j for j in range(3)])
    dp = np.array([np.zeros_like(u),du,2*u*du])
    d = z*ps + np.sin(x)*dp
    verify((d*v) @ d.T + 2*(ps*v) @ ps.T, (ps*v*np.sin(x)**2) @ ps.T)
    return 3/(v @ (np.sin(x)**2))-1-t


def check_kernel(rng):
    n = rng.integers(2, 41)
    h = rng.uniform(0, 50)
    points = np.sort(h*rng.uniform(size=n))
    masses = rng.uniform(size=n)
    K = np.exp(-np.abs(points[:, None]-points[None, :])/2)
    assert masses@K@masses >= masses.sum()**2/(1+h/4)-1e-12
    # Adjacent times share raw spatial slots. Sample bridge derivatives in R^4.
    tc = rng.uniform(size=(9,1))
    p = rng.normal(size=(n,9,4))
    stacked = np.zeros((n+1,4))
    stacked[:-1] += ((1-tc)*p).mean(axis=1)
    stacked[1:] += (tc*p).mean(axis=1)
    assert (stacked**2).sum() <= (p**2).sum()/9+1e-12


def main():
    data = {}
    for b in (0.25, 1, 4, 16, 256, 4096, 65536, 1048576):
        y = pair(b, 104)
        np.testing.assert_allclose(pair(b, 72), y, atol=1e-10, rtol=1e-10)
        data[str(b)] = [round(x, 8) for x in y]
    np.testing.assert_allclose(y, [1,2/37], atol=2e-6, rtol=1e-6)
    ts = (0, 0.2, 1, 1.25, 2, 5, 20, 500, 60000)
    for t in ts:
        a = one_link(t)
    assert abs(a-.5) < 5e-5
    rng = np.random.default_rng(121431)
    for _ in range(200):
        check_kernel(rng)
    print(json.dumps(dict(
        pair_ratios_linear_then_radial=data,
        one_link_trials=len(ts),
        kernel_and_gradient_trials=200,
    ),indent=2))


if __name__ == "__main__":
    main()
