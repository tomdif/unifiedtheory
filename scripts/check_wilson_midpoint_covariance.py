"""Checks for the conditional covariance identity and the wall denominator bound."""
from fractions import Fraction as F
import json

import numpy as np

from check_wilson_midpoint_trace import close, feature

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exponents():
    count = 0
    for N in range(512, 8193, 8):
        m = N//8
        k2 = 2*((3*N+15)//32)+1
        assert k2-2 < F(3*N, 16) <= k2
        for k, t in ((N//4-1, F(7, 9)), (k2, F(N-m, N-m+k2))):
            p = N-t*k/(1-t)
            T = N-k
            assert k % 2 and 3*m <= 2*k <= N//2
            assert k-F(m, 2) >= m and p >= m
            assert 2*(1-t)*p + (2*t-1)*(T+2*k) == T
            if k == k2:
                assert p == m and 0 <= F(14, 17)-t <= F(2, N)
            else:
                assert 3*(1-t)-t == -F(1, 9)
            count += 1
    assert 3-4*F(14, 17) == -F(5, 17)
    return count


def transfer(n, rng, k=7, m=4, N=32):
    # Generic symmetric step, separately bounded real marks.
    a = rng.uniform(.001, .24, size=(n, n))
    a += np.eye(n)*rng.uniform(.5, 5., size=n)
    a /= np.linalg.norm(a, 2)
    Q = a@a.T
    T = N-k
    l = (k-1)//2
    t = 7/9
    p = N-t*k/(1-t)
    eigen, h = np.linalg.eigh(Q)
    assert eigen.min() > 0.

    def power(r):
        return (h*eigen**r)@h.T

    def diag(r):
        return (h**2)@(eigen**r)

    pos = lambda r: np.linalg.matrix_power(Q, r)
    z = lambda r: (eigen**r).sum()
    _, v, _ = feature(Q, T)
    w = pos(k)@v
    M = v@w
    assert np.all(w**2*z(T) >= diag(T+2*k)-1.e-11)
    assert np.all(diag(T)**.5 <= diag(p)**(1-t)*diag(T+2*k)**(t-.5)+1.e-11)
    marks = rng.uniform(-1., 1., size=(2*n, n, n))
    marked = Q*(marks+marks.transpose(0, 2, 1))/2
    center = np.trace(marked@pos(m-1), axis1=1, axis2=2)/z(m)
    mat = marked-center[:, None, None]*Q
    loss = sum(np.einsum("eij,fji->ef", mat@pos(j), mat@pos(m-2-j))
               for j in range(m-1))
    L = power((m-2)/4)
    outer = (L@mat@L).reshape(2*n, -1)
    assert np.linalg.eigvalsh(loss-(m-1)*outer@outer.T).min() >= -1.e-10
    bound = np.linalg.eigvalsh(loss).max()/(m-1)
    B = pos(l)@mat@pos(l)@v
    sq = (B*B).sum(axis=0)
    assert np.all(sq <= bound*diag(k-m/2)+1.e-11)
    assert np.all(sq <= 4*len(marks)*w**2+1.e-11)
    q = v*w/M
    value = B/w[None, :]
    actual = ((value**2)@q-(value@q)**2).sum()
    est = ((4*len(marks))**(1-t)*bound**t*z(T)**(t-1)
           *z(p)**(1-t)*z(k-m/2)**t/M)
    assert actual <= est+1.e-10


def gaussian(n, b, rng):
    # A symmetric scalar experiment with the left end labeling a mixture.
    Z = np.array([-1.5, -1., 0., 1., 1.5])
    mass = rng.uniform(.01, 1., (n, 5))
    mass = (mass+mass[:, ::-1])/(2*mass.sum())
    grid = .025*np.arange(-520, 521)[:, None]

    def moments(s):
        L = np.exp(-.5*(grid-np.sqrt(s)*Z)**2)/np.sqrt(2*np.pi)
        p = L@mass.T
        mean = (L*Z)@mass.T/p
        var = (L*(Z*Z))@mass.T/p-mean**2
        q = p.sum(axis=1)
        h = p/q[:, None]
        wt = q*.025
        close(wt.sum(), 1.)
        z = (h*mean).sum(axis=1)
        avg = (h*var).sum(axis=1)
        K = (h*(mean-z[:, None])**2).sum(axis=1)
        v2 = (h*(var-avg[:, None])**2).sum(axis=1)
        return np.array([wt@K, wt@(K*K), wt@(K*avg), wt@v2])

    first = moments(0.)
    close(first[:3], 0.)
    close(moments(1.e-7)[0]/1.e-7, first[-1], 1.e-6)
    t, w = np.polynomial.legendre.leggauss(44)
    data = np.array([moments(b*(u+1)/2) for u in t])
    _, square, cross, source = (b/2*w)@data
    end = moments(b)[0]
    close(end+square+2*cross, source, 5.e-8)
    assert ((b/2*w)@np.sqrt(data[:, 1]))**2 <= b*(source-end)+1.e-7


def main():
    rng = np.random.default_rng(5801)
    count = 0
    for n in range(2, 10):
        for _ in range(24):
            transfer(n, rng)
            count += 1
    for i in range(16):
        gaussian(2+i % 5, .05+.1*i, rng)
    print(json.dumps(dict(finite_transfers=count, rational_cases=exponents(),
                          scalar_gaussian_models=16,
                          scope="Diagnostics only. No proof of the Wilson susceptibility."),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
