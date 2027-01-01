"""Numerical finite checks for WILSON_SHIFT_SPECTRAL.md. No continuum data."""
from collections import Counter
import json

import numpy as np

if not __debug__:
    raise RuntimeError("Run checks with assertions enabled")

rng = np.random.default_rng(187354)
counts = Counter()


def close(a, b, tol=2e-8):
    assert np.allclose(a, b, atol=tol, rtol=tol), np.max(np.abs(a - b))


def below(a, b):
    assert a <= b + 1e-7 * (1 + abs(b)), (a, b)


def transfer(n, m, scale):
    swap = np.arange(m) ^ 1
    raw = rng.uniform(size=(m, m))
    raw = raw @ raw.T + scale * np.eye(m)
    q = raw + raw[swap][:, swap]
    q /= np.linalg.eigvalsh(q)[-1]
    even = (q + q[swap]) / 2
    odd = (q - q[swap]) / 2
    g, f, full = [[np.eye(m)] for _ in range(3)]
    for _ in range(2*n):
        g.append(g[-1] @ even)
        f.append(f[-1] @ odd)
        full.append(full[-1] @ q)
        close(g[-1]+f[-1], full[-1])
    z0 = np.trace(full[-1])
    z = np.trace(g[-1])
    rho = (f[n]**2).sum() / z
    p = 1 + rho
    close(z0, p*z)
    r = -np.log(rho)
    xi = np.empty(n)
    ordinary = np.empty((n, n))
    scores = [None]
    for i in range(1, n+1):
        w = f[i] / g[i]
        xi[i-1] = (w**2 * g[i] * g[2*n-i]).sum() / z
        scores.append(w)
    s = -np.log(xi)
    close(s[-1], r)
    assert np.all(np.diff(s) >= -1e-8)
    for i in range(1, n+1):
        for j in range(i, n+1):
            w = scores[j]
            # Split the even and odd products before summation to avoid cancellation.
            odd_obs = ((g[i]*scores[i]) @ f[j-i] * g[2*n-j] * w).sum()
            even_obs = ((f[i]*scores[i]) @ g[j-i] * f[2*n-j] * w).sum()
            obs = (odd_obs + even_obs)/z0
            direct = ((full[i]*scores[i]) @ full[j-i] * full[2*n-j] * w).sum()/z0
            close(direct, obs, tol=1e-11)
            ordinary[i-1,j-1] = ordinary[j-1,i-1] = obs
            # The second arm, with its terminal sign, contributes f[2*n-j].
            correction = ((g[i]*scores[i]**2) @ full[j-i] * f[2*n-j] * w).sum()/z
            close(p*obs/xi[j-1], 1+correction/xi[j-1])
            counts["ordinary_pair_products"] += 1
    v = ordinary.diagonal()
    mscale = (p*v/xi)**(-0.5)
    below(np.abs(np.diff(mscale)).sum(), 5)
    gram = ordinary / np.sqrt(np.outer(v, v))
    c = np.ones(n)
    c[[0,-1]] = 0.5
    alt = c * (-1.)**np.arange(n)
    K = np.exp(-np.abs(s[:,None]-s[None,:])/2)
    below(alt @ K @ alt, r/4)
    below((n-1)**2/(1+r/4), c @ K @ c)
    below(alt @ gram @ alt, (np.sqrt(r)/2 + 1 + 3*np.sqrt(2))**2)
    below((n-1)**2/(9+r/4), c @ gram @ c)
    dif = np.diff(np.eye(n), axis=0)
    assert np.linalg.eigvalsh(np.diag(np.diff(s))-dif@K@dif.T)[0] >= -1e-8
    counts["transfer_profiles"] += 1


def gaussian(l, beta):
    # Precision matrix of a pinned line. Every mixed interaction costs <= beta.
    a = rng.uniform(-beta, beta, size=l-1)
    K = np.diag(np.r_[abs(a), 0] + np.r_[0, abs(a)] + rng.uniform(.03, 1., size=l))
    K += np.diag(a, 1)+np.diag(a, -1)
    inv = np.linalg.inv(K)
    b = rng.normal(size=l)
    raw = rng.normal(size=(l,l))
    H = (raw+raw.T)/2
    # h(x) = b.x + x.H.x/2, A_t h = (Kx)_t (b+Hx)_t - H_tt.
    E = np.outer(b,b) + H @ inv @ H
    # Gaussian fourth-moment formula and mixed generator identity.
    cross = K * E + H**2
    phi = rng.uniform(-1, 1, size=l)
    one = np.ones(l)
    val = phi @ cross @ phi - phi**2 @ cross @ one
    close(val, -np.triu((phi[:,None]-phi[None,:])**2*cross, 1).sum())
    below(val, beta*(np.diff(phi)**2*np.sqrt(E.diagonal()[1:]*E.diagonal()[:-1])).sum())
    sign = (-1.)**np.arange(l)
    x = rng.normal(size=l)
    below(x @ np.linalg.solve(K+4*beta*np.eye(l),x), (sign*x) @ inv @ (sign*x))
    i = l//2
    for d in range(1,i+1):
        inside = slice(i-d+1, i+d)
        q = np.linalg.inv(K[inside,inside])[d-1,d-1]
        lam = np.sqrt(2)*beta if d == 1 else 2*beta*(1-np.cos(np.pi/(2*d)))
        below(np.linalg.inv(K+lam*np.eye(l))[i,i], q)
        counts["strip_inequalities"] += 1
    counts["gaussian_chains"] += 1


def prod(x, y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:],
                 x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])]


def unit(x):
    return x / np.linalg.norm(x)


def hol(array):
    x = np.array([1.,0.,0.,0.])
    for y in array:
        x = prod(x, y)
    return x


def gauge(l, offset):
    arr = np.stack([unit(rng.normal(size=4)) for _ in range(l)])
    inv = np.array([1.,-1.,-1.,-1.])
    reflected = arr[(offset-1-np.arange(l)) % l] * inv
    v = unit(np.r_[0.,hol(arr)[1:]])
    w = unit(np.r_[0.,hol(reflected)[1:]])
    candidate = np.array([1.,0.,0.,0.])-prod(v,w)
    if np.linalg.norm(candidate) < 1e-9:
        candidate = np.r_[0., np.cross(v[1:], np.eye(3)[np.argmin(abs(v[1:]))])]
    g0 = g = unit(candidate)
    for x, y in zip(arr, reflected):
        next_g = prod(prod(x*inv, g), y)
        close(prod(prod(g,y), next_g*inv), x)
        g = next_g
    close(g, g0)
    counts["gauge_restorations"] += 1


for n in (4, 6, 13, 29):
    for m in (2, 4, 8):
        for scale in (0.2, 1., 7., 100., 3000.):
            transfer(n,m,scale)
for length in (5, 9, 19, 33):
    for _ in range(12):
        gaussian(length, rng.uniform(.1,8.))
        gauge(length+1, 0)
        gauge(length+1, rng.integers(1,length+1))
print(json.dumps(counts, indent=2, sort_keys=True))
