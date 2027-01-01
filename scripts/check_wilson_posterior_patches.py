"""Finite sign-chain checks of conditional prediction with overlapping patches."""
from itertools import product
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")


def close(x, y):
    assert np.allclose(x, y, atol=1.e-10, rtol=1.e-10), (x, y)


def tail_test(kappa, risk, p, tau):
    order = np.argsort(-kappa)
    mass = p[order]
    amount = np.clip(tau - np.cumsum(mass) + mass, 0., mass)
    top = kappa[order] @ amount / tau
    variational = min(a + p @ np.maximum(kappa-a, 0.)/tau
                      for a in np.r_[0., kappa])
    close(top, variational)
    assert p @ risk >= tau
    assert p @ (risk*kappa) <= (p @ risk)*top + 1.e-10


def patches():
    rng = np.random.default_rng(501)
    n = 8
    X = np.array(list(product([-1., 1.], repeat=n)))
    Phi = X[:, 7]
    Z = X[:, 1:5]
    log_prior = .53*np.sum(X*np.roll(X, 1, axis=1), axis=1)
    count = 0
    tails = 0
    for s in (0., .2, .9, 1.5, 4.):
        kappa, risk = [], []
        for h in rng.normal(size=(31, 4)):
            log_p = log_prior + np.sqrt(s)*(Z @ h) - .5*s*(Z**2).sum(axis=1)
            p = np.exp(log_p-log_p.max())
            p /= p.sum()
            M = np.zeros_like(Z)
            for j in range(1, 5):
                # Free sites j-1, j, j+1. Distinct cores use overlapping interiors.
                wall = X[:, [(j-2) % n, (j+2) % n]]
                for values in product([-1., 1.], repeat=2):
                    idx = np.all(wall == values, axis=1)
                    M[idx, j-1] = (p[idx] @ X[idx, j])/p[idx].sum()
            close(p @ M, p @ Z)
            centered = M-p @ M
            cross = (p*(Phi-p @ Phi)) @ Z
            close(cross, (p*(Phi-p @ Phi)) @ centered)
            K = (centered.T*p) @ centered
            projected = np.zeros_like(centered)
            for val in (-1., 1.):
                idx = Phi == val
                projected[idx] = p[idx] @ centered[idx] / p[idx].sum()
            Ksmall = (projected.T*p) @ projected
            assert np.linalg.eigvalsh(K-Ksmall)[0] >= -1.e-10
            norm = np.linalg.eigvalsh(K)[-1]
            assert norm <= np.abs(K).sum(axis=1).max()+1.e-10
            variance = 1-(p @ Phi)**2
            assert cross @ cross <= variance*norm+1.e-10
            kappa.append(norm)
            risk.append(variance)
            count += 1
        weights = rng.uniform(.4, 1., size=len(risk))
        weights /= weights.sum()
        for tau in (.037, .089, .151):
            tail_test(np.array(kappa), np.array(risk), weights, tau)
            tails += 1
    return count, tails


def lag_test():
    count = 0
    for N in (32, 64, 128):
        q = np.array([1., .999, .997, .81, .21, .15, .09])
        z = lambda t: np.sum(q**t)
        for L in range(1, N//4+1):
            bound = 2*L/N*np.log(z(N//2)/z(N))
            assert np.log(z(N-L)/z(N)) <= bound+1.e-12
            assert 1-z(N+L)/z(N) <= bound+1.e-12
            count += 1
    return count


if __name__ == "__main__":
    patch_count, tail_count = patches()
    print(json.dumps(dict(overlapping_patch_examples=patch_count,
                          tail_examples=tail_count, lag_examples=lag_test()),
                     sort_keys=True, indent=2))
