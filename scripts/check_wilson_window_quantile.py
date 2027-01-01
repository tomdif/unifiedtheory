"""Check two-window truncation and momentum projection on finite translation orbits."""
import json
from collections import Counter
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")
rng = np.random.default_rng(81003)
counts = Counter()


def close(a, b):
    np.testing.assert_allclose(a, b, atol=1e-11, rtol=2e-9)


def le(a, b):
    assert (np.asarray(a) <= np.asarray(b)*(1.+2.e-9)+1.e-11).all()


def model(n, d, strength):
    # A A* commutes with cyclic translation. Mix the orbit types.
    A = np.eye(n*d)
    for j in range(n):
        A += np.kron(np.roll(np.eye(n), j, axis=0),
                     strength*rng.uniform(.1, 1., (d, d))/(n*d))
    Q = A @ A.T
    Q /= np.linalg.eigvalsh(Q)[-1]
    vectors, vals = [], []
    for m in range(n):
        plane = np.exp(2j*np.pi*m*np.arange(n)/n)/np.sqrt(n)
        J = np.kron(plane[:, None], np.eye(d))
        e, U = np.linalg.eigh(J.conj().T@Q@J)
        assert min(e) > 0
        vectors.append(J@U)
        vals.append(e)
    phi = np.column_stack(vectors)
    E = -np.log(np.minimum(1., np.concatenate(vals)))
    close((phi*np.exp(-E))@phi.conj().T, Q)
    return phi, E


def check(n, d, strength, P, t):
    phi, E = model(n, d, strength)
    N, w = n*d, 1
    e = P-2*w-t
    assert e >= P/2
    label = np.repeat(np.arange(n), d)
    x, y = np.indices((N, N)).reshape(2, -1)
    mask = label[:, None] == label[None, :]
    Z = np.exp(-P*E).sum()
    p = np.exp(-P*E)/Z

    def kernel(time, keep=True):
        return (phi*(np.exp(-time*E)*keep))@phi.conj().T

    M = kernel(w).real
    factor = np.outer(M[x, y], M[x, y])/Z
    mu = M[x, y]*kernel(P-w).real[x, y]/Z
    a = np.sqrt(kernel(P).real.diagonal()/Z)
    g = M@a
    sigma = M[x, y]*a[x]*g[y]
    close(mu.sum(), 1.)
    le(sigma.sum(), 1.)
    assert min(mu) > 0 and min(sigma) > 0
    kzero = kernel(t, label == 0).real
    zzero = np.exp(-2*t*E[label == 0]).sum()
    close((kzero**2).sum(), zzero)
    masks = [E <= h for h in (.002, .075, .25, .8, max(E)+.01)]
    masks += [rng.random(N) > .3, E > .15, label == 1]

    for S in masks:
        if not S.any():
            continue
        weight = p[S].sum()
        H = E[S].max()
        Kt, Ke = kernel(t), kernel(e, S)
        average = np.zeros_like(factor, dtype=complex)
        fourier = np.zeros_like(average)
        envelope = np.zeros_like(Kt.real)
        for m in range(n):
            xt, yt = (x+m*d) % N, (y+m*d) % N
            average += Kt[np.ix_(y, yt)]*Ke[np.ix_(x, xt)].conj()/n
            F = kernel(t, label == m)
            R = kernel(e, S & (label == m))
            fourier += F[np.ix_(y, y)]*R[np.ix_(x, x)].conj()
            le(abs(F), kzero)
            if np.any(S & (label == m)):
                Hl = E[S & (label == m)].max()
                envelope = np.maximum(envelope, np.exp((P-e)*Hl)*abs(F))
        close(average, fourier)
        nu = average*factor
        if np.min(nu.real) < -1.e-11:
            counts["signed_examples"] += 1
        if np.max(abs(nu.imag)) > 1.e-11:
            counts["complex_examples"] += 1
        counts["relative_projection"] += 1
        close(nu.sum(), weight)
        le(abs(nu).sum(), np.sqrt(weight))
        for axis in (0, 1):
            marginal = abs(nu).sum(axis)
            le(np.sum(marginal**2/mu), weight)
            counts["variation_marginals"] += 1
        le(abs(average)/Z, envelope[np.ix_(y, y)]*np.outer(a[x], a[x]))
        norm2 = np.sum(abs(nu)**2/np.outer(sigma, sigma))
        le(norm2, np.sum(envelope**2))
        le(np.sum(envelope**2), np.exp(2*(P-e)*H)*zzero)
        counts["sector_envelopes"] += 1
        for _ in range(3):
            reading = rng.uniform(-1., 1., (N, N))
            r = reading[x, y]
            B = phi.conj().T @ (M*reading).T @ phi
            spec = abs(B)**2 * np.exp(-t*E[:, None]-e*E[None, :])/Z
            close(np.sum(nu*np.outer(r, r)), spec[mask & S].sum())
            counts["energy_pairings"] += 1
            event = np.outer(r, r) > .35
            prob = np.outer(mu, mu)[event].sum()
            cap = np.exp((P-e)*H)*np.sqrt(zzero)
            le(abs(nu[event]).sum(), 2*prob**.125+cap*prob**.25)
            counts["event_bounds"] += 1
        if H > 1.e-8:
            le(p[E > H].sum(), np.sum(p*(1-np.exp(-E/H)))/(1.-np.exp(-1.)))
            counts["later_clock"] += 1


if __name__ == "__main__":
    for n, d in ((3, 2), (4, 2), (5, 3), (7, 2)):
        for strength in (.07, .32, .94):
            for P, t in ((8, 2), (16, 3), (32, 5)):
                check(n, d, strength, P, t)
    print(json.dumps(dict(scope="Finite translation-invariant matrices only.",
                          checks=dict(counts)), sort_keys=True, indent=2))
