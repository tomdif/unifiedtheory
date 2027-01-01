"""Independent finite checks for the growing insertion argument."""
import math
import json
from collections import Counter
from fractions import Fraction
from itertools import product

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")
counts = Counter()
rng = np.random.default_rng(806)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2.e-11, rtol=5.e-10)


def filter_check(P, D):
    L = P*D
    h = np.arange(L)/D
    phase = np.exp(2j*np.pi*np.outer(h, np.arange(P))/P)
    weight = abs(np.mean(phase, axis=1))**(2*P)
    weight /= weight.sum()
    assert weight.min() >= 0.
    tail = weight[np.minimum(h, P-h) >= 1.].sum()
    assert tail <= L*4.**(-P)*(1.+1e-9)
    freq = np.minimum(np.arange(L), L-np.arange(L))
    bandwidth = P*(P-1)
    close(np.fft.fft(weight)[freq > bandwidth], 0.)
    readings = rng.uniform(-1., 1., (6, L))
    avg = np.fft.ifft(np.fft.fft(weight)*np.fft.fft(readings), axis=1).real
    for k in (1, 2, 4, 6):
        prod = np.prod(avg[:k], axis=0)
        assert k*bandwidth < L/2
        close(np.fft.fft(prod)[freq > k*bandwidth]/L, 0.)
        counts["product_frequency_support"] += 1
    counts["spatial_filters"] += 1


def polynomial(n, q):
    # The signed polynomial, computed in exact rational arithmetic.
    xi = Fraction(1, 4)
    coefs = [0]*(q+1)
    for a in range(n, q+1):
        for b in range(q-a+1):
            coefs[a+b] += math.comb(q, a)*math.comb(q-a, b)*(-1)**b
    assert all(c == 0 for c in coefs[:n])
    total = sum(abs(c)*xi**(2*j) for j, c in enumerate(coefs))
    cap = sum(math.comb(q, a)*xi**(2*a)*(1+xi**2)**(q-a) for a in range(n, q+1))
    assert total <= cap
    assert float(cap) <= math.exp(q*float(xi**2))*(math.e*q*float(xi**2)/n)**n
    for x in (Fraction(-1), -xi, Fraction(0), Fraction(3,4), Fraction(1)):
        exact = sum(c*x**(2*j) for j, c in enumerate(coefs))
        tail = sum(math.comb(q, j)*x**(2*j)*(1-x**2)**(q-j) for j in range(n, q+1))
        assert exact == tail and 0 <= tail <= 1
        counts["binomial_identity"] += 1
    counts["absolute_coefficients"] += 1


def forest(x, L, shift, radius):
    r = len(x)//2
    directions = {}
    for i, u in enumerate(x):
        for j, v in enumerate(x):
            if i == j:
                continue
            for delta in (0, shift):
                if min((u-v-delta) % L, (v+delta-u) % L) <= radius:
                    directions[i] = (j, delta)
                    break
            if i in directions:
                break
    if len(directions) < r:
        return
    edges = dict(list(directions.items())[:r])
    for u in list(edges):
        seen = set()
        while u in edges:
            if u in seen:
                del edges[u]
                break
            seen.add(u)
            u = edges[u][0]
    assert 2*len(edges) >= r
    for i, (j, delta) in edges.items():
        assert i != j and delta in (0, shift)
        assert min((x[i]-x[j]-delta) % L, (x[j]+delta-x[i]) % L) <= radius
        seen = set()
        while i in edges:
            assert i not in seen
            seen.add(i)
            i = edges[i][0]
    counts["forests"] += 1


def phase_test(L):
    # Exact average over all k-tuples of translates via the autocorrelation.
    T, t, w = 32, 2, 1
    a = np.arange(L)
    E = .12*(1.-np.cos(2.*np.pi*a/L))
    Z = np.exp(-T*E).sum()
    for k in (2, 4, 6):
        G = np.cos(2*np.pi*a/L)+.25*np.sin(4*np.pi*a/L)
        G /= np.max(abs(G))
        S = np.minimum(a, L-a) <= 1
        diff = (a[:, None]-a[None, :]) % L
        C = np.array([G@np.roll(G, j)/L for j in a])
        coeff = np.fft.fft(C**k).real/L
        A = coeff[diff]*np.exp(-(t+w)*E[:, None]-(T-w-t)*E[None, :])/Z
        assert A.min() >= -1.e-12
        labels = A.sum(axis=1)
        closure = np.fft.ifft(labels)*L
        close(closure.imag, 0.)
        assert closure.real.min() >= -1.e-12
        assert labels.max() <= labels[0]+1.e-12
        reachable = np.minimum(a, L-a) <= 2*k+1
        close(A[~reachable][:, S], 0.)
        assert A[:, S].sum() <= labels[0]*reachable.sum()+1.e-12
        for v in (0, 1, 2):
            R = L/(24*(1+v))
            far = np.minimum(a, L-a) >= R
            lower = .5*labels[0]-1.5*np.mean(abs(closure)*far)
            assert labels[v] >= lower-1.e-11
            counts["absolute_fourier"] += 1
        counts["reachable_labels"] += 1


def exterior(n, d, strength):
    # Independently compare the two projected gaps and the signed shift integral.
    from check_wilson_window_quantile import model
    phi, E = model(n, d, strength)
    P, t, w = 16, 3, 1
    e = P-2*w-t
    Z = np.exp(-P*E).sum()
    N = n*d
    a = np.repeat(np.arange(n), d)

    def kernel(u, keep=True):
        return (phi*(np.exp(-u*E)*keep))@phi.conj().T

    x, y = np.indices((N, N)).reshape(2, -1)
    M = kernel(w).real[x, y]
    factor = np.outer(M, M)/Z
    full = kernel(t).real[np.ix_(y, y)]
    K0 = kernel(t, a == 0).real[np.ix_(y, y)]
    R0 = kernel(e, a == 0).real[np.ix_(x, x)]
    exterior0 = factor*full*R0
    facing0 = factor*K0*kernel(e).real[np.ix_(x, x)]
    both = factor*K0*R0
    assert exterior0.min() >= -1.e-12
    close(exterior0.sum(), np.exp(-P*E[a == 0]).sum()/Z)
    G = rng.uniform(-1., 1., (N, N))
    X = sum(np.outer(row, row) for row in
            (G[(x+h*d) % N, (y+h*d) % N] for h in range(n)))/n
    shifts = [((x+h*d) % N)*N+(y+h*d) % N for h in range(n)]
    for labels in ([1], [0, 1], [1, 2], list(range(n))):
        S = np.isin(a, labels)
        signed = factor*full*kernel(e, S).conj()[np.ix_(x, x)]
        assert np.max(abs(signed)-len(labels)*exterior0) <= 1.e-11
        assert abs(signed).sum() <= 1.+1.e-11
        mean = (signed*X).sum()
        assert mean.real > 0. and abs(mean.imag) <= 1.e-11
        d0 = mean.real
        event = abs(X) >= d0/2
        assert exterior0[event].sum() >= d0/(2*len(labels))-1.e-11
        counts["exterior_domination"] += 1
        near = [u for u in shifts if abs(X[:, u]-X).max() <= d0/4]
        assert near
        for r in (2, 4, 6):
            avg = sum((exterior0*(X[:, u]**r)).sum() for u in shifts)/n
            close(avg, (both*X**r).sum())
            assert avg <= (facing0*X**r).sum()+1.e-11
            assert avg >= len(near)*d0*(d0/4)**r/(2*len(labels)*n)-1.e-11
            counts["double_projection"] += 1

def displacement(n, d, strength):
    from check_wilson_window_quantile import model
    phi, E = model(n, d, strength)
    P = 16
    a = np.repeat(np.arange(n), d)
    k = (phi*np.exp(-P*E/2))@phi.conj().T
    close(k.imag, 0.)
    k = k.real
    assert k.min() > 0.
    Z = np.exp(-P*E).sum()
    f = k**2/Z

    def bar(x):
        return sum(np.roll(x, j*d, axis=1) for j in range(n))/n

    k0, f0 = bar(k), bar(f)
    close(f.sum(), 1.)
    close((f0*k/k0).sum(), 1.)
    R = f/f0
    assert R.max() <= n+1.e-9
    base = np.outer(f.sum(axis=1), f.sum(axis=0))
    close((f*np.log(f/base)).sum(),
          (f*np.log(R)).sum()+(f0*np.log(f0/base)).sum())
    counts["shift_information"] += 1
    # Conditional probability of the event given the endpoints is arbitrary.
    for event in [rng.random(f.shape), (R > 1.), (R < 1.), np.ones_like(R)]:
        lam = (event*k*k0).sum()/Z
        for cap in (1., 1.1, 2., 4., float(n)):
            good = R <= cap
            retained = (f*event*good).sum()
            assert retained**2 <= lam*cap+1.e-11
            counts["shift_event"] += 1
    for labels in ([0], [1], [0, 1], [1, 2], list(range(n))):
        S = np.isin(a, labels)
        low = (phi*(np.exp(-P*E/2)*S))@phi.conj().T
        assert np.max(abs(low)**2-len(labels)*f0*Z) <= 1.e-10
        loss = np.exp(-P*E[~S]).sum()/Z
        close((abs(k-low)**2).sum()/Z, loss)
        for cap in (1.5, 2.5, 3., .95*n, n+1.):
            if len(labels) >= cap:
                continue
            tail = f[R > cap].sum()
            assert tail*(1.-math.sqrt(len(labels)/cap))**2 <= loss+1.e-11
            if tail > 0.:
                counts["nonempty_shift_tails"] += 1
            counts["shift_tail"] += 1

def powers():
    for alpha in (.25, 1., 3., 5.):
        for delta in (.12, .5, .75, 1.):
            for prop in (.05, .5, .9, .999):
                b = 3*delta*prop/alpha
                kappa = 1.-.5*(delta+alpha*b/3.)
                assert 1.-delta < kappa < 1.-alpha*b/3.
                assert -alpha*b/2 > -1.5*(1.-kappa)
                counts["mass_exponents"] += 1


if __name__ == "__main__":
    for P in (4, 8, 16, 32):
        filter_check(P, 16*P)
    for n in (1, 2, 4, 8, 16, 32):
        polynomial(n, 2*n)
    for x in product(range(6), repeat=4):
        forest(x, 32, 4, 0)
    for r in (4, 8, 16):
        for j in range(200):
            forest(rng.integers(0, 20, 2*r), 149, 10, 1)
    for L in (19, 32, 47):
        phase_test(L)
    for n, d in ((3, 2), (4, 2), (7, 2)):
        for strength in (.06, .23, .65):
            exterior(n, d, strength)
    for n, d in ((3, 1), (4, 2), (7, 3), (16, 2)):
        for strength in (.01, .06, .23, .65):
            displacement(n, d, strength)
    powers()
    print(json.dumps(dict(scope="Finite algebra only, no Wilson estimate.", checks=dict(counts)), sort_keys=True, indent=2))
