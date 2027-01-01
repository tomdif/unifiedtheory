"""Finite replay of Wilson alignment calculations. No scaling conclusion."""
from collections import Counter
from decimal import Decimal, localcontext
from itertools import product
import json
import math
import numpy as np
from check_wilson_window_quantile import model

if not __debug__:
    raise RuntimeError("Assertions required")

counts = Counter()
rng = np.random.default_rng(8221)


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=5e-9, atol=5e-10)


def le(x, y):
    assert x <= y + 3.e-9, (x, y)


def kl(p, q):
    assert min(p.ravel()) > 0 and min(q.ravel()) > 0
    close(p.sum(), 1.)
    close(q.sum(), 1.)
    ans = np.sum(p*np.log(p/q))
    le(0., ans)
    return ans


def gains(L, d, strength, N):
    phi, E = model(L, d, strength)
    labels = np.repeat(np.arange(L), d)

    def k(u):
        m = (phi*np.exp(-u*E))@phi.conj().T
        close(m.imag, 0.)
        assert np.min(m.real) > 0.
        return m.real

    def avg(m):
        return sum(np.roll(m, i*d, axis=1) for i in range(L))/L

    def z(u, thermal=True):
        return np.exp(-u*E)[(labels == 0) | thermal].sum()

    n = N//2
    Z = z(N)
    mu = k(N).diagonal()/Z
    H = np.zeros(N+1)
    for j in range(1, N):
        K = k(j)
        p = K*k(N-j)/Z
        H[j] = np.sum(p*np.log(K))
    H[N] = np.sum(mu*np.log(k(N).diagonal()))
    drops = -np.diff(H[1:])
    le(0., drops.min())
    le(np.diff(drops).max(), 0.)
    rho = math.log(Z/z(N+2))
    le(rho, 2*drops[n-2])
    info = kl(k(n)**2/Z, np.outer(mu, mu))
    close(2*(H[n]-mu@np.log(mu)), info+math.log(Z))
    counts["central_slope"] += 1
    for j in range(1, n):
        a = k(j)
        p = a*k(N-j)/Z
        pa, aa = avg(p), avg(a)
        q, nu = aa**2/z(2*j, False), a/aa*pa
        align = kl(p, pa)
        c1 = math.log(z(j, False))+align-(info+math.log(Z))/2
        c2 = align+math.log(z(2*j, False)/Z)-2*kl(p, nu)-kl(pa, q)
        le(H[j]-H[n], c1)
        close(H[j]-H[N-j], c2)
        le(rho, min(2*c1/(n-j), 2*c2/(n-j+1)))
        counts["subtractions"] += 1
        for M in (1., 1.2, 2., 5., 9.):
            A = np.minimum(a, M*aa)
            err = np.linalg.norm(k(n)-A@k(n-j))/math.sqrt(Z)
            omega = p[a > M*aa].sum()
            le(err**2, omega)
            le(np.sum(A*A), M*z(2*j, False))
            for u in (.005, .03, .25):
                tail = np.exp(-N*E[E > u]).sum()/Z
                le(tail*(-math.expm1(-2*u)), -math.expm1(-rho))
                le(math.sqrt(tail), math.sqrt(omega)+
                   math.sqrt(M*z(2*j, False)/Z)*math.exp(-(n-j)*u))
                counts["energy_and_cap"] += 1


def reset():
    # Evaluate the enormous group by its two orbits, diagonal and off diagonal.
    with localcontext() as ctx:
        ctx.prec = 75
        for P in map(Decimal, (4, 8, 16, 32)):
            cost = P**3
            L = (2*cost).exp().to_integral_value()
            Z = 1+(L-1)*(-cost).exp()
            assert (Z-1)/Z > Decimal(".99999")
            info, means = [], []
            for t in (Decimal(".25"), Decimal(".5")):
                a = (-cost*t).exp()
                b = (-cost*(1-t)).exp()
                eps = (L-1)*(1-a)*(1-b)/(L*Z)
                one = 1-eps
                info.append(L.ln()+one*one.ln()+eps*(eps/(L-1)).ln())
                means.append(one*(a+(1-a)/L).ln()+eps*((1-a)/L).ln())
            assert abs(info[0]-info[1]) < Decimal("1e-20")
            assert abs(means[0]-means[1]-cost/4) < Decimal("1e-20")
            counts["persistent_alignment"] += 1


def rounding(P, D):
    L = P*D
    prob = np.zeros(L)
    tri = np.zeros(L)
    for x, y in product(range(D), repeat=2):
        tri[(x-y) % L] += 1/D**2
        for b in range(P):
            prob[(x-y-D*b) % L] += 1/(P*D**2)
    close(prob, 1/L)
    e = np.exp(2j*np.pi*np.outer(np.arange(L), np.arange(D))/L)
    close(np.fft.fft(tri), abs(e.mean(axis=1))**2)
    counts["offset_rounding"] += 1


def covers(P):
    q = math.isqrt(P-1)+1
    first = {(-j) % P for j in range(q)}
    second = {(q*i) % P for i in range(q)}
    for bx, by, bz in product(range(P), repeat=3):
        i, j = divmod(bz, q)
        assert 0 <= i < q and 0 <= j < q
        assert (-j) % P in first and (-j+bz) % P in second
        x = (2*bx+by) % P
        p = (x, (-by) % P, 0)
        s = tuple((a+b) % P for a, b in zip(p, (bx, by, bz)))
        assert p[2] == 0 and s[1] == 0 and s[2] == bz
        counts["covered_displacements"] += 1


def sign_experiment(P, D):
    # Enumerate every pair of output strings in a one-dimensional example.
    L = P*D
    N, t = 16, 3
    phi, E = model(L, 2, .12)
    def kernel(u):
        return ((phi*np.exp(-u*E))@phi.conj().T).real
    Z = np.exp(-N*E).sum()
    joint = kernel(t)*kernel(N-t)/Z
    g = rng.uniform(-.9, .9, L*2)
    g = (g-np.roll(g, 2*D))/2
    idx = np.arange(2*L)
    signs = np.array(list(product((-1., 1.), repeat=P)))
    sample = g[(idx[:, None]+2*D*np.arange(P)) % (2*L)]
    channels = np.prod((1+sample[:, None, :]*signs[None, :, :])/2, axis=2)
    close(channels.sum(axis=1), 1.)
    scores = np.array([signs@np.roll(signs, -b, axis=1).T/P for b in range(P)])
    M = np.maximum(0., scores.max(axis=0))
    law = np.zeros_like(M)
    chosen = 0.
    for h in range(L):
        pair = channels.T@joint@channels[(idx+2*h) % (2*L)]
        law += pair/L
        for b in range(P):
            j = (h+D*b) % L
            w = max(0, D-min(j, L-j))/D**2
            chosen += w*np.sum(pair*scores[b])/P
    labels = np.repeat(np.arange(L), 2)
    phase = np.exp(2j*np.pi*np.outer(np.arange(L), np.arange(D))/L)
    fejer = abs(phase.mean(axis=1))**2
    F = fejer[(labels[:, None]-labels[None, :]) % L]
    B = phi.conj().T@(phi*g[:, None])
    spectral = np.sum(F*abs(B)**2*np.exp(-t*E[:, None]-(N-t)*E[None, :]))/Z
    close(chosen, spectral)
    le(chosen, np.sum(M*law))
    ind = np.outer(law.sum(axis=1), law.sum(axis=0))
    I = kl(law, ind)
    for power in (2., 1., 2./3.):
        W = P*M**power
        C = np.log(np.sum(ind*np.exp(W/2)))
        le(np.sum(law*W)/2, I+C)
        excess = np.maximum(0., W/2-np.maximum(0., np.log(law/ind))-C)
        le(np.sum(law*np.exp(excess)), 2.)
        counts["tilted_scores"] += 1
    counts["exact_sign_laws"] += 1


def time_record(n, t, k, rate):
    # Reversible two-state ring. F at a single time, gap t, slot width k.
    E = np.array([0., rate])
    U = np.array([[1., 1.], [1., -1.]])/np.sqrt(2.)
    def q(s):
        return (U*np.exp(-s*E))@U.T
    W = np.diag([1., -1.])
    G = sum((-1)**r*math.comb(k, r)*q(r)@W@q(k-r)
            for r in range(k+1))/2**k
    m = 2*n
    P = m*(k+t)
    weights = np.exp(-P*E)
    Z = weights.sum()
    words = np.array(list(product((-1., 1.), repeat=m)))
    trace = np.eye(2)
    for i in range(m):
        M = G.T if i % 2 == 0 else G
        trace = trace@((q(k)+words[:, i, None, None]*M)/2@q(t))
    prob = np.trace(trace, axis1=1, axis2=2)/Z
    flat = np.ones_like(prob)/len(words)
    deficit = kl(prob, flat)
    close(prob@words, np.zeros(m))
    signal = prob@(words[:, 0]*words[:, 1])
    target = ((-np.expm1(-rate))/2)**(2*k)*(
        np.exp(-rate*t)+np.exp(-rate*(P-2*k-t)))/Z
    close(signal, target)
    if np.isclose(t*rate, 1.):
        le(math.exp(-1.)/2*(1/(4*t))**(2*k), signal)
        counts["time_sharpness"] += 1
    le(n*signal**2/2, deficit)
    # Walsh expansion with the i-th bit of the index selecting position i.
    coef = prob.copy()
    for j in range(m):
        x = coef.reshape(-1, 2, 2**j)
        a, b = x[:, 0].copy(), x[:, 1].copy()
        x[:, 0], x[:, 1] = a+b, b-a
    close(coef@coef, len(prob)*(prob@prob))
    le(deficit, np.log(coef@coef))
    row = 2*sum(i**(-2*k) for i in range(1, m+1))
    eps = math.factorial(k)*(4/t)**k
    for mask in range(1, 2**m):
        S = [i for i in range(m) if (mask >> i) & 1]
        if len(S) == 1:
            close(coef[mask], 0.)
            continue
        bound = 1.
        for i in S:
            d = min(min((i-j) % m, (j-i) % m) for j in S if j != i)
            bound *= eps/d**k
        le(abs(coef[mask]), bound)
        counts["time_moments"] += 1
    # A finite row bound suffices, as all circular indices are below m.
    x = math.e*row*eps**2
    if x < 1:
        le(np.log(coef@coef), m*x**2/(row*(1-x)))
        counts["time_forest"] += 1
    # Group alternating signs into the two observer records.
    table = prob.reshape((2,)*m).transpose(
        list(range(0, m, 2)) + list(range(1, m, 2))).reshape(2**n, 2**n)
    independent = np.outer(table.sum(axis=1), table.sum(axis=0))
    info = kl(table, independent)
    le(info, deficit)
    scores = np.array(list(product((-1., 1.), repeat=n)))
    T = scores@scores.T
    close(np.sum(table*T), n*signal)
    close(np.sum(independent*T), 0.)
    y0 = math.e*row*eps**2/2**(2*k)
    if y0 <= .5:
        for v in (signal/2, .2, -.4, .7):
            mgf = np.log(np.sum(independent*np.exp(v*T)))
            y = y0*abs(np.tanh(v))
            le(mgf, n*v*v/2+n*y*y/(row*(1-y)))
            le(mgf, n*v*v)
            le(n*v*signal-mgf, info)
        le(m*signal**2/8, info)
        counts["time_mutual"] += 1
    counts["time_records"] += 1


def interpolation_checks():
    from fractions import Fraction
    for ell in (1, 2, 3, 5, 10, 20, 50, 100):
        d = [1] + [4*j*j for j in range(1, ell+1)]
        a = [math.prod(Fraction(r, r-s) for r in d if r != s) for s in d]
        assert sum(a) == 1 and sum(abs(x) for x in a) < 3
        for j in range(1, ell+1):
            assert abs(a[j]) <= Fraction(2, d[j]-1)
        for j in range(1, ell+1):
            assert sum(x*s**j for x, s in zip(a, d)) == 0
            counts["filter_cancellations"] += 1
        t = 128*ell**2
        A = Fraction(8, t)**len(d)*math.prod(d)/4
        assert A <= Fraction(2, t*4**ell)
        # Exact rational Laplace transform at several positive test points.
        for u in (1, 2, 5, 20):
            lhs = 1-sum(x*Fraction(u, u+s) for x, s in zip(a, d))
            assert lhs == math.prod(Fraction(s, u+s) for s in d)
            counts["filter_laplace"] += 1
        with localcontext() as ctx:
            ctx.prec = 130
            def filt(u):
                return (1-sum(Decimal(x.numerator)/x.denominator*(-s*u).exp()
                              for x, s in zip(a, d)))/4
            c = filt(Decimal(1))
            assert 0 < c < Decimal(".25")
            r = Decimal(t).sqrt()**(-1)
            value = filt(r)
            assert 0 < value < c
            # Universal lower bound via the slit domain, using pi < 22/7.
            assert value.ln() >= Decimal(22)/7*c.ln()/r
            # Two-state correlation in the infinite-ring (ground source) limit.
            for v in (r, Decimal(".1"), Decimal(1)):
                assert 0 < (-v*t).exp()*filt(v)**2 <= Decimal(A.numerator)**2/A.denominator**2
                counts["filter_signals"] += 1
        counts["filter_rules"] += 1


if __name__ == "__main__":
    interpolation_checks()
    for L, d in ((3, 1), (4, 2), (7, 2), (8, 3)):
        for strength in (.07, .3, 1.2):
            for N in (8, 16, 32):
                gains(L, d, strength, N)
    reset()
    for P in (3, 4, 5, 6, 7):
        for D in (1, 2, 3, 5):
            rounding(P, D)
            sign_experiment(P, D)
    for P in range(2, 20):
        covers(P)
    for n in (2, 3, 4):
        for k in (1, 2, 3):
            for t in (4, 16, 31):
                for rate in (.24, 1./t):
                    time_record(n, t, k, rate)
    print(json.dumps(dict(scope="Finite examples only. No uniform Wilson estimate.",
                          checks=dict(counts)), sort_keys=True, indent=2))
