"""Matrix diagnostics for the odd terminal trace estimate."""
import json
import math
from collections import Counter

import numpy as np

rng = np.random.default_rng(79317)
checks = Counter()

if not __debug__:
    raise RuntimeError("Assertions are required")


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1.e-9, atol=2.e-12)


def terms(n, P, k, dense):
    s, t, w = 1.2*math.log(P), 4., 2.
    q = 8
    theta = 1.-2./q
    a, b = .23, .27
    assert P/q > w and theta*P > s+t
    E = np.sort(rng.exponential(.5, n))
    E[0] = 0.
    E[:n//2] = np.sort(rng.random(n//2))*15./P
    E[0] = 0.
    if dense:
        E[:n//2] *= .015
    v = rng.integers(0, P, n)
    v[0] = 0
    v[-1] = 1
    eps = (-1.)**v
    F = (rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))/math.sqrt(n)
    Z = np.exp(-P*E).sum()
    prob = np.exp(-P*E)/Z
    Y = np.exp(-s*E[eps < 0]).sum()
    FH = eps[:, None]*F*eps
    B = (F.conj().T*np.exp(-t*E)) @ FH
    u = 2*w+t
    bj = np.exp(u*E)*B.diagonal()
    delay = abs(F)**2*np.exp(-t*E[:, None]-(P-u)*E[None, :])/Z
    close((prob*eps) @ bj, np.sum(delay*eps[:, None]))
    close(delay[eps < 0].sum(), (delay.sum()-(prob*eps) @ bj)/2.)
    checks["terminal_signs"] += 1
    count = min(P//(32*k), 24)
    phases = np.exp(2j*math.pi*np.arange(count)[:, None]*v/P)
    lifted = phases[:, :, None]*B*phases[:, None, :].conj()
    avg = np.mean(lifted, axis=0)
    close(avg.diagonal(), B.diagonal())
    weight = np.exp(-E[:, None]-(P-2*u-1)*E[None, :])/Z
    hs = np.sum(weight*abs(avg)**2)
    vec = (lifted*np.sqrt(weight)).reshape(count, -1)
    close((vec @ vec.conj().T).mean(), hs)
    assert (prob @ abs(bj)**2) <= hs+1.e-12
    checks["averaged_squares"] += 1
    h = max(0., (1.5*k)*math.log(P)-math.log(Z))
    low = P*E < h
    mask = (eps < 0)[:, None] & ((E[:, None]-E[None, :]) < a)
    assert low.sum() <= Z*math.exp(h)+1.e-9
    assert (mask & low).sum() <= low.sum()*Y*math.exp(s*(a+h/P))+1.e-9
    checks["pair_counts"] += 1
    MF = F*np.exp(-(P/q-w)*E)
    scaled = abs(MF)**2*np.exp(-t*E[:, None]-(theta*P-t)*E[None, :])/Z
    close(scaled, delay)
    bound = np.linalg.norm(MF, ord=2)**2*Z**(-2/q)
    for cut in (h, 0., .5, 4., 12.):
        sel = mask & (P*E >= cut)
        step = np.exp(s*a-s*E[:, None]-(theta-(s+t)/P)*cut)
        raw = np.exp(-t*E[:, None]-(theta*P-t)*E[None, :])
        assert (raw[sel] <= np.broadcast_to(step, (n, n))[sel]+1.e-13).all()
        if np.any(sel & (E[:, None] < E[None, :])):
            checks["contains_negative_energy"] += 1
        high = delay[sel].sum()
        lim = bound*Y*math.exp(s*a-theta*(math.log(Z)+cut)+(s+t)*cut/P)
        assert high <= lim+1.e-11
        checks["weighted_rows"] += 1
    assert (np.exp(-s*E[eps < 0]).sum()**2 /
            np.exp(-2*s*E[eps < 0]).sum()) >= Y-1.e-12


def powers():
    for k in (2, 4, 8, 16):
        for eta in (.25, 1., 1.5):
            q = 2*math.ceil(3*k/(2*eta))+2
            theta = 1.-2./q
            assert 3*k*(1.-theta/2) < 1.5*k+eta
            for lZ in (0., .1, 1.5*k, 6.*k, 100.*k):
                cut = max(0., 1.5*k-lZ)
                if cut > 0:
                    close(lZ+cut, 1.5*k)
                assert 3*k-theta*(lZ+cut) < 1.5*k+eta
                checks["source_exponents"] += 1
        for alpha in (.25, 1., 3., 5.):
            m = 1.25/alpha
            assert 1.5*k-alpha*k*m > 0.
            checks["mass_exponents"] += 1


if __name__ == "__main__":
    for size in (6, 12, 24, 40):
        for P in (512, 2048, 8192):
            for k in (2, 4, 8):
                for dense in (True, False):
                    terms(size, P, k, dense)
    powers()
    print(json.dumps(dict(scope="Finite algebra, no Wilson trace estimate.", checks=dict(checks)),
                     sort_keys=True, indent=2))
