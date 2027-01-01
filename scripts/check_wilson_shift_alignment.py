"""Numerical and finite algebra checks for WILSON_SHIFT_ALIGNMENT.md."""
import itertools
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def same(x, y, tol=1.e-10):
    assert np.allclose(x, y, atol=tol, rtol=tol), (x, y)


def le(x, y):
    assert np.all(np.asarray(x) <= np.asarray(y)+2.e-10), (x, y)


def unit(x):
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def multiply(*args):
    a = args[0]
    for b in args[1:]:
        u, v = a[..., 1:], b[..., 1:]
        a = np.concatenate([a[..., :1]*b[..., :1] - (u*v).sum(axis=-1, keepdims=True),
                            a[..., :1]*v + b[..., :1]*u + np.cross(u, v)], axis=-1)
    return a


def inverse(q):
    return q*np.array([1., -1., -1., -1.])


def translate(X, h):
    return np.roll(X, tuple(-np.asarray(h)), axis=(0, 1, 2))


def step(X, i):
    return np.roll(X, -1, axis=i)


def gauge(X, g):
    return np.stack([multiply(g, X[..., i, :], inverse(step(g, i)))
                     for i in range(3)], axis=3)


def exponential(x):
    r = np.linalg.norm(x, axis=-1, keepdims=True)
    return np.concatenate([np.cos(r), np.sinc(r/np.pi)*x], axis=-1)


def feature(X, beta):
    a, b, c = (X[..., i, :] for i in range(3))
    P = multiply(a, step(b, 0), inverse(step(a, 1)), inverse(b))
    B = multiply(P, c, inverse(step(P, 2)), inverse(c))
    return np.exp(-beta*(1-B[..., 0]))


def alignment(rng):
    size = 6
    both = list(itertools.product(range(size), repeat=3))
    beta = 20.
    a = rng.normal(scale=.1, size=(size, size, size, 3, 3))
    x = exponential(a)
    u = feature(x, beta)
    g = unit(rng.normal(size=(size, size, size, 4)))
    same(feature(gauge(x, g), beta), u)
    for _ in range(8):
        z = exponential(a + rng.normal(scale=.0001, size=a.shape))
        le(np.abs(feature(z, beta)-u).mean(),
           10*np.sqrt(beta/size**3)*np.linalg.norm(x-z))
    h = 1.e-5
    delta = a[..., 0, :]+step(a[..., 1, :], 0)-step(a[..., 0, :], 1)-a[..., 1, :]
    pred = np.exp(-.5*np.sum((delta-step(delta, 2))**2, axis=-1))
    same(feature(exponential(h*a), h**-2), pred, 3.e-5)
    for _ in range(16):
        b, c = rng.integers(0, size, (2, 3))
        first = feature(gauge(translate(x, b), g), beta)
        second = feature(translate(z, c), beta)
        scores = np.array([(first*translate(second, s)).mean() for s in both])
        actual = both[np.argmax(scores)]
        same(actual, (b-c)%size)
    return len(both)*16


def fourier():
    n = 32
    t = 2-2*np.cos(2*np.pi*np.arange(n)/n)
    x, y, z = np.meshgrid(t, t, t, indexing="ij")
    u = x+y+z
    positive = u > 0
    a = np.sqrt(u*(u+4))
    r = 2/(2+u+a)
    coef = np.zeros_like(u)
    coef[positive] = ((x+y)*z)[positive]/a[positive]
    V = coef.mean()
    report = []
    for lag in (1, 2, 3):
        density = coef*r**lag
        C = np.fft.ifftn(density)
        same(C.imag, 0.)
        c0 = C.real[0, 0, 0]
        c1 = np.max(np.abs(C.real.reshape(-1)[1:]))
        assert 0 < c1 < c0 < V
        gap = ((1+V)**2-c0**2)**(-1.5)-((1+V)**2-c1**2)**(-1.5)
        assert gap > 0.
        report.append({"lag": lag, "gap_on_grid": float(f"{gap:.7g}")})
        p = 2*np.pi*np.arange(8192)/8192
        for v in (.05, .5, 2., 9.):
            direct = np.mean(np.cos(lag*p)/(v+2-2*np.cos(p)))
            ratio = 2/(2+v+np.sqrt(v*(v+4)))
            same(direct, ratio**lag/np.sqrt(v*(v+4)))
    return report


def relative_curl(n=4):
    vertices = list(itertools.product(range(n), repeat=4))
    def interior(x):
        return min(x)>0 and max(x)<n-1

    def nxt(x, a):
        y = list(x)
        y[a] += 1
        return tuple(y)

    free = [(x, j) for x in vertices for j in range(4)
            if x[j]<n-1 and (interior(x) or interior(nxt(x,j)))]
    index = {v:k for k,v in enumerate(free)}
    faces = [(x, i, j) for x in vertices for i,j in itertools.combinations(range(4), 2)
             if max(x[i],x[j])<n-1]
    curl = np.zeros((len(faces),len(free)))
    for row,(x,i,j) in enumerate(faces):
        for edge, val in (((x,i),1), ((nxt(x,i),j),1), ((nxt(x,j),i),-1), ((x,j),-1)):
            if edge in index:
                curl[row,index[edge]] = val
    q, singular, _ = np.linalg.svd(curl, full_matrices=False)
    rank = int((singular>1.e-8).sum())
    assert rank == len(free)-(n-2)**4
    q = q[:, :rank]
    same(q@(q.T@curl), curl)
    same(q.T@q, np.eye(rank))
    # Estimate the two nearest time projections on edge-differenced curls.
    probes = []
    for time in (1,2):
        x = (time,1,1,1)
        probes.append(q[faces.index((x,1,2))]-q[faces.index((nxt(x,3),1,2))])
    V, C = probes[0]@probes[0], probes[0]@probes[1]
    assert 0 < C < V
    return {"free": len(free), "faces":len(faces), "rank":rank}


def raw_gauges(size):
    sites = list(itertools.product(range(size), repeat=3))
    def move(x, j, d):
        y = list(x)
        y[j] = (x[j]+d)%size
        return tuple(y)

    def matched(x):
        return (x[0]//2, x[1], x[2])

    affected = dict.fromkeys(sites, 0)
    matching = 0
    for x in sites:
        for j in range(3):
            y = move(x, j, 1)
            assert (matched(x)==matched(y)) == (j==0 and x[0]%2==0)
            matching += int(matched(x)==matched(y))
            gauges = {x,y,move(x,0,size//2),move(y,0,size//2)}
            assert len(gauges)==4
            for w in gauges:
                affected[w] += 2  # two seams
    assert 2*matching==size**3
    assert set(affected.values())=={24}
    assert (2*max(affected.values()))**2*8**2//2==73728
    return matching


def event_comparison(rng):
    n = 6
    H = np.roll(np.eye(n), n//2, axis=0)
    R = rng.uniform(0., 1., (n,n)) + 2*np.eye(n)
    Q = R@R.T
    Q += H@Q@H
    Q /= np.linalg.norm(Q, 2)
    power = lambda l: np.linalg.matrix_power(Q, l)
    L = 20
    Z = np.trace(power(L))
    for a in range(1,L//2+1):
        U = power(a)*(rng.random((n,n))>.65)
        event = np.trace(U@power(L-a))/Z
        twist = np.trace(U@power(L-a)@H)/Z
        le(twist**2, event)
        le(np.linalg.norm(U@power(L//2-a))**2, event*Z)
        data = (power(a)+H@power(a))*(power(L-a)+H@power(L-a))
        data /= data.sum()
        w = (power(a)-H@power(a))/(power(a)+H@power(a))
        loss = 1-(data*w*w).sum()
        error = (data*(1-np.abs(w))).sum()/2
        le(loss, 4*error)
        ordinary = power(a)*power(L-a)/Z
        le((ordinary*(1-w)**2).sum(), 2*loss)


if __name__ == "__main__":
    rng = np.random.default_rng(19377)
    checks = {"translation_candidates": alignment(rng),
              "fourier_reference": fourier(),
              "relative_curl":relative_curl(),
              "matching_sizes":[raw_gauges(i) for i in (4,6,8)]}
    for _ in range(24):
        event_comparison(rng)
    checks.update({"short_events":240, "seed":19377, "status":"passed",
                   "scope":"Finite algebra and quadrature only"})
    print(json.dumps(checks, indent=2, sort_keys=True))
