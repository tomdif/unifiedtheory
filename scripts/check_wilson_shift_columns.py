"""Finite checks for two moving ends, sampled hidden chains and local redraws."""
import json
import math
from collections import Counter

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions")

rng = np.random.default_rng(750319)
checks = Counter()


def close(x, y):
    np.testing.assert_allclose(x, y, atol=3e-10, rtol=3e-8)


def score_table(Q, H, n, h):
    N = (n-1)//(2*h)
    r = n-2*N*h
    assert 1 <= r <= 2*h
    power = [np.linalg.matrix_power(Q, i) for i in range(2*n+1)]
    z = np.trace(power[2*n])
    twist = np.trace(power[2*n][H])
    p = 2*z/(z+twist)
    rho = (z-twist)/(z+twist)
    assert 1.e-11 < rho < 1
    names, mixed, ordinary, raw, xi = [], [], [], [], []
    for j in range(N+1):
        l = r+2*j*h
        A, C = power[l], power[2*n-l]
        B, D = A[:, H], C[:, H]
        W = (A-B)/(A+B)
        m = (A+B)*(C+D)/(2*(z+twist))
        o = A*C/z
        close([m.sum(), o.sum()], [1, 1])
        names.append(((-j*h) % (2*n), r+j*h))
        xi.append(np.sum(m*W**2))
        mixed.append(m.ravel())
        ordinary.append(o.ravel())
        raw.append(W.ravel())
    close(xi[-1], rho)
    assert np.all(np.diff(xi) <= 1.e-13)
    assert len({a for pair in names for a in pair}) == 2*(N+1)
    g = np.array(raw)/np.sqrt(xi)[:, None]
    gram = np.zeros((N+1, N+1))
    for j in range(N+1):
        A = power[r+2*j*h]
        for k in range(j, N+1):
            C = power[2*n-r-2*k*h]
            tr = np.kron(power[(k-j)*h], power[(k-j)*h])
            for aux in (True, False):
                left = A+A[:, H] if aux else A
                right = C+C[:, H] if aux else C
                norm = 2*(z+twist) if aux else z
                joint = left.ravel()[:, None]*tr*right.ravel()[None, :]/norm
                ref = mixed if aux else ordinary
                close(joint.sum(axis=0), ref[k])
                close(joint.sum(axis=1), ref[j])
                if aux:
                    close(raw[j] @ joint, raw[k]*ref[k])
                    close(g[j] @ joint @ g[k], math.sqrt(xi[k]/xi[j]))
                else:
                    gram[j, k] = gram[k, j] = g[j] @ joint @ g[k]
            checks["paired_grams"] += 1
    c = np.ones(N+1)
    c[[0, N]] = .5
    alt = c*(-1.)**np.arange(N+1)
    R = -math.log(rho)
    assert p*c @ gram @ c >= N*N/(2+R/4)-1.e-7
    assert p*alt @ gram @ alt <= R/4+math.sqrt(R)/2+1.e-7
    checks["two_ordinary_norms"] += 1
    return names, g, c, alt, gram


def matrices():
    for size in [2, 4, 6, 8]:
        H = (np.arange(size)+size//2) % size
        for h in (1, 2, 4):
            for n in (2*h+1, 4*h+2, 6*h+1, 8*h+2):
                A = rng.uniform(.1, 1., (size, size))
                B = A @ A.T
                Q = (B+B[H][:, H])/(5*size)+3*np.eye(size)
                Q /= np.linalg.eigvalsh(Q)[-1]
                score_table(Q, H, n, h)


def local(width, n, b):
    # One spin per slice with a sign flip, or two spins with exchange
    # and a within-slice interaction. Integrate over *all* ring histories.
    size, L = 2**width, 2*n
    spins = 2*((np.arange(size)[:, None] >> np.arange(width)) & 1)-1
    H = np.array([1, 0]) if width == 1 else np.array([0, 2, 1, 3])
    potential = .45*spins[:, 0]*spins[:, -1]
    Q = np.exp(b*(spins @ spins.T+(potential[:, None]+potential[None, :])/2))
    Q /= np.linalg.eigvalsh(Q)[-1]
    pairs, g, c, alt, gram = score_table(Q, H, n, 1)
    ids = np.arange(1 << (L*width), dtype=np.uint32)
    X = np.array([(ids >> (width*i)) % size for i in range(L)], dtype=np.uint8)
    prob = np.ones(len(ids))
    for i in range(L):
        prob *= Q[X[i-1], X[i]]
    prob /= prob.sum()
    f = np.array([g[j, size*X[s]+X[t]] for j, (s, t) in enumerate(pairs)])
    F, G = c @ f, alt @ f
    close([prob @ F**2, prob @ G**2], [c @ gram @ c, alt @ gram @ alt])
    if width == 1:
        ballistic(X, b, F, G, pairs, c, prob)
    # Explicit seams with the two single-twist placements.
    for first in [False, True]:
        for last in [False, True]:
            q = prob.copy()
            for enabled, i in ((first, 0), (last, pairs[-1][1])):
                if enabled:
                    q *= Q[X[i], H[X[i+1]]]/Q[X[i], X[i+1]]
            if first == last:
                close([q.sum(), q @ F**2, q @ G**2], [1., c @ gram @ c, alt @ gram @ alt])
            else:
                Z = np.linalg.matrix_power(Q, L)
                close(q.sum(), np.trace(Z[H])/np.trace(Z))
            checks["seam_placements"] += 1
    groups = []
    for parity in (0, 1):
        for i in range(width):
            keep = sum(1 << j for j in range(L*width)
                       if j % width != i or (j//width) % 2 != parity)
            lab = np.unique(ids & keep, return_inverse=True)[1].ravel()
            total = np.bincount(lab, prob)

            def project(vec, lab=lab, total=total):
                return (np.bincount(lab, vec*prob)/total)[lab]

            close(prob @ (F-project(F))**2, prob @ (G-project(G))**2)
            checks["exact_local_classes"] += 1
            groups.append(project)
    # Identity choices mimic the time updates on these spatial tests.
    norm = prob @ F**2
    v = F
    corr = []
    for k in range(1, 7):
        v = .2*v+.8*sum(P(v) for P in groups)/len(groups)
        corr.append((prob @ (F*v))/norm)
        assert corr[-1]+2.e-9 >= corr[0]**k
        checks["stationary_clocks"] += 1
    assert 1-corr[0] <= .8*(prob @ G**2)/norm+1.e-9
    return [width, L, b, round(float(corr[0]), 8), round(float(corr[-1]), 8)]


def ballistic(X, b, F, G, pairs, c, prob):
    # Compare the exact spin operation on every initial history with
    # the symmetric difference of the two sets of bonds in the proof.
    L = X.shape[0]
    lam = math.tanh(b)
    x = 2*X.astype(np.int8)-1
    z = x*np.roll(x, -1, axis=0)
    norm = prob @ F**2
    ratio = math.sqrt((prob @ G**2)/norm)
    arc = np.array([np.arange(L) for _ in pairs])
    intervals = np.array([(arc[i]-s) % L < (t-s) % L for i, (s, t) in enumerate(pairs)])
    for k in range(1, L//2+1):
        for parity in (0, 1):
            j = np.arange(parity, L, 2)
            x[j] *= np.where(x[j-1] == x[(j+1) % L], 1, -1).astype(np.int8)
        j = np.arange(L)
        inverse = (j+np.where(j % 2 == 0, 2*k, -2*k)) % L
        assert np.array_equal(x*np.roll(x, -1, axis=0), z[inverse])
        new = c @ np.array([x[s]*x[t] for s, t in pairs])
        obs = prob @ (F*new)
        back = np.zeros_like(intervals)
        back[:, inverse] = intervals
        count = (intervals[:, None, :] ^ back[None, :, :]).sum(axis=2)
        pred = c @ ((lam**count+lam**(L-count))/(1+lam**L)) @ c
        close(obs, pred)
        angle = math.acos(np.clip(obs/norm, -1., 1.))
        assert angle <= 4*k*math.asin(min(1., ratio))+2.e-7
        checks["spin_reflection_trajectories"] += 1


def sharpness():
    from scipy.integrate import quad
    for mu in (.35, 1., 2.5):
        for a in (.007, .05, .51):
            u = 4*mu*a
            value = (1+u)*math.exp(-u)
            integ = 4*a*math.exp(-u)+2*quad(lambda x: math.exp(-2*mu*x), 2*a, np.inf)[0]
            close(mu*integ, value)
            assert math.acos(value)/(4*a) <= mu
            checks["limiting_integrals"] += 1
        a = 1.e-5/mu
        estimate = math.acos((1+4*mu*a)*math.exp(-4*mu*a))/(4*a)
        assert abs(estimate/mu-1) < 2.e-5
        checks["small_sweep_limit"] += 1


def wilson_reflections():
    # The first four dimensions of the field are t,x,y,z.
    def prod(a, b):
        u, v = a[..., 1:], b[..., 1:]
        return np.concatenate((a[..., :1]*b[..., :1]-(u*v).sum(axis=-1, keepdims=True),
                               a[..., :1]*v+b[..., :1]*u+np.cross(u, v)), axis=-1)

    def adj(a):
        return a*np.array([1., -1., -1., -1.])

    def step(a, i):
        return np.roll(a, -1, axis=i)

    def around(x, y, i, j):
        return prod(prod(y, step(x, j)), adj(step(y, i)))

    def price(U):
        p = 0.
        for i in range(4):
            for j in range(i):
                x, y = U[i], U[j]
                p += (x*around(x, y, i, j)).sum()
        return p

    def act(U, sel):
        h = np.zeros_like(U)
        for i in range(4):
            if not sel[i].any():
                continue
            for j in range(4):
                if i == j:
                    continue
                x, y = U[i], U[j]
                h[i] += around(x, y, i, j)
                h[i] += np.roll(prod(prod(adj(y), x), step(y, i)), 1, axis=j)
        a, b = U[sel], h[sel]
        length = (b*b).sum(axis=1, keepdims=True)
        assert np.min(length) > 1.e-15
        U[sel] = 2*b*(a*b).sum(axis=1, keepdims=True)/length-a

    for L in (2, 4):
        t, *space = np.indices((L,)*4)
        coeffs = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
        classes = []
        for parity in range(2):
            for z in coeffs:
                sel = np.zeros((4,)+(L,)*4, dtype=bool)
                for i in range(3):
                    j, k = (i+1) % 3, (i+2) % 3
                    sel[i+1] = ((t % 2 == parity) & ((space[j]+z[j]) % 2 == 0)
                                & ((space[k]+z[k]) % 2 == 1))
                classes.append(sel)
            sel = np.zeros_like(sel)
            sel[0] = sum(space) % 2 == parity
            classes.append(sel)
        assert (sum(classes) == 1).all()
        for sel in classes:
            for i in range(4):
                for j in range(i):
                    assert np.max(sel[i].astype(int)+sel[j]+step(sel[j], i)+step(sel[i], j)) <= 1
            checks["wilson_colorings"] += 1
        for _ in range(3):
            U = rng.normal(size=(4,)+(L,)*4+(4,))
            U /= np.linalg.norm(U, axis=-1, keepdims=True)
            base = U.copy()
            cost = price(U)
            for sel in classes+classes[::-1]:
                act(U, sel)
                close(price(U), cost)
                close(np.linalg.norm(U, axis=-1), 1.)
                checks["wilson_reflections"] += 1
            close(base, U)
            checks["wilson_reverse_sweeps"] += 1


def folded():
    for _ in range(90):
        N = int(rng.integers(2, 10))
        rows = rng.integers(1, 4)
        initial = np.ones(1)
        moves = [np.ones((1, 1)) for j in range(N)]
        q = 0.
        for _ in range(rows):
            # Two distinct segment kernels, arbitrary coupling of endpoints.
            edge = [np.kron(np.exp(rng.normal(size=(2, 2))*.35),
                            np.exp(rng.normal(size=(2, 2))*.35).T) for j in range(N)]
            msg = np.exp(rng.normal(size=4))
            for j in reversed(range(N)):
                raw = edge[j]*msg
                msg = raw.sum(axis=1)
                edge[j] = raw/msg[:, None]
                moves[j] = np.kron(moves[j], edge[j])
            law = np.exp(rng.normal(size=4))*msg
            law /= law.sum()
            initial = np.kron(initial, law)
            for step in edge:
                after = law @ step
                op = np.sqrt(law[:, None])*step/np.sqrt(after)
                q = max(q, np.linalg.svd(op, compute_uv=False)[1])
                law = after
        dist = [initial]
        for step in moves:
            after = dist[-1] @ step
            op = np.sqrt(dist[-1][:, None])*step/np.sqrt(after)
            assert np.linalg.svd(op, compute_uv=False)[1] <= q+1.e-10
            checks["tensor_contractions"] += 1
            dist.append(after)
        f = rng.normal(size=(N+1, len(initial)))
        f -= (np.array(dist)*f).sum(axis=1)[:, None]
        gram = np.empty((N+1, N+1))
        for i in range(N+1):
            w = dist[i]*f[i]
            for j in range(i, N+1):
                gram[i, j] = gram[j, i] = w @ f[j]
                if j < N:
                    w = w @ moves[j]
        alt = (-1.)**np.arange(N+1)
        B = (1+q)/(1-q)
        assert gram.sum() <= B*B*(alt @ gram @ alt)+1.e-9
        assert gram.trace()/B <= gram.sum() <= gram.trace()*B
        checks["conditional_variances"] += 1


if __name__ == "__main__":
    matrices()
    folded()
    sharpness()
    wilson_reflections()
    cells = [local(1, n, b) for n in range(3, 9) for b in (.65, 1.35)]
    cells.extend([local(2, n, .9) for n in range(3, 6)])
    print(json.dumps({"scope": "Finite models only. No physical rate inferred.",
                      "checks": dict(checks), "spin_width_length_b_C1_C6": cells},
                     indent=2, sort_keys=True))
