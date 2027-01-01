"""Check the finite bridge, orientation and directional score inequalities."""
import json
import numpy as np

if not __debug__:
    raise RuntimeError("The assertions must be enabled")


def same(a, b):
    assert np.allclose(a, b, atol=3.e-10, rtol=3.e-10), (a, b)


def le(a, b):
    assert np.all(np.asarray(a) <= np.asarray(b) + 3.e-10), (a, b)


def transfer_test(T, length, d, r, event):
    n = len(T)
    power = lambda t: np.linalg.matrix_power(T, t)
    a = 2*d + 1
    c = length - a - 2*r
    assert c >= 1
    A, C, R = power(a), power(c), power(r)
    B = power(d) @ np.diag(event) @ power(d+1)
    f = (B - B.T) / A
    norm = np.trace(power(length))
    joint = np.einsum("xy,xu,uv,yv->xyuv", A, R, C, R)/norm
    same(joint.sum(), 1.)
    inner = joint.sum(axis=(2, 3))
    outer = joint.sum(axis=(0, 1))
    same(inner, A*power(length-a)/norm)
    same(inner, inner.T)
    le(0., np.linalg.eigvalsh(inner))
    cond = joint/inner[:, :, None, None]
    p = cond.sum(axis=2)
    same(p, R[None, :, :]*power(c+r)[:, None, :]/power(c+2*r)[:, :, None])
    same(cond.sum(axis=3), p.transpose(1, 0, 2))
    approx = np.einsum("xyuv,xy->uv", joint, f)/outer
    next_B = power(d+r) @ np.diag(event) @ power(d+r+1)
    same(approx, (next_B - next_B.T) / power(a+2*r))
    v = np.sum(inner*f*f)
    assert v > 1.e-19
    v_next = np.sum(outer*approx*approx)
    pi = inner / inner.sum(axis=1, keepdims=True)
    g = (pi*f).sum(axis=1)
    w = np.sum(inner*(f-g[:, None])**2)
    le(v/2, w)
    m = np.einsum("xyuv,xy->xv", joint, f)/joint.sum(axis=(1, 2))
    risk = np.sum(joint*(f[:, :, None, None]-m[:, None, None, :])**2)
    le(risk, v-v_next)
    left = 2*inner*np.maximum(f, 0.)**2/v
    right = 2*inner*np.maximum(-f, 0.)**2/v
    same(left.sum(), 1.)
    same(right, left.T)
    tilt_a = np.einsum("xy,xyuv->uv", left, cond)
    tilt_b = np.einsum("xy,xyuv->uv", right, cond)
    aff = np.sqrt(tilt_a*tilt_b).sum()
    le(v*(1 - np.sqrt(max(0., 1-aff**2)))/2, v-v_next)
    # Check both intermediate laws for every possible pair of inputs.
    kl = np.sum(p[:, :, None, :]*np.log(p[:, :, None, :]/p[:, None, :, :]), axis=3)
    lower = np.zeros((n, n, n, n))
    for x, y, X, Y in np.ndindex(lower.shape):
        first = kl[x, Y, y] + kl[Y, x, X]
        second = kl[y, X, x] + kl[X, y, Y]
        lhs, rhs = cond[x, y], cond[X, Y]
        for mid, cost in ((cond[x, Y], first), (cond[X, y], second)):
            same(np.sum(mid*np.log(mid**2/(lhs*rhs))), cost)
        lower[x, y, X, Y] = np.exp(-min(first, second)/2)
        le(lower[x, y, X, Y], np.sqrt(lhs*rhs).sum())
    le(np.einsum("xy,ij,xyij", left, right, lower), aff)
    le(np.einsum("xy,xyyx", left, lower), aff)
    # Independent partners and the antitone quantile coupling at fixed X.
    independent = inner[:, :, None]*pi[:, None, :]
    end = np.cumsum(pi, axis=1)
    start = end-pi
    anti = np.maximum(0., np.minimum(end[:, :, None], 1-start[:, None, :])
                      - np.maximum(start[:, :, None], 1-end[:, None, :]))
    anti *= inner.sum(axis=1)[:, None, None]
    delta2 = (f[:, :, None] - f[:, None, :])**2
    same((independent*delta2).sum(), 2*w)
    H = np.sqrt(p[:, :, None, :]*p[:, None, :, :]).sum(axis=3)
    G = (2*p[:, :, None, :]*p[:, None, :, :]
         /(p[:, :, None, :]+p[:, None, :, :])).sum(axis=3)
    J = np.minimum(kl, kl.transpose(0, 2, 1))
    le(H**2, G)
    le(np.exp(-J), H**2)
    for coupling in (independent, anti):
        same(coupling.sum(axis=1), inner)
        same(coupling.sum(axis=2), inner)
        charge = coupling*delta2
        le((charge*G).sum(), 4*risk)
        if charge.sum() > 1.e-15:
            tilted = charge/charge.sum()
            le(np.exp(-(tilted*J).sum())*charge.sum(), 4*risk)
            for M in (0., .1, .5, 2.):
                le(np.sum(charge[J <= M])*np.exp(-M), 4*risk)
    return n**4


def circle_test(a, b, c, freq):
    # Use the difference y-x as the angular coordinate with x pinned at 0.
    N = 128
    y = np.arange(N)[:, None]*(2*np.pi/N)
    v = y.T
    pi = np.exp(a*np.cos(y))
    pi /= pi.sum()
    p = np.exp(b*np.cos(v-y)+c*np.cos(v))
    p /= p.sum(axis=1, keepdims=True)
    prob = pi*p
    A = np.cos(freq*y)
    first = -freq*np.sin(freq*y)
    h = first - a*np.sin(y)*A
    same(np.sum(pi*h), 0.)
    raw = b*np.sin(v-y)
    score = raw - (p*raw).sum(axis=1, keepdims=True)
    fisher = (p*score**2).sum(axis=1, keepdims=True)
    charge = h+A*score
    w = np.sum(pi*h*h)
    same((prob*charge).sum(axis=0)/prob.sum(axis=0), 0.)
    same((prob*h*charge).sum(), w)
    cost = (prob*charge**2).sum()
    same(cost, w + np.sum(pi*A**2*fisher))
    derivative = -b*np.cos(v-y)
    log_hess = -a*np.cos(y)+derivative-(p*derivative).sum(axis=1, keepdims=True)-fisher
    same(cost, np.sum(prob*(first**2 - log_hess*A**2)))
    prediction = np.sum(prob*h, axis=0)/prob.sum(axis=0)
    risk = np.sum(prob*(h-prediction)**2)
    le(w*w/cost, risk)
    dh = -freq**2*A-a*(np.cos(y)*A+np.sin(y)*first)
    same(np.sum(pi*A*dh), -w)


def geodesic_test(rng):
    # Check shortest-path recovery on observed tree neighborhoods.
    n = 128
    perms = [rng.permutation(n) for _ in range(2)]
    labels = perms + [np.argsort(p) for p in perms]
    M = np.zeros((n, n))
    for label in labels:
        M[np.arange(n), label] += 1/len(labels)
    same(M, M.T)
    B = (1-1/n)*M+1/n**2
    Q = B @ B
    same(Q.sum(axis=1), 1.)
    eig = np.linalg.eigvalsh(Q)
    le(0., eig)
    for t in (3, 20, 50):
        power = np.linalg.matrix_power(Q, t)
        le(np.max(np.abs(n*power-1)), n*eig[-2]**t)
        le(np.trace(power)-1, n*eig[-2]**t)
    good = 0
    for root in range(n):
        paths = []
        for i, first in enumerate(labels):
            mid = first[root]
            for j, last in enumerate(labels):
                if (i-j)%4 != 2:
                    paths.append((mid, last[mid]))
        ball = {root} | {p[root] for p in labels} | {end for _, end in paths}
        if len(ball) != 1+len(labels)+len(paths):
            continue
        good += 1
        for mid, end in paths:
            same(np.nonzero(M[root]*M[:, end])[0], [mid])
            same(M[root, end], 0.)
            same((Q[root, end] - (1-(1-1/n)**2)/n)/(1-1/n)**2, 1/16)
    assert good
    return int(good*12)


def main():
    rng = np.random.default_rng(72446)
    count = points = circle = 0
    for n in (2, 3, 4, 5):
        for sample in range(4):
            root = rng.uniform(.03, .4, (n, n+1))
            root[:, :n] += rng.uniform(1., 5.)*np.eye(n)
            T = root@root.T
            T /= np.linalg.norm(T, 2)
            event = rng.permutation(np.arange(n)) < 1 + sample%(n-1)
            for d, r in ((1, 1), (1, 2), (2, 3), (3, 1), (3, 4), (4, 5)):
                points += transfer_test(T, 24, d, r, event)
                count += 1
    for a in (.1, .7, 2.):
        for b in (.1, 1., 3.):
            for c in (.2, 1.5):
                for freq in (0, 1, 2, 3):
                    circle_test(a, b, c, freq)
                    circle += 1
    recovered = geodesic_test(rng)
    print(json.dumps({
        "finite_transfer_models": 16,
        "bridge_experiments": count,
        "intermediate_laws_checked": 2*points,
        "conditional_couplings_checked": 2*count,
        "circle_score_experiments": circle,
        "circle_points_per_axis": 128,
        "unique_paths_checked": recovered,
        "seed": 72446,
        "status": "passed",
        "scope": "Finite transfer examples and circle quadrature only"
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
