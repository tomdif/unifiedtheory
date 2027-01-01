"""Finite checks for paired Wilson sign changes and time interpolation."""
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def same(x, y):
    assert np.allclose(x, y, rtol=3.e-10, atol=3.e-10), (x, y)


def le(x, y):
    assert np.all(np.asarray(x) <= np.asarray(y)+3.e-10), (x, y)


def sign_check(weight, sign, rng):
    """Use a finite pair of permutation maps, fixing the label."""
    p = weight.reshape((2, -1))
    s = sign.reshape(-1)
    same(p.sum(), 1)
    error = p[0, ~s].sum()+p[1, s].sum()
    a = rng.permutation(len(s))
    b = np.argsort(a)
    w = np.minimum(1., np.min(np.sqrt(p[:, a]*p[:, b])/p, axis=0))
    crossing = w*(s[a] != s)
    z = p.sum(axis=0)@crossing
    le(z, error+np.sqrt(error))
    return error, z, crossing


def matrix_test(n, rng):
    N = 2*n
    H = np.roll(np.eye(N), n, axis=0)
    R = rng.uniform(.05, .6, (N, N))+np.diag(rng.uniform(.8, 3., N))
    Q0 = R @ R.T
    Q = Q0 + H @ Q0 @ H
    Q /= np.linalg.norm(Q, 2)
    power = lambda k: np.linalg.matrix_power(Q, k)
    norm = np.linalg.norm
    D = int(rng.integers(2, 7))
    d = int(rng.integers(1, D))
    K = power(D)
    s = int(rng.integers(1, 8))
    f = ((np.eye(N)-H)/2)@power(s)
    G = abs(f)
    plus = np.maximum(f, 0)
    minus = np.maximum(-f, 0)
    omega = np.sum((K@plus)*(K@minus))/norm(K@plus)**2
    C = norm(K@f)**2/(norm(f)*norm(K@K@G))
    le(C, (1-omega)/(1+omega))
    a, b = power(d)@plus@power(D-d), power(d)@minus@power(D-d)
    same(norm(a), norm(b))
    same(a-b, K@f)
    le(norm(a+b), norm(K@G))
    p, q = a**2/norm(a)**2, b**2/norm(b)**2
    affinity = np.sqrt(p*q).sum()
    same(affinity, (norm(a+b)**2-norm(a-b)**2)/(norm(a+b)**2+norm(a-b)**2))
    le(affinity, omega)
    # Each transported law is a rearrangement of the corresponding output.
    r, t = rng.permutation(p.ravel()), rng.permutation(q.ravel())
    overlap = min(1., np.minimum(r, t).sum())
    cost = np.sum(r*np.log(r/p.ravel())+t*np.log(t/q.ravel()))
    ent = 0. if overlap == 1 else -overlap*np.log(overlap)-(1-overlap)*np.log1p(-overlap)
    le(np.exp(-(cost+2*ent)/(2*overlap)), affinity)
    err, z, _ = sign_check(np.stack([p, q])/2, K@f >= 0., rng)
    le(err, omega/2)
    le(2*((np.sqrt(1+4*z)-1)/2)**2, omega)
    # Double-time law with the left label retained.
    L = power(2*d)@G@power(2*(D-d))
    P = np.stack([power(2*d)@v@power(2*(D-d)) for v in (plus, minus)])
    same(P[0]+P[1], L)
    same(P[0]-P[1], K@K@f)
    e, _, change = sign_check(P*L/norm(L)**2, f>=0., rng)
    le(e, 1-C*C)
    le(C, np.sum(L*G)/(norm(L)*norm(G)))
    le(C, np.sum(f*(P[0]-P[1]))/(norm(f)*norm(L)))
    z0 = ((f/norm(f))**2).ravel()@change
    le(z0, 1-C*C+2*np.sqrt(max(0., 1-C*C)))
    le(C, np.sqrt(1-z0*z0/9))


def mul(a, b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]


def inv(q):
    return np.r_[q[0], -q[1:]]


def sinc(a):
    return np.sinc(np.linalg.norm(a)/np.pi)


def expq(a):
    return np.r_[np.cos(np.linalg.norm(a)), sinc(a)*a]


def face_test(rng):
    X, R, Y, L = rng.normal(size=(4, 4))
    X, R, Y, L = (q/np.linalg.norm(q) for q in (X, R, Y, L))
    A, b = rng.normal(size=(2, 3))*10**rng.uniform(-4., .4)
    B = mul(mul(R, np.r_[0., b]), inv(R))[1:]
    Z = mul(mul(mul(R, inv(Y)), inv(L)), X)
    actual = []
    for sign in (1, -1):
        x = mul(X, expq(sign*A))
        y = mul(Y, expq(sign*b))
        w = mul(mul(mul(x, R), inv(y)), inv(L))[0]
        same(w, mul(mul(expq(sign*A), expq(-sign*B)), Z)[0])
        actual.append(w)
    cross = np.cross(A, B)
    mean = np.mean(actual)
    same(mean, (1-.5*np.sum((expq(A)-expq(B))**2))*Z[0]
         +sinc(A)*sinc(B)*(cross@Z[1:]))
    diff = np.sum((A-B)**2)
    defect = .5*diff+np.linalg.norm(Z[1:])*np.linalg.norm(cross)
    le(Z[0]-mean, defect)
    le(defect, diff+.5*(1-Z[0]**2)*min(A@A, B@B))
    # One changed boundary link on the original anchored cylinder.
    axis = A/(1+np.linalg.norm(A))
    pair = (expq(axis)+expq(-axis))/2
    chord2 = np.sum((expq(axis)-expq(-axis))**2)
    same(pair[0], np.sqrt(1-chord2/4))
    le(1-pair[0], chord2/4)
    le(Z[0]-mul(pair, Z)[0], 1-pair[0])
    prime = -(A-B)@Z[1:]
    le(Z[0]-actual[0]+prime, .5*diff+np.linalg.norm(cross))
    le(.5*diff+np.linalg.norm(cross), 2*(A@A+B@B))


def jacobian_test(rng):
    a = rng.uniform(.02, .98)
    M = rng.normal(size=(9, 9))
    M *= a/np.linalg.norm(M, 2)
    xi = rng.normal(size=(3, 3))*10**rng.uniform(-3, .5)
    bound = (np.sqrt(2)*np.linalg.norm(xi)*np.linalg.norm(M)
             + np.linalg.norm(M)**2/(2*(1-a)))
    for sign in (1, -1):
        L = np.eye(9)
        for j, (x, y, z) in enumerate(sign*xi):
            S = np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])
            angle = 2*np.linalg.norm([x, y, z])
            U = 2*S/angle
            L[3*j:3*j+3, 3*j:3*j+3] += ((1-np.cos(angle))/angle*U
                                           +(1-np.sin(angle)/angle)*(U@U))
        le(np.linalg.norm(L, 2), 1.)
        le(np.linalg.norm(L-np.eye(9)), np.sqrt(2)*np.linalg.norm(xi))
        positive, logdet = np.linalg.slogdet(np.eye(9)+sign*L@M)
        same(positive, 1.)
        le(abs(sign*np.trace(M)-logdet), bound)


def time_test(d, lam):
    nu = np.arccosh(1+lam/2.)
    dist = np.abs(np.arange(-d, d+1))
    a = 1-dist/d if lam == 0 else np.sinh((d-dist)*nu)/np.sinh(d*nu)
    same((2+lam)*a[1:d], a[:d-1]+a[2:d+1])
    energy = np.sum(np.diff(a)**2)+lam*np.sum(a*a)
    exact = 2/d if lam == 0 else 2*np.sinh(nu)/np.tanh(d*nu)
    same(energy, exact)
    same((energy-lam)/2, 1-a[d+1])
    le(energy, 2/d+2*np.sqrt(lam+lam*lam/4))


if __name__ == "__main__":
    rng = np.random.default_rng(53358)
    for _ in range(120):
        matrix_test(int(rng.integers(2, 6)), rng)
    for _ in range(800):
        face_test(rng)
    for _ in range(250):
        jacobian_test(rng)
    for d in range(1, 81):
        for lam in (0., 1.e-6, .01, .25, 1., 3., 8.):
            time_test(d, lam)
    print(json.dumps({
        "matrix_experiments": 120,
        "adaptive_jacobians": 500,
        "paired_sign_tests": 240,
        "noncommuting_quaternion_faces": 800,
        "dirichlet_profiles": 560,
        "seed": 53358,
        "status": "passed",
        "scope": "Finite numerical identities and inequalities only"
    }, indent=2, sort_keys=True))
