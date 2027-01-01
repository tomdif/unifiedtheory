"""Exact finite checks for WILSON_SHIFT_CURVATURE.md. No lattice integral evaluated."""
from fractions import Fraction as Q
from itertools import product
import json


def matrix(n, function):
    return [[function(i, j) for j in range(n)] for i in range(n)]


def mul(a, b):
    n = len(a)
    return matrix(n, lambda i, j: sum(a[i][k]*b[k][j] for k in range(n)))


def kron(a, b):
    n = len(b)
    return matrix(n*len(a), lambda i, j: a[i//n][j//n]*b[i%n][j%n])


def exchange(model, extra):
    # The first bit flips. Symmetric and antisymmetric transfer blocks are S and R.
    v = Q(3, 4)
    S = matrix(2, lambda i, j: (1+(v if i == j else -v))/2)
    if model == 0:
        R = matrix(2, lambda i, j: Q(i == j)*Q(1-i, 2))
    elif model == 1:
        R = matrix(2, lambda i, j: Q(2, 3)*S[i][j])
    else:
        R = [[Q(2, 5), Q(-1, 12)], [Q(-1, 12), Q(1, 3)]]
    assert R[0][0]*R[1][1] >= R[0][1]**2
    T = matrix(4, lambda i, j: (S[i%2][j%2]+(1 if i//2 == j//2 else -1)*R[i%2][j%2])/2)
    assert min(map(min, T)) > 0
    if extra:
        T = kron(T, [[Q(3, 4), Q(1, 4)], [Q(1, 4), Q(3, 4)]])
    n = len(T)
    J = matrix(n, lambda i, j: Q(i//2 == j//2, 2) if extra else Q(i == j))
    return T, J


def verify(model, extra, P, D):
    T, J = exchange(model, extra)
    n = len(T)
    axis = range(n)
    L, e = P*D, P*D//2
    pairs = list(product(axis, repeat=2))
    def dot(a, b):
        return sum(a[i][j]*b[i][j] for i, j in pairs)

    powers = [matrix(n, lambda i, j: Q(i == j))]
    for _ in range(L):
        powers.append(mul(T, powers[-1]))
    K = powers[D]
    g, f = {}, {}
    for s in range(0, L+1, D):
        t = mul(J, powers[s])
        g[s] = matrix(n, lambda i, j: (t[i][j]+t[i^(n//2)][j])/2)
        f[s] = matrix(n, lambda i, j: (t[i][j]-t[i^(n//2)][j])/2)
    A = dot(g[e], g[e])
    chi = sum(mul(J, powers[L])[i^(n//2)][i] for i in axis)/sum(
        mul(J, powers[L])[i][i] for i in axis)
    xi, zeta = {}, {}
    for s in range(0, e+1, D):
        assert dot(g[s], g[L-s]) == A
        assert dot(f[s], g[L-s]) == 0
        xi[s] = sum(f[s][i][j]**2*g[L-s][i][j]/g[s][i][j]
                    for i, j in pairs if g[s][i][j])/A
        zeta[s] = sum(abs(f[s][i][j])*g[L-s][i][j] for i, j in pairs)/A
        assert 0 < xi[s] <= zeta[s] <= 1 and zeta[s]**2 <= xi[s]
    assert xi[0] == zeta[0] == 1
    assert xi[e] == (1-chi)/(1+chi)
    ratios, losses = [], []
    for s in range(0, e, D):
        t = s+D
        assert mul(K, g[s]) == g[t] and mul(K, g[L-t]) == g[L-s]
        assert mul(K, f[s]) == f[t]
        plus, minus = (matrix(n, lambda i, j: max(Q(), sign*f[s][i][j])) for sign in (1, -1))
        c = dot(plus, g[L-s])
        assert c == dot(minus, g[L-s]) == zeta[s]*A/2
        pos, neg = mul(K, plus), mul(K, minus)
        loss = sum(min(pos[x][y], neg[x][y])*g[L-t][x][y] for x, y in pairs)/c
        assert 0 <= loss < 1 and 1-loss == zeta[t]/zeta[s]
        # Pair u with its translated copy, keeping y fixed.
        paired = sum(plus[u][y]*min(K[x][u], K[x][u^(n//2)])*g[L-t][x][y]
                     for x, y in pairs for u in axis)/c
        assert 0 < paired <= loss
        h = matrix(n, lambda x, y: g[L-t][x][y]/g[t][x][y])
        def inner(a, b):
            return sum(h[x][y]*a[x][y]*b[x][y] for x, y in pairs)
        assert inner(pos, pos) == inner(neg, neg)
        w = inner(pos, neg)/inner(pos, pos)
        ratio = xi[t]/xi[s]
        assert 0 < ratio <= (1-w)/(1+w) <= 1
        ratios.append(ratio)
        losses.append(loss)
    return ratios, losses


def main():
    cases = 0
    steps = 0
    for args in product(range(3), (False, True), (8, 12), (1, 2)):
        ratios, _ = verify(*args)
        cases += 1
        steps += len(ratios)
    ratios, _ = verify(0, False, 8, 1)
    assert ratios[-1] < ratios[-2]
    # Independent directional two-state chains, L = n^3 and q^L = n^(-16).
    # Check the ordinary curvature factors before raising to L^3.
    checks = 0
    for n in range(2, 40):
        L = n**3
        r = Q(1, n**8)
        curvature = (1+r)*(1+r**3)/(1+r*r)**2
        assert r/2 < curvature-1 <= r
        assert L**3*r == n and L**3*r*r == Q(1, n**7)
        checks += 1
    print(json.dumps({
        "scope": "Exact finite matrices and spectator factors. No Wilson overlap or mass certified.",
        "transfers": cases,
        "steps": steps,
        "spectator_factors": checks,
        "penultimate_and_last_squared_ratios": [str(x) for x in ratios[-2:]],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
