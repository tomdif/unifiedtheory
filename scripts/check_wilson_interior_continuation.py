"""Balanced-pair diagnostics with finite latent action and exact threshold tests."""
import argparse
from fractions import Fraction
import json
from math import log

import numpy as np


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def balance(b, nu):
    f = np.sqrt(nu/b.sum(axis=1))
    for _ in range(300):
        row = f*(b@f)
        if np.max(abs(row/nu-1)) < 1.e-13:
            return f
        f *= np.sqrt(nu/row)
    raise ArithmeticError("Symmetric balancing failed")


def ent(p, q):
    return float(np.sum(p*np.log(p/q)))


def diagonal_grid(n):
    B = 2
    assert n % (4*B) == 0
    m = n//B
    rows = m//2
    assert rows % 2 == 0
    for swap in (-1, 1):
        positions = set()
        for k in range(rows):
            for l in range(m):
                x, y = (k+swap*l)*B, (k-swap*l)*B
                turns, x0 = divmod(x, n//2)
                y0 = (y-turns*(n//2)) % (2*n)
                positions.add((x0//B, y0//B, (-1)**k))
        expected = {(j, (j+2*r) % (2*m), (-1)**(j+r))
                    for j in range(rows) for r in range(m)}
        assert positions == expected
    return len(positions)*2


def cap_powers():
    alpha, e = Fraction(1, 32), Fraction(5, 32)
    bad = (2*e-alpha)/2
    good = Fraction(1, 2)-2*e-2*alpha
    rate = min(bad, good)/3
    assert bad == Fraction(9, 64)
    assert good == Fraction(1, 8)
    assert rate == Fraction(1, 24)
    return dict(exception=str(bad), complement=str(good), H_error=str(rate))


def check_endpoints(Q, V, R, trial, p, J, v, N, y, A):
    U = V-.5*(A[:, None]+A[None, :])
    nu = v*v
    def tilted(t):
        return R*np.exp(t*U)
    def transfer(t):
        return tilted(t).sum(axis=0)/np.outer(v, v)
    M = tilted(-y)
    s = balance(M.sum(axis=0), nu)
    assert np.max(abs(p-M*np.outer(s, s))) < 1.e-11
    assert np.max(abs(Q-transfer(0.))) < 1.e-11
    for t in (y, -2*y):
        T = transfer(t)
        op = np.linalg.norm(T, ord=2)
        assert tilted(t).sum() <= op+1.e-11
        trace = np.trace(np.linalg.matrix_power(T/op, 2*N))
        assert trace >= 1-1.e-10
        ratio = (np.trace(np.linalg.matrix_power(Q, N-1))
                 / np.trace(np.linalg.matrix_power(Q, N)))
        assert np.sum(trial*np.exp(t*U)) <= op*ratio+1.e-10
    # Test every upper level set, even if the asymptotic cutoff is inactive.
    for c in (.99*s).tolist()+[float(max(s))*1.01]:
        E = s > c
        a = nu[E].sum()
        square = np.outer(E, E)
        mass = np.sum(R*square)
        assert mass+1.e-11 >= R[:, E, :].sum()**2
        inv = np.sum(tilted(y)*square)
        assert inv <= np.linalg.norm(transfer(y), ord=2)*a+1.e-11
        assert c*c*mass**2 <= np.sum(p*square)*inv+1.e-11
        d = np.sum(p*(1-J))
        rhs = 2*a+c*c*np.sqrt(np.sum(R*(1-J)**2)*np.sum(tilted(-2*y)))
        assert d <= rhs+1.e-11


def test(n, N, seed):
    rng = np.random.default_rng(n*10000+N*10+seed)
    d, b = n+1, 8. + 2*seed
    marks = np.r_[0., rng.uniform(.7, 1., d)]
    v0 = rng.uniform(.85, 1., n)
    attrs = rng.uniform(.005, .08, (d, n))
    attrs[:n] += np.diag(rng.uniform(.65, .75, n))
    blocks = attrs[:, :, None]*attrs[:, None, :]
    base = np.outer(v0, v0) - blocks.sum(axis=0)
    assert np.min(base) > 0
    blocks = np.concatenate((base[None], blocks), axis=0)
    t = np.einsum('i,ijk->jk', np.exp(b*marks), blocks)
    blocks /= np.linalg.eigvalsh(t)[-1]
    V = marks[:, None, None]
    def step(g):
        return blocks*np.exp(g*V)
    Q = step(b).sum(axis=0)
    q = np.linalg.eigvalsh(Q)
    assert q[0] > 0 and abs(q[-1]-1) < 1.e-12
    def power(t):
        return np.linalg.matrix_power(Q, t)
    def z(t):
        return np.trace(power(t))
    def unit(t):
        return np.sqrt(np.diag(power(t))/z(t))
    v = unit(N)
    nu = v*v
    vv = np.outer(v, v)
    m = N//2
    H = power(m)/vv/np.sqrt(z(N))
    J = power(N)/vv/z(N)
    assert np.max(abs(H@np.diag(nu)@H-J)) < 1.e-11
    assert abs(np.sum(nu*np.diag(H)**1.5)) <= z(N//4)/z(N)**.25+1.e-10
    norm = z(m)/np.sqrt(z(N))
    baseline = nu@H@nu
    assert norm-baseline >= np.sqrt(np.sum(q[:-1]**N)/z(N))-1.e-10
    R = step(b)*vv
    trial = step(b)*power(N-1)/z(N)
    assert abs(np.sum(trial)-1) < 1.e-12
    assert np.max(abs(trial.sum(axis=(0, 1))-nu)) < 1.e-12
    assert R.sum() <= 1+1.e-12
    assert ent(trial, R) <= log(z(N-1)/z(N))+1.e-11
    assert np.sum(R*(1-J)) <= 1-z(N+1)/z(N)+1.e-12
    arcs = (N//4, N//4-1)
    C = 1.
    for r in arcs:
        a = np.sqrt(z(N-2*r)/z(N))
        C *= a
        assert np.max(v-a*(power(r)@unit(N-2*r))) < 1.e-11

    def pi(g):
        lifted = step(g)
        f = balance(lifted.sum(axis=0), nu)
        return lifted*np.outer(f, f)
    def score(g):
        return np.sum(pi(g)*H)-baseline

    assert abs(score(0.)) < 1.e-10
    assert ent(trial, pi(b)) <= ent(trial, R)+1.e-10
    A = rng.uniform(.1, .9, n)
    derivatives = 0
    for g in (0., b*.17, b*.43, b*.86, b-.05, b):
        p = pi(g)
        P = p.sum(axis=0)/nu[:, None]
        assert np.max(abs(P.sum(axis=1)-1)) < 1.e-11
        assert np.linalg.eigvalsh(p.sum(axis=0))[0] >= -1.e-11
        assert score(g) >= -1.e-11
        y = b-g
        check_endpoints(Q, V, R, trial, p, J, v, N, y, A)
        rhs = 2*ent(trial, R)+2*y*np.sum(trial*V)+log(np.sum(R*np.exp(-2*y*V)))
        assert ent(p, R) <= rhs+1.e-10
        d = np.sum(p*(1-J))
        assert d*log(N) <= ent(p, R)+log(1+(N-1)*(1-z(N+1)/z(N)))+1.e-10
        upper = z(N//4)**(2/3)*z(N)**(-1/6)*max(0., d)**(1/3)
        assert -1.e-10 <= norm-np.sum(p*H) <= upper+1.e-10
        Mt = step(b-2*y).sum(axis=0)
        inner = power(arcs[0])@Mt@power(arcs[1])
        assert v@Mt@v <= C*np.linalg.norm(inner)+1.e-10
        assert np.sum(inner*inner) <= z(N)*np.sum(trial*np.exp(-4*y*V))+1.e-10
        if 0 < g < b:
            s = (p*V).sum(axis=(0, 2))/nu
            u = np.linalg.solve(np.eye(n)+P, s)
            residual = p*(V-u[None, :, None]-u[None, None, :])
            assert np.max(abs(residual.sum(axis=(0, 2)))) < 1.e-10
            derivative = np.sum(H*residual)
            h = 1.e-5
            assert abs((score(g+h)-score(g-h))/(2*h)-derivative) < 1.e-8
            derivatives += 1
    return derivatives


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    thresholds = []
    for a, u in ((".30598", ".10330"), (".30585", ".10320"),
                 (".30151", ".10000"), (".29789", ".097382")):
        x, y = Fraction(a), Fraction(u)
        slack = y-(1+y)*x*x
        assert slack > 0
        thresholds.append(dict(allowance=a, trace_excess=u, strict_slack=str(slack)))
    settings = [test(n, N, j) for n in (2, 3, 5) for N in (8, 12, 24, 32)
                for j in range(3)]
    print(json.dumps(dict(thresholds=thresholds, matrix_settings=len(settings),
                          entropy_comparisons=6*len(settings), derivative_tests=sum(settings),
                          endpoint_tests=6*len(settings), cap_powers=cap_powers(),
                          alternating_positions=sum(diagonal_grid(8*k) for k in range(1, 17)),
                          scope="small latent-action matrices, grid and exact scalar checks"),
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
