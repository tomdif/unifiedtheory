#!/usr/bin/env python3
"""Exact checks on finite positive transfers. These are not Wilson estimates."""
import argparse
import itertools
import json
from pathlib import Path
from random import Random
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx

OUT = Path(__file__).resolve().parents[1]/'data/wilson_prediction_checks.json'
if not __debug__:
    raise RuntimeError('Assertions required')


def mat(n, fun):
    return Mat([[fun(i, j) for j in range(n)] for i in range(n)])


def trace(T):
    return sum(T[i, i] for i in range(T.nrows()))


def check_cards(rng, out, m, K, L, n, a, c):
    S = 2*L
    T = [K**i for i in range(S+1)]
    Z = trace(T[S])
    D = range(m)
    pairs = list(itertools.product(D, repeat=2))
    triples = list(itertools.product(D, repeat=3))
    # A two-step cylinder, deliberately not reflection invariant.
    f = mat(m, lambda i, j: Q(rng.randrange(-13, 14), 13))
    J = mat(m, lambda i, j: T[2][i, j]*f[i, j])

    def corr(p):
        return trace(J.transpose()*T[2*(n+1+p)]*J*T[S-2*(n+3+p)])/Z

    def norm(A, i):
        return sum(A[x, w]**2*T[L-i][x, w]*T[L+i][w, x] for x, w in pairs)/Z

    def predict(A, j, t):
        G = mat(m, lambda x, w: T[L-j][x, w]*A[x, w])
        H = T[t]*G
        return mat(m, lambda u, w: H[u, w]/T[L-j+t][u, w])

    M, V, b = {}, {}, {}
    for j in range(-a, n+1):
        H = T[n+1-j]*J*T[L-n-3]
        M[j] = mat(m, lambda x, w: H[x, w]/T[L-j][x, w])
        V[j] = norm(M[j], j)
        assert all(abs(M[j][x, w]) <= 1 for x, w in pairs)
        if j > -a:
            assert predict(M[j], j, 1) == M[j-1]
            b[j] = V[j]-V[j-1]
            assert b[j] >= 0
    assert V[0] == corr(0)
    assert V[-1] <= corr(1)
    out['strict_rp'] += int(V[-1] < corr(1))
    assert corr(0)-corr(1) <= b[0]
    out['reflections'] += 1
    errors = []
    for j in range(n):
        x = sum(b[i] for i in range(j-a+1, j+1))
        y = b[j+1]
        A = M[j]
        # The squared norm of the conditional mean given U,Y,W.
        p = Q(0)
        for u, v, w in triples:
            num = sum(T[a][u, l]*A[l, w]*K[l, v] for l in D)
            p += num*num*T[L-j-1][v, w]*T[L+j-a][w, u]/T[a+1][u, v]
        R = V[j]-p/Z
        assert 0 <= R <= x and (x+y)*R <= x*y
        assert predict(A, j, a) == M[j-a]
        raw = sum(T[a][u,l]*T[L-j][l,w]*T[L+j-a][w,u]*(A[l,w]-A[u,w])**2
                  for u, l, w in triples)/Z
        assert raw >= x
        assert R <= c*c*x+(1-c)**2*y
        e = max(Q(0), c*x-R)
        assert (1-c)**2*y >= c*(1-c)*x-e
        errors.append(e)
        assert V[j+1]-norm(predict(M[j+1], j+1, 1), j) == y
        assert V[j+1]-norm(predict(M[j+1], j+1, a+1), j-a) == x+y
        out['martingale_windows'] += 1
        out['positive_deficit'] += int(e > 0)
        out['strict_schwarz'] += int((x+y)*R < x*y)
    h = [Q(1)]
    for j in range(1, n+1):
        h.append(c/(1-c)*sum(h[-a:]))
        if j <= a:
            assert h[j] == c/(1-c)**j
    correction = sum(h[n-1-j]*errors[j] for j in range(n))/(1-c)**2
    assert h[n]*b[0] <= b[n]+correction <= 1+correction
    assert h[n]*(corr(0)-corr(1)) <= 1+correction
    out['recurrences'] += 1


def check_agreement(rng, out):
    # Enumeration with two pin values and arbitrary joint decision in each.
    for rep in range(12):
        m = 3
        T = [[[Q(1+rng.randrange(19)+(i==j)*rep*19)
                for j in range(m)] for i in range(m)] for _ in range(2)]
        Z = sum(sum(sum(row) for row in b) for b in T)
        bits = list(itertools.product((0, 1), repeat=m))
        for phi in (Q(1,5),Q(3,5),Q(4,5)):
            err = Q(0)
            for b in T:
                mass = sum(sum(row) for row in b)
                best = Q(0)
                for A, B in itertools.product(bits, repeat=2):
                    s = sum((A[i]+B[j])*b[i][j] for i in range(m) for j in range(m))
                    q = sum(abs(A[i]-B[j])*b[i][j] for i in range(m) for j in range(m))
                    best = max(best, phi*min(s, 2*mass-s)-q)
                    out['pin_decision_pairs'] += 1
                err += best/Z
            out['exact_agreement'] += int(err == 0)
            for A in itertools.product((-1,Q(-1,3),Q(1,2),1), repeat=m):
                var = res = Q(0)
                for b in T:
                    mass = sum(sum(row) for row in b)
                    v = sum(A[i]**2*sum(b[i]) for i in range(m))
                    var += (v-sum(A[i]*sum(b[i]) for i in range(m))**2/mass)/Z
                    res += (v-sum(sum(A[i]*b[i][j] for i in range(m))**2/
                                  sum(b[i][j] for i in range(m)) for j in range(m)))/Z
                assert res >= phi**2*var-32*phi*err/(1-phi**2)
                out['agreement_predictions'] += 1

def sign_checks(out):
    vals = [Q(1,11), Q(1,3), Q(1,2), Q(9,10), Q(997,1000)]
    for a in (1,2,3,7,25,100):
        for i, t in enumerate(vals):
            p = t**a
            c = (1-t**2)/(1-(p*t)**2)
            assert c > Q(1,a+1)
            assert sum(t**(2*k) for k in range(1,a+1)) == (1-c)/c
            assert (1-(1-p*p)*c)**(a+1) <= t**(2*a)
            for h in vals+[Q(0)]:
                for u,w in itertools.product((-1,1), repeat=2):
                    d = 1+p*t*h*u*w
                    def moment(f):
                        return sum((1+p*u*x)*(1+t*x*y)*(1+h*w*y)*f(x,y)
                                   for x,y in itertools.product((-1,1),repeat=2))/(4*d)
                    mx, my = moment(lambda x,y:x), moment(lambda x,y:y)
                    cov = moment(lambda x,y:x*y)-mx*my
                    assert (1-mx**2)*d**2 == (1-p**2)*(1-t*t*h*h)
                    assert (1-my**2)*d**2 == (1-p*p*t*t)*(1-h**2)
                    assert cov*d*d == t*(1-p*p)*(1-h*h)
                    assert cov**2 <= (1-c)*(1-mx**2)*(1-my**2)
                    out['binary_pin_laws'] += 1
        for sub in range(1,1<<len(vals)):
            p = g = Q(1)
            for i,t in enumerate(vals):
                if sub & (1<<i):
                    p *= t
                    g *= 1-(1-t**(2*a))*(1-t*t)/(1-t**(2*a+2))
            assert (a+1)*(1-g) >= 2*(1-p**a)
            assert (a+1)*(1-p**2) >= 2*(1-p**(a+1))
            out['product_coefficients'] += 1
    assert sum(Q(1000,1009)**i for i in range(1,101)) > 63
    for prec in (160,240):
        ctx.prec=prec
        z=(1+arb(7).sqrt())/3
        assert z > 1 and (1/z+1/z**2-arb(3)/2).contains(0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    out = {k:0 for k in ('strict_rp','reflections','martingale_windows',
                         'positive_deficit','strict_schwarz','recurrences',
                         'pin_decision_pairs','exact_agreement','agreement_predictions',
                         'binary_pin_laws','product_coefficients')}
    rng = Random(271607)
    for m in (2,3,4):
        for kind in range(3):
            T = mat(m, lambda i,j: rng.randrange(1,9))
            K = T*T.transpose()+mat(m, lambda i,j: int(i==j)*(1+kind*50))
            if kind==2:
                K = mat(m, lambda i,j: 1+int(i==j)*9000)
            for a,c in ((1,Q(7,10)),(2,Q(2,5)),(3,Q(3,4)),(5,Q(4,5))):
                for n in (3,6):
                    check_cards(rng, out, m, K, 18, n, a, c)
    check_agreement(rng,out)
    sign_checks(out)
    assert all(v > 0 for v in out.values())
    body = json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text() == body
    print(body)


if __name__=='__main__':
    main()
