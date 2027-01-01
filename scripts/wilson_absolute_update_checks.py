#!/usr/bin/env python3
"""Independent finite tests for small readings and an almost stationary function."""
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
from itertools import product
from pathlib import Path
from random import Random
import argparse
import json

if not __debug__:
    raise RuntimeError('Assertions required')

OUT = Path(__file__).resolve().parents[1]/'data/wilson_absolute_update_checks.json'


def trace(A):
    return sum(A[i,i] for i in range(A.nrows()))


def root(a,b):
    u = arb(a).sqrt()-arb(b).sqrt()
    return u*u


def entr(a):
    return a*arb(a).log() if a else arb(0)


def weighted(K,rng,out,rare):
    d = range(K.nrows())
    a,c,j,s = 9,8,2,22
    r = a+c-j
    T = [K**l for l in range(s+3)]
    Z = [trace(t) for t in T]
    f = {x:Q(rng.randint(0,5),5) for x in product(d,repeat=3)}
    if rare:
        f = {x:Q(int(x==(0,1,1))) for x in f}
    def point(x,w,y,z,i):
        return arb(T[i][x,y]/T[r-i][y,z]).log()

    def pin(i):
        return sum(T[i][x,y]*T[a+1-i][y,t]*T[r-a-1][t,z]*T[j][z,w]*
                   T[s-a-c][w,x]/Z[s]*f[x,w,t]*point(x,w,y,z,i)
                   for x,w,y,t,z in product(d,repeat=5))

    p = sum(T[a+1][x,t]*T[c-1][t,w]*T[s-a-c][w,x]/Z[s]*v
            for (x,w,t),v in f.items())
    assert 0 < p < 1
    total = info = arb(0)
    for i in range(1,6):
        k = r-i-1
        gain = m1 = m2 = Q(0)
        wc = left = right = kl = step = mart = arb(0)
        for x,w,z,y,y0 in product(d,repeat=5):
            fac = T[j][z,w]*T[s-a-c][w,x]*K[y0,y]
            alpha = fac*T[i][x,y0]*T[k][y,z]/Z[s]
            beta = fac*T[i+1][x,y]*T[k+1][y0,z]/Z[s+2]
            star = fac*T[i][x,y]*T[k][y0,z]/Z[s]
            def avg(q,l):
                return sum(T[l][q,t]*T[c-1-j][t,z]*f[x,w,t]
                           for t in d)/T[l+c-1-j][q,z]
            v,v0,u = avg(y,a-i),avg(y0,a-i),avg(y0,a-i+1)
            m1 += alpha*v
            m2 += beta*v
            gain += alpha*(v-v0)
            left += alpha*root(v,v0)
            right += v*root(alpha,star)
            wc += v*root(alpha,beta)
            kl += alpha*v*arb(alpha/beta).log()
            step += alpha*(entr(v)-entr(u))
            mart += alpha*root(v,u)
        assert m1==p
        assert wc < kl+m2-m1 and mart<step and gain*gain < 4*left*right
        assert (kl-pin(i)+pin(i+1)-p*arb(Z[s+2]/Z[s]).log()).contains(0)
        # Independent sum after eliminating the extra state from beta.
        q = Q(0)
        for x,w,y,z,t in product(d,repeat=5):
            q += (T[i+1][x,y]*T[k+2][y,z]*T[j][z,w]*T[s-a-c][w,x]/Z[s+2]
                  *T[a-i][y,t]*T[c-1-j][t,z]*f[x,w,t]/T[k][y,z])
        assert m2==q
        out['nonzero_normalization'] += int(m2!=m1)
        out['weighted_steps'] += 1
        total += kl
        info += step
    assert (total-pin(1)+pin(6)-5*p*arb(Z[s+2]/Z[s]).log()).contains(0)
    assert 0 < info < -entr(p)
    out['entropy_sums'] += 1


def score(t,s,out):
    # Two-state semigroup with Perron eigenvalue one.
    D = range(2)
    w = arb(t).log()
    def value(i,j,a,deriv):
        r = t**a*(1 if i==j else -1)
        return w*r/2 if deriv else (1+r)/2
    for a in range(1,s):
        plus = cross = diff = mean = arb(0)
        for i,j in product(D,repeat=2):
            u,v = value(i,j,a,0),value(i,j,s-a,0)
            p = u*v/(1+t**s)
            x = value(i,j,a,1)/u
            y = value(i,j,s-a,1)/v
            plus += p*(x*x+y*y)
            cross += p*x*y
            diff += p*(x-y)*(x-y)
            mean += p*x
        assert (cross-w*w*t**s/(1+t**s)).contains(0)
        assert (mean-w*t**s/(1+t**s)).contains(0)
        assert (plus-diff-2*cross).contains(0)
        out['score_pairs'] += 1


def smoothing(W,T,out,rng):
    n = W.nrows()
    d = range(n)
    assert W==W.transpose()
    p = [sum(W[i,j] for j in d) for i in d]
    P = Mat([[W[i,j]/p[i] for j in d] for i in d])
    Pi = Mat([[p[i]*int(i==j)/sum(p) for j in d] for i in d])
    assert Pi*P==P.transpose()*Pi
    S,H = P**T,P**(2*T)
    D = Pi*(H-P*H)
    def quad(x,A):
        return (x.transpose()*A*x)[0,0]
    signs = [Mat([[j] for j in v]) for v in product((-1,1),repeat=n)]
    eta = max(quad(x,D) for x in signs)
    assert eta>0
    def norm(x):
        return sum(Pi[i,i]*abs(x[i,0]) for i in d)
    def mul(x,y):
        return Mat([[x[i,0]*y[i,0]] for i in d])
    for x in signs:
        assert norm(H*x-P*H*x)<=eta
        assert quad(S*x,Pi-Pi*P)==quad(x,D)
        out['dual_energy'] += 1
    for f in (signs[3],Mat([[Q(rng.randint(-9,9),9)] for i in d])):
        h = H*f
        assert norm(h-H*h) <= 2*T*eta
        for g in signs:
            assert norm(H*mul(h,g)-mul(h,H*g)) <= 16*T*eta
            assert norm(P*H*mul(h,g)-mul(h,P*H*g)) <= (16*T+8)*eta
            a = mul(h,H*g)
            assert norm(a-P*a) <= 4*eta
            out['commutators'] += 2
        for k in (2,7,17):
            b = [min(2**k-1,int((1+h[i,0])*2**(k-1))) for i in d]
            for i,j in product(d,repeat=2):
                z = sum((((b[j]>>l)&1)-((b[i]>>l)&1))*
                       int((b[j]>>(l+1))==(b[i]>>(l+1))) for l in range(k))
                assert z == (b[j]>b[i])-(b[j]<b[i])
                dh = h[j,0]-h[i,0]
                assert abs(dh) <= z*dh+Q(2,2**k)
                out['prefix_pairs'] += 1
            def variation(A):
                return sum(Pi[i,i]*A[i,j]*abs(h[i,0]-h[j,0]) for i,j in product(d,repeat=2))
            assert variation(H)<=Q(2,2**k)+24*k*T*eta
            assert variation(P*H)<=Q(2,2**k)+24*k*T*eta
            assert variation(P)<=variation(H)+variation(P*H)<=Q(4,2**k)+50*k*T*eta
            out['absolute_steps'] += 1
    out['reversible_matrices'] += 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    out = dict.fromkeys(('score_pairs','weighted_steps','nonzero_normalization',
        'entropy_sums','commutators','prefix_pairs','dual_energy','absolute_steps',
        'reversible_matrices'),0)
    rng = Random(271644)
    ctx.prec = 240
    for t,s in product((Q(1,3),Q(7,8),Q(9999999,10000000)),(16,27)):
        score(t,s,out)
    for K in (Mat([[9,2],[2,13]]),Mat([[10000001,1],[1,10000001]]),
              Mat([[27,6,2],[6,18,3],[2,3,29]])):
        for rare in (False,True):
            weighted(K,rng,out,rare)
    for n,T in product((3,4,6),(1,4,9)):
        U = Mat([[rng.randrange(1,10) for _ in range(n)] for _ in range(n)])
        W = U+U.transpose()
        smoothing(W,T,out,rng)
        V = Mat([[W[i,j]*10**(8*int(i//2==j//2)) for j in range(n)] for i in range(n)])
        smoothing(V,T,out,rng)
    body = json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert body == OUT.read_text()
    print(body)


if __name__=='__main__':
    main()
