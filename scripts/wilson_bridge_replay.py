#!/usr/bin/env python3
"""Finite tests for projection transport, susceptibility and loss of a common bit."""
from pathlib import Path
from itertools import product, combinations
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
from random import Random
import argparse
import json

OUT = Path(__file__).resolve().parents[1]/'data/wilson_bridge_replay.json'
if not __debug__:
    raise RuntimeError('Assertions required')


def matrix(n, f):
    return Mat([[f(i,j) for j in range(n)] for i in range(n)])


def psd(M, out):
    d = range(M.nrows())
    assert M == M.transpose()
    for k in range(1,M.nrows()+1):
        for s in combinations(d,k):
            minor = matrix(k, lambda i,j: M[s[i],s[j]]).det()
            assert minor >= 0
            out['principal_minors'] += 1


def angle(K, rho, out):
    n = K.nrows()
    d = range(n)
    for u,v in product(d,repeat=2):
        h = (K**3)[u,v]
        A = matrix(n, lambda i,j: K[u,i]*K[i,j]*K[j,v]/h)
        for T in (A,A.transpose()):
            p = [sum(T[i,j] for j in d) for i in d]
            q = [sum(T[i,j] for i in d) for j in d]
            assert sum(p)==1 and sum(q)==1
            M = matrix(n,lambda i,j: rho**2*(int(i==j)*p[i]-p[i]*p[j])+
                p[i]*p[j]-sum(T[i,k]*T[j,k]/q[k] for k in d))
            assert all(sum(M[i,j] for i in d)==0 for j in d)
            psd(M,out)
            if n==2:
                assert all(M[i,j] == 0 for i,j in product(d,repeat=2))
            out['conditional_angles'] += 1


def paths(rng, K, t, m, u, v, out):
    d = range(K.nrows())
    states = list(product(d,repeat=m))
    N = len(states)
    rho = t/(1+t*t)
    ind = dict(zip(states,range(N)))
    Z = (K**(m+1))[u,v]

    def mass(x):
        val = Q(1)
        for a,b in zip((u,)+x,x+(v,)):
            val *= K[a,b]
        return val/Z
    p = [mass(x) for x in states]
    assert sum(p)==1
    blocks = []
    for j in range(m):
        subsets = []
        for y in product(d,repeat=m-1):
            I = [ind[y[:j]+(s,)+y[j:]] for s in d]
            subsets.append((I,sum(p[i] for i in I)))
        blocks.append(subsets)

    def avg(f,j):
        g = [None]*N
        for I,s in blocks[j]:
            a = sum(p[i]*f[i] for i in I)/s
            for i in I:
                g[i] = a
        return g

    def ip(f,g):
        return sum(r*x*y for r,x,y in zip(p,f,g))

    def df(f,j):
        return [x-y for x,y in zip(f,avg(f,j))]

    def energy(f,j):
        y = df(f,j)
        return ip(y,y)

    def gradient(f):
        return [energy(f,j) for j in range(m)]

    # Exact check of sqrt(a) <= sqrt(b)+rho*sqrt(c).
    for it in range(3):
        f = [Q(rng.randrange(-19,20),19) for _ in p]
        if it==1:
            f = [Q(1 if x[0] else -1) for x in states]
        if it==2:
            f = [Q(1 if x[-1] else -1) for x in states]
        g = gradient(f)
        for i in range(m):
            h = avg(f,i)
            assert avg(h,i) == h
            for j in range(m):
                if i==j:
                    continue
                a,b = energy(h,j),g[j]
                if abs(i-j)>1:
                    assert a <= b and avg(h,j) == avg(avg(f,j),i)
                    out['commuting_pairs'] += 1
                else:
                    c = rho**2*g[i]
                    assert a <= b+c or (a-b-c)**2 <= 4*b*c
                    assert energy(avg(h,j),i) <= rho**2*a
                    out['adjacent_updates'] += 1

    J = matrix(m,lambda i,j:int(abs(i-j)==1))
    I = matrix(m,lambda i,j:int(i==j))
    M = I-rho*J
    V = M.inv()
    assert V*M == I
    W = matrix(m,lambda i,j:t**abs(i-j)*(1+t*t)/(1-t*t))
    for i,j in product(range(m),repeat=2):
        assert 0 <= V[i,j] <= W[i,j]
        # Directly compute the covariance of two single-site functions on the bridge.
        f = [Q(1 if x[i] else -1) for x in states]
        g = [Q(1 if x[j] else -1) for x in states]
        ones = [1]*N
        C = ip(f,g)-ip(f,ones)*ip(g,ones)
        assert C**2 <= V[i,j]**2 * energy(f,i)*energy(g,j)
        out['interval_pairs'] += 1
    out['bridge_laws'] += 1

def product_bounds(out):
    ctx.prec=200
    a,b=1,2
    for _ in range(10):
        for t in (Q(1,4),Q(1,2),Q(999,1000)):
            assert t**(b-a)*(1-t**(2*a))/(1-t**(2*b)) <= Q(a,b)
            rho=t/(1+t*t)
            x=arb(rho)
            assert (1/(2*x)).acosh().overlaps(-arb(t).log())
            out['geometries'] += 1
        a,b=b,a+b
    assert Q(5)*(Q(31,32))**4 > 4


def signs(out):
    # Independent signs with common hidden bit. Test entropy accounting
    # and the exact conditional-marginal coupling correction.
    ctx.prec=220
    d=(1,-1)
    for n in (2,3,6,8):
        for t in (Q(1,9),Q(2,3),Q(17,19)):
            states=list(product(d,repeat=n))
            def weight(x,w):
                p=Q(1,2)
                for v in x:
                    p *= (1+v*w*t)/2
                return p
            W={(x,w):weight(x,w) for x in states for w in d}
            p={x:W[x,1]+W[x,-1] for x in states}
            assert sum(p.values())==1
            I=sum(arb(v)*arb(2*v/p[x]).log() for (x,w),v in W.items())
            H=-sum(arb(q)*arb(q).log() for q in p.values())
            J=n*arb(2).log()-H
            assert n*t*t < 2*(J+I)
            coeff=[(t**sum(a) if not sum(a)%2 else Q(0))
                   for a in product((0,1),repeat=n)]
            D=sum(q*q for q in coeff)
            assert D == (2**n)*sum(q*q for q in p.values())
            assert J < arb(D).log()
            tv=sum(abs(v-p[x]/2) for (x,w),v in W.items())/2
            e=arb(tv)
            assert I < -e*e.log()-(1-e)*(1-e).log()+e*n*arb(2).log()
            out['sign_entropy'] += 1


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    out={k:0 for k in ('principal_minors','conditional_angles','commuting_pairs',
                       'adjacent_updates','interval_pairs','bridge_laws',
                       'geometries','sign_entropy')}
    rng=Random(12271606)
    for n,t in ((2,Q(1,10)),(2,Q(1,2)),(2,Q(31,32)),(3,Q(1,2))):
        if n==2:
            K=matrix(n,lambda i,j:(1+t*(1 if i==j else -1))/2)
        else:
            K=Mat([[37,33,31],[33,36,30],[31,30,38]])
        angle(K,t/(1+t*t),out)
        for m in ((2,4,7) if n==2 else (2,4)):
            for u,v in product(range(n),repeat=2):
                paths(rng,K,t,m,u,v,out)
    product_bounds(out)
    signs(out)
    body=json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
