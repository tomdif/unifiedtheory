#!/usr/bin/env python3
"""Exact finite-ring checks of motion, projection, and the two inactive endpoints."""
from itertools import product
from pathlib import Path
from random import Random
from flint import fmpq as Q, fmpq_mat as Mat, arb, ctx
import argparse
import json

if not __debug__:
    raise RuntimeError('Assertions required')
OUT = Path(__file__).resolve().parents[1]/'data/wilson_cut_velocity_checks.json'


def trace(A):
    return sum(A[i,i] for i in range(A.nrows()))


def motion(K, rng, out, a, c, h):
    d = range(K.nrows())
    s = a+c+h
    T = [K**i for i in range(s+3)]
    Z = [trace(t) for t in T]
    H = {t: sum(T[t][x,y]*T[s-t][y,x]*arb(T[t][x,y]).log()
                for x,y in product(d,repeat=2))/Z[s] for t in range(1,s+1)}
    for t in range(1,s-1):
        assert H[t]-2*H[t+1]+H[t+2] > 0
        out['convexities'] += 1
    f = {x: Q(rng.randrange(-7,8),7) for x in product(d,repeat=4)}
    e = h//2
    front = {}
    for sign in (1,-1):
        if sign<0:
            f = {(w,x,u,t):v for (x,w,u,t),v in f.items()}
            a,c,e = c-1,a+1,h-e
        def outside(x,w,u):
            return T[e][w,u]*T[h-e][u,x]/Z[s]

        def moment(p,k):
            return sum(outside(x,w,u)*T[p][x,t]*T[a+c-p][t,w]*v**k
                       for (x,w,u,t),v in f.items())

        diff = moment(a+1,1)-moment(a,1)
        assert diff != 0
        for j in range(1,4):
            increments = Q(0)
            for i in range(1,4):
                A,C = a-i,c-1-j
                R = A+C
                assert i+1+R+j == a+c
                p = q = g1 = g2 = v2 = r2 = cross = reverse = Q(0)
                kl = root = back = arb(0)
                for x,w,u,y0,y,z in product(d,repeat=6):
                    outside_one = outside(x,w,u)*T[j][z,w]*K[y0,y]
                    alpha = outside_one*T[i][x,y0]*T[R][y,z]
                    beta = outside_one*T[i+1][x,y]*T[R+1][y0,z]*Z[s]/Z[s+2]
                    swapped = outside_one*T[i][x,y]*T[R][y0,z]
                    def bridge(Y,k,l):
                        return sum(T[k][Y,t]*T[l][t,z]*f[x,w,u,t] for t in d)/T[k+l][Y,z]
                    now = bridge(y,A,C)
                    prev = bridge(y0,A+1,C)
                    base = bridge(y0,A,C)
                    inc, err = now-prev, prev-base
                    g = now-base
                    p += alpha
                    q += beta
                    g1 += alpha*g
                    reverse += swapped*g
                    g2 += alpha*g*g
                    v2 += alpha*inc*inc
                    r2 += alpha*err*err
                    cross += alpha*inc*err
                    kl += alpha*arb(alpha/beta).log()
                    dd = arb(alpha).sqrt()-arb(swapped).sqrt()
                    bb = arb(swapped).sqrt()-arb(beta).sqrt()
                    root += dd*dd
                    back += bb*bb
                assert p == q == 1 and g1+reverse == 0 and cross==0
                assert g2==v2+r2 and root*g2 > g1*g1, (K,i,j,g2==v2+r2,root,arb(g2),arb(g1))
                assert g1 != 0 and g2 > 0
                assert root.sqrt() < kl.sqrt()+back.sqrt()
                assert (kl-H[i]+H[i+1]-H[R]+H[R+1]-arb(Z[s+2]/Z[s]).log()).contains(0)
                assert kl>0 and back>0
                if sign>0:
                    front[i,j] = g1, diff
                else:
                    front_g, front_d = front[j,i]
                    assert front_d == -diff == front_g-g1
                    out['insertions'] += 1
                increments += v2
                out['reversals'] += 1
            assert increments < moment(a+1,2)
            out['reveals'] += 1
        out['nonzero_motion'] += 1


def endpoint(t, m, rng, out):
    rho = t/(1+t*t)
    K = Mat([[1+t,1-t],[1-t,1+t]])/2
    arc = K**5
    n = m+2
    states = list(product(range(2),repeat=n))
    def weight(x):
        q = arc[x[0],x[-1]]
        for a,b in zip(x,x[1:]):
            q *= K[a,b]
        return q/trace(K**(m+6))

    p = {x:weight(x) for x in states}
    assert sum(p.values()) == 1

    def pi(f,i):
        def at(x):
            y = x[:i]+(1-x[i],)+x[i+1:]
            return (p[x]*f[x]+p[y]*f[y])/(p[x]+p[y])
        return {x:at(x) for x in states}

    def ip(f,g):
        return sum(p[x]*f[x]*g[x] for x in states)

    def gradient(f):
        def norm2(i):
            b = pi(f,i)
            return sum(p[x]*(f[x]-b[x])**2 for x in states)
        return [norm2(i) for i in range(n)]

    def two(i):
        val = [Q(rng.randrange(-16,17),17) for _ in range(4)]
        return {x: val[2*x[i]+x[i+1]] for x in states}

    f,g = two(m//2),two(m-1)
    path = range(1,m+1)
    B = Mat([[int(i==j)-rho*int(abs(i-j)==1) for j in path] for i in path])
    H = Mat([[int(i==j)-B[i-1,j-1]/m for j in path] for i in path])
    R = B.inv()
    h = f
    I = gradient(f)
    G = gradient(g)
    assert I[0]==I[-1]==0
    U = [arb(x).sqrt() for x in I[1:-1]]
    assert all(R[i-1,j-1] <= t**abs(i-j)*(1+t*t)/(1-t*t)
               for i,j in product(path,repeat=2))
    for step in range(9):
        a = gradient(h)
        op = [pi(h,i) for i in path]
        h0 = h
        h = {x:sum(v[x] for v in op)/m for x in states}
        b = gradient(h)
        for i,j in ((0,1),(n-1,n-2)):
            assert b[i] <= a[i]+a[j]/(m*m) or (
                (b[i]-a[i]-a[j]/(m*m))**2 <= 4*a[i]*a[j]/(m*m))
            bound = sum(R[j-1,k-1]*U[k-1] for k in path)
            assert arb(b[i]).sqrt() < bound
            out['inactive_endpoints'] += 1
        for j in path:
            bound = sum(H[j-1,k-1]*arb(a[k]).sqrt() for k in path)
            sq_sum = sum(H[j-1,k-1]**2*a[k] for k in path)
            assert b[j]<=sq_sum or arb(b[j]).sqrt() < bound, (j,b[j],bound)
            out['interior_gradients'] += 1
        v = abs(ip(f,g)-ip(h,g))
        assert v < sum(arb(G[j]).sqrt()*R[j-1,k-1]*U[k-1] for j,k in product(path,repeat=2))
        # Exact same subtraction on a partially translated grid.
        for i in range(n):
            a0 = pi(h0,i)
            j = (i+1)%n
            target = {x:(1-2*x[j]) for x in states}
            # Compare original and the cut moved into an adjacent long gap.
            def new(x):
                y,z,w = x[i-1],x[i],x[j]
                l,r = (5 if i==0 else 1),(5 if i==n-1 else 1)
                return p[x]*(K**(l+1))[y,z]*(K**(r-1))[z,w]/((K**l)[y,z]*(K**r)[z,w])
            q = {x:new(x) for x in states}
            assert sum(q.values())==1
            assert sum((p[x]-q[x])*a0[x]*target[x] for x in states)==0
            out['cancellations'] += 1
        out['stops'] += 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write',action='store_true')
    args = ap.parse_args()
    rng = Random(271630)
    ctx.prec = 256
    out = dict.fromkeys(('convexities','nonzero_motion','reversals','insertions',
                         'reveals','inactive_endpoints','interior_gradients',
                         'stops','cancellations'),0)
    for K in (Mat([[19,2],[2,23]]),Mat([[100001,1],[1,100001]]),
              Mat([[30,2,4],[2,19,5],[4,5,25]])):
        for a,c,h in ((6,7,7),(9,6,5)):
            motion(K,rng,out,a,c,h)
    for m,t in product((4,6),(Q(1,2),Q(31,32),Q(9999,10000))):
        endpoint(t,m,rng,out)
    body = json.dumps(out,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert body == OUT.read_text()
    print(body)


if __name__=='__main__':
    main()
