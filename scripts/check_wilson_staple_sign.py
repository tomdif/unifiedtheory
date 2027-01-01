"""Independent finite checks of WILSON_STAPLE_SIGN.md."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb, factorial, prod
import os

from flint import arb, ctx

from check_wilson_noisy_bands import conjugate, qmul


def geometry():
    def move(p, i, s=1):
        return tuple(x+s*(j==i) for j,x in enumerate(p))
    def edge(x,y):
        assert sum(abs(a-b) for a,b in zip(x,y)) == 1
        return frozenset((x,y))
    w = [(-i,0,0,0) for i in range(4)]
    up = [move(p,1) for p in w]
    q = [edge(x,y) for x,y in zip(w,w[1:])]
    u = [edge(x,y) for x,y in zip(w,up)]
    v = [edge(x,y) for x,y in zip(up,up[1:])]
    high = set(u[1:]+v)
    assert len(high)==6 and not high.intersection(q)
    faces = []
    for j in range(3):
        for i,s in product((1,2,3),(-1,1)):
            a,b = w[j:j+2]
            c,d = move(a,i,s),move(b,i,s)
            st = {edge(a,c),edge(c,d),edge(d,b)}
            assert not st.intersection(q)
            if i==1 and s==1:
                assert st=={u[j],v[j],u[j+1]}
            faces.append(frozenset(st|{q[j]}))
    assert len(set(faces))==18
    rows = []
    for L in (2,3,7,16,61,256):
        line = [(i,0,0,0) for i in range(L)]
        stars = [(x,i,s) for x in line for i in range(4) for s in (-1,1)
                 if move(x,i,s) not in set(line)]
        bdy = {edge(x,move(x,i,s)) for x,i,s in stars}
        assert len(bdy)==6*L+2==len({move(*z) for z in stars})
        assert not bdy.intersection(high)
        assert bdy.intersection(q+u)=={q[0],u[0]}
        assert len(bdy|set(q)|high)==len(bdy)+8
        assert set(w[2:]).isdisjoint(set(line)|{move(*z) for z in stars})
        adj = defaultdict(set)
        exteriors = set()
        def join(a,b,pair):
            assert set(pair).isdisjoint(bdy|set(q))
            adj[a].add(b)
            adj[b].add(a)
            exteriors.update(pair)
        for x in line:
            for a,b in combinations([z for z in stars if z[0]==x],2):
                if a[1]!=b[1]:
                    y = move(move(*a),*b[1:])
                    assert y==move(move(*b),*a[1:])
                    join(a,b,[edge(move(*a),y),edge(move(*b),y)])
            y = move(x,0)
            if y in line:
                join((x,2,1),(y,2,1),[edge(x,y),edge(move(x,2),move(y,2))])
        seen = {(w[0],0,-1)}
        todo = list(seen)
        while todo:
            z = adj[todo.pop()] - seen
            seen.update(z)
            todo.extend(z)
        assert seen==set(stars)
        rows.append([L,len(seen),len(exteriors)])
    return {"incident_faces":len(faces),"sites_exits_comparison_links":rows}


def design():
    trials = 0
    for m,t,n,N,h,d in ((14,5,4,10,3,256),(20,7,6,16,4,384),(32,3,2,20,11,512)):
        j = t*d
        visits = [n]*(3*(m-2))+[N]*27+[h]*6
        K = sum(visits)
        assert K==3*(m-2)*n+27*N+6*h
        others = d-4*(m+8)
        # Remaining indices are arbitrary outside the prescribed set.
        ways,rem = 1,j
        for a in visits:
            ways *= comb(rem,a)
            rem -= a
        assert rem==j-K
        total = ways*others**rem
        p = F(prod(range(rem+1,j+1)),d**K*factorial(n)**(3*(m-2))*factorial(N)**27*factorial(h)**6)
        p *= F(others,d)**rem
        assert p==F(total,d**j)
        trials += 1
    return {"exact_allocations":trials}


def add(xs):
    return tuple(map(sum,zip(*xs)))


def scale(s,x):
    return tuple(s*v for v in x)


def im(q):
    return (0,*q[1:])


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def adj(u,x):
    return qmul(qmul(u,x),conjugate(u))


def pair(q,S):
    D = [im(qmul(x,conjugate(y))) for x,y in zip(q,S)]
    return dot(D[0],adj(q[0],D[1])),dot(D[0],adj(qmul(q[0],q[1]),D[2]))


def gauge():
    # Noncommuting rational unit quaternions, including varying nonzero
    # scalar parts. Build each S from six paths with random endpoint frames.
    def frame(m):
        u = (1+m%5,-2+(3*m)%7,1+(m*m)%7)
        u2 = dot(u,u)
        return tuple(F(x,1+u2) for x in (1-u2,*(2*v for v in u)))
    def transform(x,g,h):
        return qmul(qmul(g,x),conjugate(h))
    tests = 0
    missing = [0,0]
    for k in range(48):
        a = [frame(k+7*j) for j in range(4)]
        q = [frame(23*k+11*j) for j in range(3)]
        S,Sp = [],[]
        for j in range(3):
            direct,rotated = [],[]
            for c in range(6):
                n = 18*k+6*j+c
                u,v,w,g,h = [frame(n+i) for i in (4,7,10,19,23)]
                direct.append(qmul(qmul(u,v),w))
                rotated.append(qmul(qmul(transform(u,a[j],g),transform(v,g,h)),transform(w,h,a[j+1])))
            S.append(add(direct))
            Sp.append(add(rotated))
            assert Sp[j]==transform(S[j],a[j],a[j+1])
            X = add([scale(53,S[j]),q[j]])
            assert im(qmul(X,conjugate(S[j])))==im(qmul(q[j],conjugate(S[j])))
        qp = [transform(x,g,h) for x,g,h in zip(q,a,a[1:])]
        assert pair(q,S)==pair(qp,Sp)
        for i in (1,2):
            def wrong(y,P):
                D = [im(qmul(x,conjugate(z))) for x,z in zip(y,P)]
                return dot(D[0],D[i])
            missing[i-1] += int(wrong(q,S)!=wrong(qp,Sp))
        tests += 1
    assert min(missing)>40
    return {"gauge_changes":tests,"invariant_pairs":tests,"transport_omission_mismatches":missing}

def displacement():
    # Construct three conditional linearization centers with S_i equal to
    # 6 times the selected signs. A common small angle allows exact rational
    # normalization using the rational parametrization of the circle.
    tests = 0
    dirs = [(F(1),F(0)),(F(0),F(1)),(F(3,5),F(4,5)),(F(5,13),F(-12,13))]
    for k,s,xy in product((10,100,500,1000),(-1,1),dirs):
        a,c = F(k*k-1,k*k+1),F(2*k,k*k+1)
        assert a*a+c*c==1
        # h/(12b)=c/a, so the scaled residual is a times its ideal value.
        b,h = k*k-1,24*k
        S = [(6*e,0,0,0) for e in (s,1,1)]
        V = [(0,*u,0) for u in (xy,*dirs[:2])]
        q = [add((scale(a/6,P),scale(c,v))) for v,P in zip(V,S)]
        for x,v,P in zip(q,V,S):
            assert dot(x,x)==1
            assert scale(F(6*b,1)/a,x)==add((scale(b,P),scale(F(h,2),v)))
        T = scale(F(2*b,h)**2,pair(q,S))
        val = dot(xy,T)
        assert abs(val-s) <= 4*c
        if k>=100:
            assert abs(val-s)<F(1,100)
        tests += 1
    return {"center_triples":tests}


def score_curvature():
    tests = 0
    for h in (1,2,3,8,13,21):
        for p,i in product(range(h+1),range(-32,33)):
            x = F(i,32)
            assert p/(2+x)-(h-p)/(2-x) == (2*(2*p-h)-h*x)/(4-x*x)
            assert F(h,9) <= p/(2+x)**2+(h-p)/(2-x)**2 <= h
            tests += 1
    return {"grid_points":tests}


def scales():
    ctx.prec = 180
    # These log b values are test parameters for scale separation.
    rows = []
    for l in (120,240,480,960):
        b = arb(l).exp()
        t_lo,t_hi = arb(l)**12,b/l
        N,h = b/l**2,b.sqrt()*l**2
        rho = l**2/N.sqrt()
        assert t_lo < N < t_hi < b
        assert h*rho < l**6 and h*h/N < 2*l**6
        assert h**3/b**2 < arb(1)/100000
        val = (t_hi/t_lo).log()/l
        m = int((1000*val).floor().unique_fmpz())
        assert m>0
        rows.append([l,m])
    return {"log_b_and_floor_log_width_ratio_thousandths":rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    args = parser.parse_args()
    result = {f.__name__: f() for f in (geometry,design,gauge,displacement,score_curvature,scales)}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("OrbitPatch","StapleSign")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
