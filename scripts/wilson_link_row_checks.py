"""Finite geometry, unit-quaternion rectangles and common projections."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, permutations
from math import asin, cos, sin, sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_link_row_checks.json"


directions=[tuple(a if i==j else 0 for i in range(4))
            for j in range(4) for a in (-1,1)]
O=(0,)*4


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def norm(x):
    return sum(u*u for u in x)


def link(x,d):
    return tuple(sorted((x,add(x,d))))


def mid2(i):
    return add(*i)


def star(x):
    return {link(x,d) for d in directions}


def opp(i):
    u=sub(i[1],i[0])
    return {link(add(i[0],v),u) for v in directions if norm(add(u,v))==2}


def near(i):
    a,b=i
    return ((star(a)|star(b))-{i,link(a,sub(a,b)),link(b,sub(b,a))}) | opp(i)


def faces(i):
    return {frozenset([i,m,tuple(sorted((i[0],m[0]))),tuple(sorted((i[1],m[1])))])
            for m in opp(i)}


def far(i,j):
    return j not in (star(i[0]) | star(i[1]) | opp(i))


def geometry(cnt):
    for u in directions:
        i=link(O,u)
        assert len(near(i))==18
        for j in near(i):
            if j in opp(i):
                assert not (opp(i) & near(j))
                continue
            x,=set(i)&set(j)
            w=sub(add(*j),add(x,x))
            m=tuple(sorted(add(a,w) for a in i))
            l=tuple(sorted((set(i)|set(m))-set(j)))
            assert opp(i)&near(j)=={m} and opp(j)&near(i)=={l}
            row={e:sum(a*b for a,b in zip(w,sub(mid2(e),mid2(i))))
                 for e in near(i) if e==j or e in near(j)}
            assert {e:v for e,v in row.items() if v}=={j:1,m:2,l:1}
            cnt["corner_rows"]+=1
        for j in star(O)-{i}:
            x,=set(j)-{O}
            for m in star(x)-{j}:
                if far(i,m):
                    cnt["paths_ending_at_three"]+=1
                    continue
                y,=set(m)-{x}
                assert y not in set(i)|set(j)
                for l in star(y)-{m}:
                    if far(i,l):
                        cnt["other_paths_at_four"]+=1
                        continue
                    assert frozenset({i,j,m,l}) in faces(i)
                    cnt["completed_squares"]+=1
        for p in faces(i):
            neighbors=set.union(*(near(j) for j in p))-p
            for k in neighbors:
                assert any(far(k,j) for j in p)
                cnt["exterior_face_pairs"]+=1
        for r in product(range(-4,5),repeat=4):
            for v in directions[1::2]:
                j=link(r,v)
                if i==j or norm(sub(mid2(i),mid2(j)))>36:
                    continue
                assert opp(i)-near(j)-{j}
                cnt["witness_pairs"]+=1
    a=np.arange(7)+1
    for signs in product((-1,1),repeat=7):
        v=np.sort(a*np.array(signs))[::-1]
        assert min(np.cumsum(v))>=min(0,sum(v))
        cnt["partial_sums"]+=1


def mul(x,y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:],
                 x[1:]*y[0]+y[1:]*x[0]+np.cross(x[1:],y[1:])]


def inv(x):
    return x*np.array([1,-1,-1,-1])


def unit(x):
    return x/np.linalg.norm(x)


def quaternion(cnt):
    rng=np.random.default_rng(762)
    for _ in range(256):
        n=unit(rng.normal(size=3))
        v=unit(np.cross(n,rng.normal(size=3)))
        u=np.cross(n,v)
        s=unit(rng.normal(size=3))
        angle=rng.uniform(1.e-8,1./256)
        alpha=asin(sqrt(sin(angle/2)))
        assert alpha<=1./16
        pairs=[]
        for x,y in ((u,v),(v,-u),(-u,-v),(-v,u)):
            a=np.r_[cos(alpha),sin(alpha)*x]
            b=np.r_[cos(alpha),sin(alpha)*y]
            d=mul(mul(b,a),inv(mul(a,b)))
            axis=unit(d[1:])
            rot=unit(np.r_[1+n@axis,np.cross(axis,n)])
            a=mul(mul(rot,a),inv(rot))
            b=mul(mul(rot,b),inv(rot))
            pairs.append((a,b))
            comm=mul(mul(b,a),inv(mul(a,b)))
            assert np.linalg.norm(comm-np.r_[cos(angle),sin(angle)*n])<1.e-12
            cnt["axis_corrections"]+=1
        a,b=min(pairs,key=lambda ab:max(s@g[1:] for g in ab))
        assert max(s@a[1:],s@b[1:])<=4*alpha**2
        U,V=[unit(rng.normal(size=4)) for _ in range(2)]
        def F(x,y):
            return sin(x@y)+(mul(inv(x),y)[2])**2
        def rectangle(x,y):
            u1=mul(x,U)
            v1=mul(inv(y),V)
            return F(u1,v1)-F(u1,V)-F(U,v1)+F(U,V)
        left=F(mul(mul(b,a),U),V)-F(mul(mul(a,b),U),V)
        assert abs(left-rectangle(a,b)+rectangle(b,a))<1.e-12
        cnt["rectangle_differences"]+=1

def projection(cnt):
    rng=np.random.default_rng(1785)
    # Two squares sharing one link, with a nonproduct law.
    n=7
    p=[(0,1,2,3),(0,4,5,6)]
    a=np.arange(1<<n)
    x=2*((a[:,None]>>np.arange(n))&1)-1
    for trial in range(12):
        l=sum(rng.normal(size=16)[sum((x[:,j]>0)*(1<<k) for k,j in enumerate(v))]
              for v in p)
        d=np.exp(l-l.max())
        def J(S):
            mask=sum(1<<i for i in S)
            keys=a[(a&mask)==0]
            m=(((a&~mask)[:,None]==keys)*np.prod(x[:,list(S)],axis=1)[:,None]
               /np.sqrt(d)[:,None])
            m/=np.linalg.norm(m,axis=0)
            return m@m.T
        q=[J([j]) for j in range(n)]
        H=sum(q)
        N=sum(q[i]@q[j] for i in (1,2,3) for j in (4,5,6))*2
        G=sum(J(v) for v in p)
        for v in p:
            f=J(v)
            for j in v:
                assert np.max(abs(q[j]@f-f))<1.e-10
            test=f@H-len(v)*f
            assert np.linalg.norm(test,ord='fro')**2<=3*np.trace(N)+1.e-8
            cnt["four_side_projections"]+=1
        T=1000*(H@H+N)-G
        assert np.linalg.eigvalsh((T+T.T)/2).min()>-1.e-7
        cnt["finite_operator_bounds"]+=1




def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    geometry(cnt)
    quaternion(cnt)
    projection(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite geometry and numerical projection tests only. No continuum mass bound checked."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

