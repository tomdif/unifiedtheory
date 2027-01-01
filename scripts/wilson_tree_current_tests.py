"""Dyadic spatial trees, reversal of oriented readings and telescoping checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from collections import deque
from wilson_curvature_averages import mult,star

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_tree_current_tests.json"

def points(n):
    return list(product(range(n),repeat=3))


def tree(o,n):
    if n==1:
        return
    h=n//2
    for c in points(2):
        yield from tree(tuple(x+h*j for x,j in zip(o,c)),h)
        if max(c)==0:
            continue
        v=tuple(x+h-1+j for x,j in zip(o,c))
        w=list(v)
        w[c.index(1)]-=1
        yield tuple(w),v


def edges(n):
    for x in points(n):
        for j in range(3):
            if x[j]<n-1:
                y=list(x)
                y[j]+=1
                yield x,tuple(y)


def orient(root,E):
    adj={}
    for x,y in E:
        adj.setdefault(x,[]).append(y)
        adj.setdefault(y,[]).append(x)
    dist={root:0}
    q=deque([root])
    order=[]
    while q:
        u=q.popleft()
        for v in adj.get(u,[]):
            if v in dist:
                continue
            order.append((u,v))
            dist[v]=dist[u]+1
            q.append(v)
    return dist,order


def adjoint(x):
    a,b,c,d=x
    return np.array([
        [a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],
        [2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],
        [2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])


def check(n,rng,cnt):
    origin=(0,0,0)
    T=list(tree(origin,n))
    sites=points(n)
    E=list(edges(n))
    assert len(T)==len(sites)-1 and set(T)<=set(E)
    for l in (1,2,4,8,16):
        if l>n:
            continue
        part={}
        for x,y in T:
            key=tuple(a//l for a in x)
            if key==tuple(a//l for a in y):
                part.setdefault(key,[]).append((x,y))
        for key in points(n//l):
            p=tuple(l*j for j in key)
            cut=part.get(key,[])
            assert len(cut)==l**3-1
            d,_=orient(p,cut)
            assert len(d)==l**3
            d2,_=orient(max(d,key=d.get),cut)
            assert max(d2.values())<=7*(l-1)
            cnt["dyadic_boxes"]+=1
    root=sites[int(rng.integers(len(sites)))]
    d,order=orient(root,T)
    assert sorted(d)==sites
    treeedges=set(T)
    ordered=order+[(u,v) for u,v in E if (u,v) not in treeedges]
    assert len(ordered)==len(E)
    known={root}
    for j,(u,v) in enumerate(ordered):
        assert u in known
        if j<len(T):
            assert v not in known
        known.add(v)
    cnt["ordered_slots"]+=len(E)
    unit=lambda z:z/np.linalg.norm(z)
    pts={root:np.array([np.eye(3)]*3)}
    direct=np.zeros((3,3))
    midpoint={v:np.zeros(3) for v in sites}
    for j,(v,w) in enumerate(ordered):
        x,y=unit(rng.normal(size=4)),unit(rng.normal(size=4))
        m=unit(x+y)
        a=np.array([adjoint(g) for g in (x,y,m)])
        f=np.asarray(mult(y,star(x))[1:])
        frev=np.asarray(mult(star(y),x)[1:])
        assert np.max(np.abs(a@frev+f))<2.e-12
        if j<len(T):
            pts[w]=pts[v]@a
            assert np.max(np.abs(pts[w]@frev+pts[v]@f))<2.e-12
        cnt["endpoint_reversal"]+=1
        coeff=rng.normal()
        direct+=coeff*(pts[v]@f)
        midpoint[v]+=coeff*(pts[v][2]@f)
    correction={v:A@A[2].T for v,A in pts.items()}
    assert np.max(np.abs(direct[2]-sum(midpoint.values())))<1.e-9
    for i,j in [(0,0),(1,1),(0,1)]:
        def A(v):
            return (correction[v][i]+correction[v][j])/2
        accum=direct[2].copy()
        l=n
        while l>1:
            h=l//2
            partial={}
            for v in sites:
                child=tuple(h*(x//h) for x in v)
                partial.setdefault(child,np.zeros(3))
                partial[child]+=midpoint[v]
            for child,u in partial.items():
                parent=tuple(l*(x//l) for x in child) if l!=n else root
                accum+=(A(child)-A(parent))@u
                cnt["telescoping_increments"]+=1
            l=h
        assert np.max(np.abs(accum-(direct[i]+direct[j])/2))<2.e-9
        cnt["complete_vector_identities"]+=1


def tests(cnt):
    rng=np.random.default_rng(153552)
    for n,trials in [(2,12),(4,5),(8,3),(16,1)]:
        for _ in range(trials):
            check(n,rng,cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    tests(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

