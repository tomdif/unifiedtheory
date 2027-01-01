"""Sign checks on cubical quotient tori, simultaneous in all 64 classes."""
import argparse
from collections import Counter
import json
from pathlib import Path
from itertools import combinations, product
from functools import reduce
from operator import xor


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_magnetic_shift_checks.json"


def pairs(n):
    return list(combinations(range(n),2))


def field(n=4):
    return {(i,j):1<<k for k,(i,j) in enumerate(pairs(n))}


def linear(F,i,j):
    if i==j:
        return 0
    return F[min(i,j),max(i,j)]


def pfaffian(F,x):
    return sum((bin(x&F[0,i]).count("1")%2)*(bin(x&F[j,k]).count("1")%2)
               for i,j,k in [(1,2,3),(2,1,3),(3,1,2)])%2


def reduce_coords(x,L,v):
    q,t=divmod(x[0],L[0])
    return (t,)+tuple((x[i]-q*v[i])%L[i] for i in (1,2,3))


def background(x,i,j,L,v,F):
    # g=-v. Magnetic cuts at L_j-1. All 6 input bits at once.
    if i>j:
        i,j=j,i
    if i:
        return F[i,j] if x[i]+1==L[i] and x[j]+1==L[j] else 0
    if x[0]+1!=L[0]:
        return 0
    ans=F[0,j] if x[j]+1==L[j] else 0
    for k in (1,2,3):
        if k==j or x[k]>=v[k]:
            continue
        # For k<j use f_k h_j, for j<k use the translated h_j.
        if (x[j]-(v[j] if j<k else 0))%L[j]==L[j]-1:
            ans^=linear(F,j,k)
    return ans


def two_presentations(cnt,L,J,i):
    # Change the time axis to i, retaining u. The old w_i is replaced
    # by 2u - sum_{k in J} w_k. Its coefficient on w_i is -1.
    v=tuple(x//2 if j in J else 0 for j,x in enumerate(L))
    def rotate(x):
        y=list(x)
        y[0],y[i]=y[i],y[0]
        return tuple(y)
    R=list(L)
    R[0],R[i]=L[i]//2,2*L[0]
    rv=rotate((L[0],)+v[1:])
    rv=(0,)+rv[1:]
    F=field()
    G={(k,l):reduce(xor,(linear(F,a,b) for a in (J if k==i else [k])
                        for b in (J if l==i else [l])),0) for k,l in pairs(4)}
    for x in range(64):
        assert pfaffian(F,x)==pfaffian(G,x)
        cnt["Pfaffian comparisons"]+=1
    points=list(product(*(range(n) for n in L)))
    ids={x:k for k,x in enumerate(points)}
    nxt={(x,j):reduce_coords([z+(k==j) for k,z in enumerate(x)],L,v)
         for x in points for j in range(4)}
    face={}
    new={}
    perm=rotate(range(4))
    for x in points:
        xr=reduce_coords(rotate(x),R,rv)
        for a,b in pairs(4):
            face[x,a,b]=background(x,a,b,L,v,F)
            new[x,a,b]=background(xr,perm[a],perm[b],R,rv,G)
    for x in points:
        for a,b,c in combinations(range(4),3):
            for f in [face,new]:
                assert (f[x,a,b]^f[nxt[x,c],a,b]^f[x,a,c]^f[nxt[x,b],a,c]
                        ^f[x,b,c]^f[nxt[x,a],b,c])==0
                cnt["closed cube tests"]+=64
    # Independent exact coboundary test. Eliminate link variables with
    # the differences as packed right sides. A zero row must have RHS 0.
    rows={}
    def edge(x,i):
        return 1<<(4*ids[x]+i)
    for x in points:
        for a,b in pairs(4):
            y=edge(x,a)^edge(x,b)^edge(nxt[x,b],a)^edge(nxt[x,a],b)
            val=face[x,a,b]^new[x,a,b]
            while y and y.bit_length() in rows:
                z,u=rows[y.bit_length()]
                y^=z
                val^=u
            if y:
                rows[y.bit_length()]=(y,val)
            else:
                assert not val
    assert len(rows)==3*len(points)-3
    cnt["gauge-equivalent rotated backgrounds"]+=64

def carries(cnt):
    for L in range(2,8):
        for x in range(L):
            for s,d in product([-1,1],range(-L-1,L+2)):
                q,r=divmod(s*x+d,L)
                qp,_=divmod(s*((x+1)%L)+d,L)
                assert (q+qp+(x==L-1))%2==(r==(L-1 if s==1 else 0))
                cnt["reversed or translated edges"]+=1
                for a,b in product([-1,1],range(-L-1,L+2)):
                    assert ((a*(s*x+d)+b)//L-q-(a*r+b)//L)%2==0
                    cnt["carry identities"]+=1
    for m in product([0,1],repeat=3):
        for e in [(0,0,0),m]:
            for a,b in pairs(3):
                assert (m[a]*e[b]+m[b]*e[a])%2==0
                cnt["trivial full periods"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    carries(cnt)
    for shape in [(2,4,4,4),(3,4,6,8),(2,8,8,8)]:
        for k in [1,2,3]:
            for J in combinations(range(1,4),k):
                for i in J:
                    two_presentations(cnt,shape,J,i)
    s=json.dumps({"counts":cnt, "scope":"exact cochain tests in three finite shapes, no Wilson integral bounds"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

