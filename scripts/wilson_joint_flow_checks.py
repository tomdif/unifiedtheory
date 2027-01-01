"""Exact finite checks of the graded heat flow and the insertion equations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_joint_flow_checks.json"

# Three even variables numbered -1,-2,-3, odd slots numbered from 0.
# A separate coupling parameter is truncated after order three.
ORDER=3
zero=(0,0,0)
one={(0,zero,0):F(1)}


def add(*terms):
    x=Counter()
    for a in terms:
        x.update(a)
    return {k:v for k,v in x.items() if v}


def scale(a,q):
    return {k:v*q for k,v in a.items()} if q else {}


def bits(i):
    return bin(i).count("1")


def slot(i):
    if i>=0:
        return {(0,zero,1<<i):F(1)}
    return {(0,tuple(int(-i-1==j) for j in range(3)),0):F(1)}


def order(a,k=1):
    return {(n+k,x,i):v for (n,x,i),v in a.items() if n+k<=ORDER}


def mul(*terms):
    out=one
    for a in terms:
        if out==one:
            out=a
            continue
        u=Counter()
        for (n,x,i),v in out.items():
            for (m,y,j),w in a.items():
                if n+m>ORDER or i&j:
                    continue
                r=i
                sign=1
                while r:
                    b=r & -r
                    if bits(j&(b-1))%2:
                        sign=-sign
                    r^=b
                u[n+m,tuple(f+g for f,g in zip(x,y)),i|j]+=sign*v*w
        out={k:v for k,v in u.items() if v}
    return out


def der(a,i):
    out={}
    for (n,x,j),v in a.items():
        if i>=0:
            b=1<<i
            if b&j:
                out[n,x,b^j]=v*(-1)**bits(j&(b-1))
        elif x[-i-1]:
            y=list(x)
            y[-i-1]-=1
            out[n,tuple(y),j]=x[-i-1]*v
    return out


def lap(a,G):
    return add(*(scale(der(der(a,i),j),F(t,2)) for (i,j),t in G.items()))


def cross(a,b,G):
    u=[]
    for (i,j),t in G.items():
        v=der(a,i)
        # (-1)^(p_i (|a|+1)) is the parity sign of the result when i is odd.
        if i>=0:
            v={k:(-1)**bits(k[2])*r for k,r in v.items()}
        u.append(scale(mul(v,der(b,j)),t))
    return add(*u)


def heat(a,G):
    out=a
    k=0
    while a:
        k+=1
        a=scale(lap(a,G),F(1,k))
        out=add(out,a)
    return out


def analytic(a,kind):
    # Input a has no order-zero part.
    assert all(k[0]>0 for k in a)
    out={} if kind=="log" else one
    v=one
    r=F(1)
    for k in range(1,ORDER+1):
        v=mul(v,a)
        if kind=="exp":
            r=r/k
        elif kind=="inv":
            r=F((-1)**k)
        elif kind=="log":
            r=F((-1)**(k+1),k)
        else:
            raise ValueError(kind)
        out=add(out,scale(v,r))
    return out


def cov(t,H):
    G={(-1,-1):t}
    for i,j in product(range(len(H)),repeat=2):
        G[i,j+len(H)]=H[i][j]
        G[j+len(H),i]=-H[i][j]
    return G


def evaluate(a):
    return {(n,x,mask):v for (n,x,mask),v in a.items() if not mask and x==zero}


def check(cnt):
    x,c,d,b,e=[slot(i) for i in range(-1,4)]
    H=[[F(2,3),F(1,5)],[F(-1,7),F(3,4)]]
    A=cov(F(2,7),H)
    T=cov(F(1,3),[[F(1,4),F(-2,15)],[F(3,17),F(1,2)]])
    # All parities and both orders of each pair.
    ms=[one,x,c,d,b,e,mul(c,d),mul(b,e),mul(x,b,d),mul(c,e,d),
        mul(x,x,c),mul(x,x,b,e),mul(c,d,b,e),mul(x,x,x)]
    for a,q in product(ms,repeat=2):
        assert lap(mul(a,q),T)==add(mul(lap(a,T),q),mul(a,lap(q,T)),cross(a,q,T))
        cnt["graded_cross_rules"]+=1
    V=add(order(add(mul(x,x,x),mul(b,x,c),scale(mul(e,x,d),-2),mul(b,x,d))),
          order(add(mul(x,x,x,x),mul(b,x,x,c),mul(e,x,x,c)),2))
    density=analytic(scale(V,-1),"exp")
    Z=heat(density,A)
    z=add(Z,scale(one,-1))
    inv=analytic(z,"inv")
    assert mul(inv,Z)==one
    action=scale(analytic(z,"log"),-1)
    dot=scale(mul(lap(Z,T),inv),-1)
    assert dot==add(lap(action,T),scale(cross(action,action,T),F(-1,2)))
    cnt["action_flows"]+=1
    for i in range(-1,4):
        f=der(action,i)
        assert der(dot,i)==add(lap(f,T),scale(cross(f,action,T),-1))
        assert der(dot,i)
        cnt["force_flows"]+=1
    for h in ms[1:]:
        p=heat(mul(h,density),A)
        a=mul(p,inv)
        da=add(mul(lap(p,T),inv),scale(mul(a,lap(Z,T),inv),-1))
        assert da==add(lap(a,T),scale(cross(a,action,T),-1))
        cnt["insertion_flows"]+=1
    W=[[2,1],[-3,1]]
    Vg=order(add(*(scale(mul(slot(2+i),slot(j)),W[i][j])
                   for i,j in product(range(2),repeat=2))))
    Vexp=analytic(scale(Vg,-1),"exp")
    Zg=evaluate(heat(Vexp,A))
    p=[[sum(H[i][k]*W[k][j] for k in range(2)) for j in range(2)]
       for i in range(2)]
    det=add(one,order(scale(one,p[0][0]+p[1][1])),
            order(scale(one,p[0][0]*p[1][1]-p[0][1]*p[1][0]),2))
    assert Zg==det
    cnt["determinants"]+=1
    def free_c(h):
        return {k:v for k,v in heat(mul(h,Vexp),A).items() if k[2]<4}
    adj=[add(c,order(add(scale(c,p[1][1]),scale(d,-p[0][1])))),
         add(d,order(add(scale(c,-p[1][0]),scale(d,p[0][0]))))]
    assert free_c(c)==adj[0] and free_c(d)==adj[1]
    assert mul(free_c(mul(c,d)),det)==mul(*adj)
    cnt["one_and_two_ghost_lifts"]+=3

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact rational exterior algebra through formal order three, finite examples only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

