"""Rational tests for triangle insertion, sevenfold moments and one-closing calendars."""
import argparse
from collections import Counter
import json
from pathlib import Path
from random import Random
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_triangle_insertion_checks.json"


def mean(u):
    return sum(u,Q())/len(u)


def conv(u,v):
    n=len(u)
    return [sum(u[j]*v[(i-j)%n] for j in range(n))/Q(n) for i in range(n)]


def flip(v):
    return [v[-j] for j in range(len(v))]


def rep(u,j):
    if j==1: return u
    if j%2==0:
        v=rep(u,j//2)
        return conv(v,v)
    return conv(u,rep(u,j-1))


def insert(cnt,rng):
    for n in range(1,13):
        for itr in range(30):
            u,v,w,g=[[Q(rng.randint(0,7)) for _ in range(n)] for _ in range(4)]
            H=max(u+w+[Q(1)])
            P=conv(conv(u,v),w)
            left=H**2*mean(v)*conv(P,conv(g,flip(g)))[0]
            right=(mean(g)*P[0])**2
            assert left>=right
            b=[mean([g[x]*u[(x-a)%n]*w[(c-x)%n] for x in range(n)])
               for a,c in product(range(n),repeat=2)]
            weights=[v[(a-c)%n] for a,c in product(range(n),repeat=2)]
            mid=mean(v)*mean([z*z*y for z,y in zip(b,weights)])
            assert left>=mid>=right
            cnt["triangle_insertions"]+=1
            if sum(u)>0:
                f=[(a+c)/(2*mean(u)) for a,c in zip(u,flip(u))]
                for k in [1,2,5,9]:
                    assert max(f)**2*rep(f,2*k+3)[0]>=rep(f,3)[0]**2
                    cnt["odd_extension"]+=1


def profiles(cnt,rng):
    for n in range(2,11):
        for _ in range(14):
            x,y=Q(2,3),Q(5,4)
            u,v=[[Q(rng.randint(0,7),8) for _ in range(n)] for _ in range(2)]
            u[0]=v[0]=Q(1)
            u=[(a+b)/2 for a,b in zip(u,flip(u))]
            v=[(a+b)/2 for a,b in zip(v,flip(v))]
            P=rep(u,3)[0]
            assert P>0
            vals=[]
            for i in range(5):
                f=[a*x**i+b*y**i for a,b in zip(u,v)]
                vals.append(rep(f,7)[0])
            a,b=x**7,x**3*y**4
            c=[a*a*b*b,-2*a*b*(a+b),(a+b)**2+2*a*b,-2*(a+b),1]
            polynomial=sum(r*s for r,s in zip(c,vals))
            m=x**5*y**2
            wt=conv(rep(u,5),rep(v,2))[0]
            low=(P*mean(u)*mean(v))**2/mean(u)
            assert wt>=low>0 and polynomial>=21*wt*(m-a)**2*(m-b)**2>0
            cnt["seven_node_tests"]+=1
            if n%2==0:
                r=[Q(n*int(2*i==n)) for i in range(n)]
                assert rep(r,7)[0]==rep(r,3)[0]==0 and rep(r,4)[0]>0
                cnt["order_two_controls"]+=1


def clocks(cnt):
    for i,d in product([7,15,31,50],[12,18,36,64]):
        q=2**i
        P=q**4
        B=q**(d//2+5)
        delta=Q(1,q**d)
        T1=q**5/delta
        k=q**(d//2+1)+1
        T2=T1*k
        assert 2*B<=T1<T2 and k%2==1 and (3*k-3)%2==0
        assert q*B<=delta*T2<=2*q*B
        assert T1*P/(2*B)*q*q<=q*B
        w=min(Q(1,16),delta*B/(10**13*P))
        assert 3*T1*2*w*P/B<=delta*T1/10**11
        cnt["two_clock_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=Random(833)
    insert(cnt,rng)
    profiles(cnt,rng)
    clocks(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact finite abelian groups and scalar comparisons only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

