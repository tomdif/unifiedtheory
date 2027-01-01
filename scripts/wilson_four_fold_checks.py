"""Rational fourfold products and comparison calendars."""
import argparse
from collections import Counter
import json
from pathlib import Path
from random import Random
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_four_fold_checks.json"


def conv(x,y):
    n=len(x)
    return [sum(x[i]*y[(k-i)%n] for i in range(n))/Q(n) for k in range(n)]


def bound(cnt):
    rng=Random(1003)
    for n in range(1,15):
        for _ in range(27):
            w=[[Q(0) if rng.randrange(3)==0 else Q(rng.randint(0,4),4)
                for _ in range(n)] for i in range(3)]
            w=[[(v[i]+v[-i])/2 for i in range(n)] for v in w]
            w[0][0]+=Q(1,8)
            w[1][n//2]+=Q(1,8)
            w[1][-(n//2)]+=Q(1,8)
            r,s=Q(rng.randint(1,7),9),Q(rng.randint(8,18),9)
            vals=[r,s,Q(0)]
            # Nodes r^4 and s^4 would suffice if there were no mixed mass.
            moments=[]
            for i in range(5):
                f=[sum(x**i*y for x,y in zip(vals,t)) for t in zip(*w)]
                c=conv(f,f)
                moments.append(conv(c,c)[0])
            mix=conv(w[0],w[1])
            mixed=conv(mix,mix)[0]
            lower=(sum(w[0])*sum(w[1])/Q(n*n))**2
            assert mixed>=lower>0
            a,b=r**4,s**4
            C=[a*a*b*b,-2*(a+b)*a*b,(a+b)**2+2*a*b,-2*(a+b),1]
            assert sum(x*y for x,y in zip(C,moments))>=6*mixed*((r*r*s*s-a)*(r*r*s*s-b))**2>0
            cnt["exact_fourfold_products"]+=1
            if n>=2 and n%2==0:
                # A single atom on an order-two coset kills odd products.
                g=[Q(int(i==n//2)*n) for i in range(n)]
                assert conv(conv(g,g),g)[0]==0
                assert conv(conv(g,g),conv(g,g))[0]==n
                cnt["even_odd_controls"]+=1


def calendar(cnt):
    for k in [18,20,32,64]:
        q=2**k
        for d in [12,20,32,52]:
            delta=Q(1,q**d)
            B=2**((d//2+5)*k)
            t1=q**5/delta
            t2=q*B/delta
            for P in [1,q*q,q**4]:
                w0=min(Q(1,16),delta*B/(64*P))
                assert t1*P/(2*B)<=Q(q*B,q**2)
                assert (1-4*w0)*100*delta-2*w0*P/B>=40*delta
                assert 2*B<=t1<=t2
                assert q**5<=delta*t1<=delta*t2==q*B
                assert 100*delta<=Q(1,B)
                for rho in [Q(1,3),Q(1,2),Q(7,8)]:
                    R=9600*delta*B/(1-rho**2)
                    assert (1-rho**2)*R/(48*(B+B))==100*delta
                    assert 200*delta*B/(B+B)==100*delta
                    assert R<=Q(1,2)
                    cnt["exact_time_and_gap_tests"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    bound(cnt)
    calendar(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

