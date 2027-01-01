#!/usr/bin/env python3
"""Exact multiplier certificates for four-dimensional box updates."""
from flint import fmpq as Q, fmpq_mat as Matrix
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
from pathlib import Path
from math import prod
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_cube_threshold_checks.json"

# First halves of reflection-symmetric product factors. Fixed integers.
P={"6":[618,903,1000],
   "8":[515,806,945,1000],
   "10":[441,723,881,964,1000],
   "12":[385,652,819,919,975,1000],
   "16":[309,545,711,825,903,954,985,1000],
   "20":[257,466,624,742,829,893,939,971,991,1000],
   "24":[220,407,555,670,761,832,886,927,958,980,993,1000],
   "32":[172,325,453,560,649,723,785,835,877,911,939,960,977,989,996,1000],
   "48":[119,231,330,418,496,565,626,680,727,769,806,839,867,892,914,933,949,962,973,982,990,995,998,1000],
   "64":[91,179,259,332,399,461,516,567,614,656,695,730,762,791,817,841,862,882,900,915,930,942,953,963,972,979,985,990,994,997,999,1000]}
UP={6:871,8:608,10:443,12:336,16:211,20:145,24:105,32:63,48:30,64:17}
# Last two rows of the list of frequency cosines. Each is interpolated
# between the four -2s and four -4s, in units of 1/6.
INDEX={6:2,8:2,10:2,12:3,16:3,20:4,24:4,32:5,48:6,64:7}


def phase(j):
    return tuple(sorted(-2-(j>=i+1)-(j>=5+i) for i in range(4)))


def masks(n):
    j=INDEX[n]
    return [(-6,-6,3,3),(-6,-6,4,4),phase(j),phase(j+1)]


@lru_cache(None)
def T(h,k):
    assert k>=0 and abs(h)<=6
    if k<2:
        return Q(1) if not k else Q(h,6)
    return 2*Q(h,6)*T(h,k-1)-T(h,k-2)


@lru_cache(None)
def orbit(d,g):
    perm=set(permutations(g))
    return sum(prod(T(u,k) for u,k in zip(v,d)) for v in perm)/len(perm)


def data(n):
    h=P[str(n)]
    w=h+h[::-1]
    assert len(w)==n and all(i>0 for i in w)
    D=sum(i*i for i in w)
    a=[Q(sum(u*v for u,v in zip(w,w[j:])),D) for j in range(n)]+[Q(0)]
    assert a[0]==1 and all(x>y for x,y in zip(a,a[1:]))
    F=masks(n)
    def A(d):
        return prod(a[i] for i in d)
    near=[(0,)*(4-i)+(1,)*i for i in range(1,5)]
    pin=near+[(0,0,0,2)]
    #   A(d)+sum c(g) orbit(d,g)=alpha
    M=Matrix([[Q(1)]+[-orbit(d,g) for g in F] for d in pin])
    assert M.det()
    x=M.solve(Matrix([[A(d)] for d in pin]))
    alpha=x[0,0]
    c=[x[i+1,0] for i in range(4)]
    beta=1+sum(c)-alpha
    assert min(c)>0 and alpha>0 and 0<beta<1
    def R(d):
        return sum(u*orbit(d,g) for u,g in zip(c,F))
    assert 1+R((0,)*4)==alpha+beta
    # With one index >=6, A<=a[6] < 1-beta and R<=sum c.
    assert a[6]<1-beta
    gaps=[]
    for d in combinations_with_replacement(range(6),4):
        if d[-1]==0:
            continue
        gap=alpha-R(d)-A(d)
        if d in pin:
            assert gap==0
        else:
            assert gap>0
            gaps.append(gap)
    B0=Q(sum(w)**2,n*D)**4
    crit=beta/B0
    assert Q(UP[n]-1,1000)<crit<Q(UP[n],1000)
    if n==32:
        assert Q(62415,10**6)<crit<Q(62416,10**6)
    def Bs(x):
        num=sum(Q(v)*x**(-i) for i,v in enumerate(w))
        den=sum(x**(-2*i) for i in range(n))
        return Q(sum(w)**2,n*D)**3*num*num/(D*den)
    assert Bs(Q(1))==B0
    def threshold(x):
        return (beta+54*alpha*((x+1/x)/2-1))/Bs(x)
    x=Q(1001,1000)
    cut=threshold(x)
    if n==32:
        assert Q(62462,10**6)<cut<Q(62463,10**6)<Q(1,16)
    examples={6:(21,20,99,100),8:(21,20,7,10),10:(103,100,1,2),
              12:(103,100,2,5),16:(51,50,1,4),20:(51,50,1,5),
              24:(101,100,1,8),32:(1001,1000,1,16),48:(101,100,1,24),
              64:(101,100,1,40)}
    l,b,u,v=examples[n]
    t=Q(l,b)
    assert threshold(t)<Q(u,v),(n,float(threshold(t)))
    return dict(rates=w,cosines=[list(t) for t in F],
                coefficients=list(map(str,c)),alpha=str(alpha),beta=str(beta),
                critical=str(crit),tail_margin=str(1-beta-a[6]),
                min_margin=str(min(gaps)),above=str(Q(UP[n],1000)),
                example=[str(t),str(Q(u,v))],tilted=str(threshold(t)))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    res={}
    for n in sorted(map(int,P)):
        row=data(n)
        res[n]=row
        print(n, 'critical x1e6',(Q(row['critical'])*10**6).floor(),
              'example',row['example'], 'tilted x1e6',(Q(row['tilted'])*10**6).floor())
    body=json.dumps({str(i):v for i,v in res.items()},sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body


if __name__=='__main__':
    main()
