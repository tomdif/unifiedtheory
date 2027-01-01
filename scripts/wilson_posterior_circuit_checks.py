#!/usr/bin/env python3
"""Exact finite models of a conditional pair swap and a layered circuit."""
from collections import defaultdict
from itertools import product,combinations
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from math import prod
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_posterior_circuit_checks.json'
bits=(0,1)
def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs,k)

def tv(a,b):
    return sum(abs(a.get(k,0)-b.get(k,0)) for k in set(a)|set(b))/2


# Two background bits at positions 0 and 2 on a four-cycle.
# Each bond factor is 1 (absent) plus 2 * equal (present).
@lru_cache(None)
def rows():
    states=[]
    for v in product(bits,repeat=2):
        for z in product(bits,repeat=4):
            w=(1+2*(v[0]==z[0]))*(1+(v[1]==z[2]))*(2+v[0]+v[1]+v[0]*v[1])
            available=[i for i in range(4) if z[i]==z[(i+1)%4]]
            for a in subsets(available):
                states.append((v,z,a,w*2**len(a)))
    return states


@lru_cache(None)
def moved(a,b):
    c={0}
    for _ in range(4):
        for i in set(a)|set(b):
            edge={i,(i+1)%4}
            if edge&c:
                c.update(edge)
    return tuple(sorted(c)) if 2 not in c else ()


def swap(x,y):
    v,z,a=x
    u,t,b=y
    c=moved(a,b)
    zz=tuple(t[i] if i in c else z[i] for i in range(4))
    ss=tuple(z[i] if i in c else t[i] for i in range(4))
    aa=tuple(i for i in range(4) if i in (b if i in c else a))
    bb=tuple(i for i in range(4) if i in (a if i in c else b))
    return (v,zz,aa),(u,ss,bb)


def exchange(F,count):
    idx=defaultdict(list)
    mass={}
    weights={row[:3]:row[3] for row in rows()}
    def pins(x):
        v,z,_=x
        return v,tuple(z[i] for i in F)
    for x,w in weights.items():
        v,z,_=x
        k=(v[0],tuple(z[i] for i in F if i!=2))
        idx[k].append(x)
        mass[k]=mass.get(k,0)+w
    orig=defaultdict(Q)
    independent=defaultdict(Q)
    failure=Q(0)
    total=sum(weights.values())
    for k,states in idx.items():
        den=mass[k]*total
        for x in states:
            for y in states:
                p=weights[x]*weights[y]
                (u,w)=swap(x,y)
                assert swap(u,w)==(x,y)
                assert pins(u)==pins(x) and pins(w)==pins(y)
                assert weights[u]*weights[w]==p
                f=Q(p,den)
                orig[pins(x),x[1][0]]+=f
                independent[pins(x),y[1][0]]+=f
                if moved(x[2],y[2]):
                    assert u[1][0]==y[1][0]
                    count['success_pairs']+=1
                else:
                    failure+=f
                    count['failed_pairs']+=1
                count['all_pairs']+=1
    assert sum(orig.values())==sum(independent.values())==1
    cost=tv(orig,independent)
    assert cost<=failure
    return [str(cost),str(failure)]


def law(n):
    d={}
    for z in product(bits,repeat=n):
        d[z]=prod(2+(j%3)*(z[j]==z[j-1]) for j in range(1,n))*(1+2*z[0])
    return {z:Q(w,sum(d.values())) for z,w in d.items()}


def layers(n,rad):
    # First even, then odd.  For this finite stress model explicitly exclude
    # same-color predecessors at every radius.
    p=law(n)
    order=list(range(0,n,2))+list(range(1,n,2))
    seen=[]
    q={z:Q(1) for z in p}
    costs=[]
    for i in order:
        def kernel(F):
            val=defaultdict(Q)
            den=defaultdict(Q)
            for z,a in p.items():
                pin=tuple(z[j] for j in F)
                val[pin,z[i]]+=a
                den[pin]+=a
            return {z:val[tuple(z[j] for j in F),z[i]]/den[tuple(z[j] for j in F)] for z in p}
        prev=kernel(seen)
        approx=kernel([j for j in seen if (i-j)%2 and abs(i-j)<=rad])
        costs.append(sum(p[z]*abs(prev[z]-approx[z]) for z in p))
        q={z:v*approx[z] for z,v in q.items()}
        seen.append(i)
    assert sum(q.values())==1
    assert tv(p,q)<=sum(costs)
    return [str(tv(p,q)),str(sum(costs))]


def geometry(cnt):
    for d in range(4,30):
        for N in range(20*d,24*d):
            k=2*(N//(4*d))
            widths=[N//k+(i<N%k) for i in range(k)]
            assert k%2==0 and sum(widths)==N
            assert min(widths)>=2*d and max(widths)<=4*d
            assert 16*(max(widths)+d+2)+d//10+3<100*d
            cnt['cyclic_partitions']+=1
    cells=list(product(range(4),repeat=4))
    for i,x in enumerate(cells):
        for y in cells[:i]:
            if all((a-b)%2==0 for a,b in zip(x,y)):
                assert max(min((a-b)%4,(b-a)%4) for a,b in zip(x,y))>=2
                cnt['same_color_pairs']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    count=dict.fromkeys(('all_pairs','success_pairs','failed_pairs','cyclic_partitions',
                          'same_color_pairs'),0)
    switches={str(F):exchange(F,count) for F in subsets([1,2,3])}
    chains={str((n,r)):layers(n,r) for n in range(3,10) for r in (0,1,3,5)}
    geometry(count)
    assert any(Q(v[0])>0 for v in switches.values())
    res=dict(count=count,switches=switches,chains=chains)
    body=json.dumps(res,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(count,len(switches),len(chains))
if __name__=='__main__':
    main()
