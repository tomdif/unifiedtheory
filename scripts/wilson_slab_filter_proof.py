"""Finite checks of the cut and window estimates. Does not assume a Wilson gap."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import argparse
import json

from flint import arb, ctx

RECORD = Path(__file__).resolve().parents[1]/'data/wilson_slab_filter_proof.json'


def cond(mass, f, keep):
    sums, weight = {}, {}
    for i, (p,x) in enumerate(zip(mass,f)):
        sums[i&keep] = sums.get(i&keep,0)+p*x
        weight[i&keep] = weight.get(i&keep,0)+p
    means = {i:Q(x,weight[i]) for i,x in sums.items()}
    return [means[i&keep] for i in range(len(f))]


def minus(f,g):
    return [x-y for x,y in zip(f,g)]


def ip(mass,f,g):
    return Q(sum(p*x*y for p,x,y in zip(mass,f,g)),sum(mass))


def minimum(m):
    """Constrained quadratic problem, strictly positive pivots in these instances."""
    k = (len(m)+1)//2
    a = [[m[i+j] for j in range(k)]+[Q(1)] for i in range(k)]
    for i in range(k):
        assert a[i][i]>0
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(k):
            if i!=j:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    z = 1/sum(row[-1] for row in a)
    coef = [z*row[-1] for row in a]
    assert sum(coef)==1
    assert sum(m[i+j]*x*y for i,x in enumerate(coef)
               for j,y in enumerate(coef)) == z
    return z


def trial(d):
    n = 2*d
    allmask = (1<<n)-1
    ev = sum(1<<i for i in range(0,n,2))
    od = allmask^ev
    v = range(1<<n)
    m = d//2
    weights = [prod((6+i%3 if (x>>i)&1 == (x>>((i+1)%n))&1 else 1+i%2)
                    for i in range(n)) for x in v]
    mom = [Q(0)]*(2*m+1)
    tests = failures = 0
    chi = Q(0)
    for a in (-1,1):
        # A noisy mark at block 0 has been disclosed.
        mass = [w*(5+a*(2*(x&1)-1)*2) for x,w in enumerate(weights)]
        q = Q(sum(mass),10*sum(weights))
        f = [Q(3+2*(2*(x&1)-1),6) for x in v]
        p = Q(sum(x*w for x,w in zip(f,mass)),sum(mass))
        f = [x-p for x in f]
        g = cond(mass,f,1<<d)
        factor = q/(p*(1-p))
        chi += factor*ip(mass,g,g)
        cur = f
        for j in range(2*m+1):
            mom[j] += factor*ip(mass,f,cur)
            if j <= m:
                assert cond(mass,cur,1<<d)==g
                tests += 1
            elif j==m+1:
                failures += int(cond(mass,cur,1<<d)!=g)
            cur = cond(mass,cond(mass,cur,od),ev)
        # Test both bounds in the orthogonal parity calculation.
        def energy(b):
            return sum(ip(mass,minus(b,z),minus(b,z)) for i in range(n)
                       for z in [cond(mass,b,allmask^(1<<i))])
        for variant in range(3):
            x = [Q(((i&ev)**(variant+1)+5*variant)%19,19) for i in v]
            y = cond(mass,x,od)
            z = cond(mass,y,ev)
            assert energy(y)<=2*(ip(mass,x,x)-ip(mass,y,y))
            assert energy(z)<=2*(ip(mass,y,y)-ip(mass,z,z))
            assert energy(minus(y,z))==energy(y)+energy(z)
    best = minimum(mom)
    assert failures==2 and 0 < chi <= best <= mom[-1] <= mom[0]
    def floor(y):
        return int(10**18*y)
    return dict(cuts=n,states=len(weights),pairings=tests,beyond_radius=failures,
                chi_floor_e18=floor(chi),best_floor_e18=floor(best),
                monomial_floor_e18=floor(mom[-1]),initial_floor_e18=floor(mom[0]))


def exact_ising():
    count = 0
    for den in range(2,33):
        for num in range(1,den):
            p = Q(num,den)
            c = p/(1+p*p)
            for x,y in product((-1,1),repeat=2):
                wt = [(1+p*x*t)*(1+p*t*y) for t in (-1,1)]
                assert (wt[1]-wt[0])/sum(wt)==c*(x+y)
                count += 1
            assert 2*c<1
            assert (p+1/p)*c==1
    return count


def shapes(prec):
    ctx.prec = prec
    vals = []
    windows = 0
    for k in range(2,129):
        th = arb.pi()/(k+1)
        c = th.cos()
        w = [(j*th).sin() for j in range(1,k+1)]
        norm = arb(k+1)/2
        last = arb(2)
        assert (sum(x*x for x in w)-norm).contains(0)
        for r in range(k):
            u = sum(a*b for a,b in zip(w,w[r:]))/norm
            assert last>u>0
            if r==1:
                assert (u-c).contains(0)
            if r==2:
                assert (u-(2*c*c-1+2*th.sin()**2/(k+1))).contains(0)
            if r>=2:
                assert u<c*c
            last = u
        windows += k
        if k in (3,4,8,16,32,64,128):
            def floor(x):
                return int((x*10**12).floor().unique_fmpz())
            vals.append(dict(k=k,one_floor_e12=floor(1-c),four_floor_e12=floor((1-c)*(1+9*c))))
        if k==64:
            assert 1-c < arb(1169)/10**6 and (1-c)*(1+9*c)<arb(1167)/10**5
    return dict(windows=windows,thresholds=vals)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    o = parser.parse_args()
    sizes = shapes(160)
    assert sizes==shapes(256)
    results = dict(ising=exact_ising(),autocorrelation=sizes,
                   returns=[trial(d) for d in (2,3,4,5)])
    s = json.dumps(results,sort_keys=True,indent=2)+'\n'
    if o.write:
        RECORD.write_text(s)
    assert s==RECORD.read_text()
    print(s,end='')


if __name__=='__main__':
    main()
