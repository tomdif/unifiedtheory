"""Exact finite checks for opposite collars and the range of ordered updates.

No stochastic estimate or continuum hypothesis is certified by these examples.
"""
import argparse
from itertools import product
from math import isqrt, lcm
from pathlib import Path
import json
from random import Random

RECORD = Path(__file__).resolve().parents[1] / 'data/wilson_joint_heat_gap.json'


def reverse(p):
    n = isqrt(len(p))
    assert n*n == len(p)
    m = [p[n*i+j] * p[n*j+i] for i,j in product(range(n),repeat=2)]
    z2 = sum(t*t for t in m)
    z4 = tr4 = diff = 0
    for i,j,k,h in product(range(n), repeat=4):
        a = p[n*i+j]*p[n*j+k]*p[n*k+h]*p[n*h+i]
        b = p[n*i+h]*p[n*h+k]*p[n*k+j]*p[n*j+i]
        z4 += a*a
        tr4 += m[n*i+j]*m[n*j+k]*m[n*k+h]*m[n*h+i]
        diff += (a-b)**2
    assert 2*(z4-tr4) == diff
    assert 0 < tr4 <= z2*z2
    for s,t in [(range(1,n+1),range(n,0,-1)), ([1]*n,[1]*n),
                (p[:n],p[-n:])]:
        val = sum(s[i]*m[n*i+j]*t[j] for i,j in product(range(n),repeat=2))
        norm = sum(q*q for q in s)*sum(q*q for q in t)
        assert val**4 <= norm**2 * tr4 <= norm**2 * z4
    return (diff>0,z2*z2<z4)


def cycles():
    rng = Random(339)
    out = []
    for n,domain in [(2,product(range(1,7),repeat=4)),
                     (3,product((1,3),repeat=9)),
                     (4,[[rng.randrange(1,12) for _ in range(16)] for _ in range(500)])]:
        stats = [reverse(p) for p in domain]
        out.append(dict(dim=n,count=len(stats),strict=sum(v[0] for v in stats),
                        negative=sum(v[1] for v in stats)))
    assert out[0]['strict']==0 < out[1]['strict']
    assert out[1]['negative']>0
    return out


def distance(i,j,n):
    return min((i-j)%(2*n),(j-i)%(2*n))


def graph():
    rng = Random(341)
    cases = sweeps = 0
    for n in range(4,34):
        for h in range(1,n-1):
            a,b = list(range(h)),list(range(n,n+h))
            s = n-h+1
            da = [min(distance(i,j,n) for j in a) for i in range(2*n)]
            db = [min(distance(i,j,n) for j in b) for i in range(2*n)]
            for r in range(1,min(7,(s+1)//2)):
                order = list(range(2*n))
                rng.shuffle(order)
                order.sort(key=lambda i: min(da[i],db[i]))
                # One fresh bit for each independent sampling seed
                tree = [1<<i for i in range(2*n)]
                for k in range(1,(s-1)//(2*r)+1):
                    for i in order:
                        x = 1 << (k*2*n+i)
                        for j in range(i-r,i+r+1):
                            if j != i:
                                x |= tree[j%(2*n)]
                        tree[i] = x
                    sa = sb = 0
                    for i in a:
                        sa |= tree[i]
                    for i in b:
                        sb |= tree[i]
                    assert (sa & sb) == 0
                    for i in range(2*n):
                        assert not ((sa>>i)&1) or da[i]<=k*r
                        assert not ((sb>>i)&1) or db[i]<=k*r
                    sweeps += 1
                cases += 1
    return dict(cases=cases,sweeps=sweeps)


def chain(q,n,w,cycles):
    """Integers proportional to the entire density, never rounded."""
    m = 2*n
    vals = list(product(range(q),repeat=m))
    def weight(x,omit):
        t = 1
        for i in range(m):
            if i not in omit:
                t *= w[x[i]][x[(i+1)%m]]
        return t
    a = n//2
    cuts = {a,a+n}
    true = [weight(x,set()) for x in vals]
    dist = [weight(x,cuts) for x in vals]
    def split(d):
        z = sum(d)
        pair = [[0]*q for _ in range(q)]
        for x,t in zip(vals,d):
            pair[x[0]][x[n]] += t
        return all(z*pair[i][j]==sum(pair[i])*sum(row[j] for row in pair)
                   for i,j in product(range(q), repeat=2))
    assert split(dist)
    assert not split(true)
    order = sorted(range(m),key=lambda i:min(distance(0,i,n),distance(n,i,n)))
    maxden = lcm(*(sum(w[i][j]*w[j][k] for j in range(q))
                   for i,k in product(range(q),repeat=2)))
    def update(d,i):
        step = q**(m-i-1)
        prev = sum(d)
        for t,x in enumerate(vals):
            if x[i]:
                continue
            ix = range(t,t+q*step,step)
            s = sum(d[k] for k in ix)
            tab = [w[x[i-1]][j]*w[j][x[(i+1)%m]] for j in range(q)]
            den = sum(tab)
            assert maxden % den == 0
            for k,v in zip(ix,tab):
                d[k] = s*v*(maxden//den)
        assert sum(d)==prev*maxden
    def chi(d):
        # sum d^2/mu when d has been normalized
        z = sum(d)
        num = sum(t*t*(lcd//r) for t,r in zip(d,true))*sum(true)
        den = z*z*lcd
        return num,den
    lcd = lcm(*true)
    last = chi(dist)
    defect = []
    for _ in range(cycles):
        for i in order:
            update(dist,i)
            nextval = chi(dist)
            assert nextval[0]*last[1] <= last[0]*nextval[1]
            last = nextval
        assert split(dist)
        # Check Z2^2/Z4 <= (sum d^2/mu)^2 directly.
        v = w
        for _ in range(1,m):
            v = [[sum(v[i][k]*w[k][j] for k in range(q))
                   for j in range(q)] for i in range(q)]
        assert sum(v[i][i] for i in range(q)) == sum(true)
        z4 = sum(v[i][j]*v[j][i] for i,j in product(range(q),repeat=2))
        num,den = last
        assert sum(true)**2 * den**2 <= z4*num**2
        defect.append((num-den)*10**15//den)
    wrong = [weight(x,cuts) for x in vals]
    for i in range(m):
        update(wrong,i)
    assert not split(wrong)
    return dict(states=len(vals),alphabet=q,period=m,independent_sweeps=cycles,
                coupled_in_natural_order=True,chi_square_floor_e15=defect)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    data = dict(cycles=cycles(), dependencies=graph(), exact=[
        chain(2,5,[[4,1],[2,5]],2),
        chain(3,4,[[5,1,2],[4,5,1],[1,2,3]],1)])
    s = json.dumps(data,sort_keys=True,indent=2)+'\n'
    if args.write:
        RECORD.write_text(s)
    assert s==RECORD.read_text()
    print(s,end='')


if __name__=='__main__':
    main()
