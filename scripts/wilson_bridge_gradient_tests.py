#!/usr/bin/env python3
"""Exact bridge and bounded spectral controls on finite rings."""
import argparse
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from wilson_cut_entropy_tests import powers, largest_cov

PATH = Path(__file__).resolve().parents[1]/'data'/'wilson_bridge_gradient_tests.json'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def ring(A, s, lag, f, first, last):
    r = range(len(A))
    K = powers(A,s)
    z = sum(K[s][x][x] for x in r)
    def pair(l):
        return sum(f[x][y]*K[l][x][y]*K[s-l][x][y] for x in r for y in r)
    def probe(a,b):
        return {(x,y,w): F(sum(K[a][y][u]*f[x][u]*K[b][u][w] for u in r),
                            K[a+b][y][w]) for x,y,w in product(r, repeat=3)}
    def reversal(i,j,T,V,Vp,swap):
        def val(B,x,y,w):
            return B[x,w,y] if swap else B[x,y,w]
        drift = energy = mart = correction = asymmetry = F(0)
        for x,o,w in product(r, repeat=3):
            mean = val(Vp,x,o,w)
            c = mean - val(V,x,o,w)
            base = K[i][x][o]*K[T+1][o][w]*K[j][w][x]
            correction += base*c*c
            count = centered = F(0)
            for y in r:
                prob = K[i][x][o]*K[1][o][y]*K[T][y][w]*K[j][w][x]
                other = K[i][x][y]*K[1][y][o]*K[T][o][w]*K[j][w][x]
                jump = val(V,x,y,w)-mean
                g = jump+c
                count += prob
                centered += prob*jump
                drift += prob*g
                energy += prob*g*g
                mart += prob*jump*jump
                asymmetry += F((prob-other)**2,prob+other)
            assert count == base and centered == 0
        assert energy == mart + correction
        assert 2*drift*drift <= energy*asymmetry
        return drift,mart,correction

    anchors = range(first,last+1)
    mi = {i: F(0) for i in anchors}
    mj = {j: F(0) for j in anchors}
    worst = F(0)
    for i,j in product(anchors,repeat=2):
        a,b = lag-i-1,s-lag-j
        T = a+b
        V = probe(a,b)
        l,delta0,g0 = reversal(i,j,T,V,probe(a+1,b),False)
        r1,delta1,g1 = reversal(j,i,T,V,probe(a,b+1),True)
        assert l-r1 == pair(lag)-pair(lag-1)
        mi[j] += delta0
        mj[i] += delta1
        worst=max(worst,g0/z,g1/z)
    assert max(list(mi.values())+list(mj.values())) <= z
    return len(anchors)**2,worst


def test_reversals():
    rng=Random(19422)
    rows=[]
    for n in (2,3,4):
        for s in (64,96):
            data=[]
            for k in (1,4,12):
                A=[[0]*n for _ in range(n)]
                for i in range(n):
                    for j in range(i):
                        A[i][j]=A[j][i]=rng.randint(1,4)
                for i in range(n):
                    A[i][i]=sum(A[i])+rng.randint(1,8)*k*n
                f=[[rng.choice([-1,1]) for _ in range(n)] for _ in range(n)]
                for l in (7*s//32,s//4):
                    data.append(ring(A,s,l,f,5*s//32,3*s//16))
            rows.append(dict(n=n,s=s,cases=len(data),anchor_pairs=sum(a for a,c in data),
                             max_change_squared_e9=int(10**9*max(c for a,c in data))))
    return rows

def balance(x,y,s,u,c):
    # A tensor product of two symmetric two-point transfers, diagonalized
    # by the four Walsh signs. c plays the role of an arbitrary positive
    # multiplier in the ratio. Recenter T exactly instead of finding m.
    r=range(4)
    def pair(t,i):
        return 1 if i else t
    A=[[pair(x,(i^j)&1)*pair(y,(i^j)>>1) for j in r] for i in r]
    K=powers(A,s)
    lam=[(x+1-2*(i&1))*(y+1-2*(i>>1)) for i in r]
    z=sum(v**s for v in lam)
    assert z == sum(K[s][i][i] for i in r)
    p=[F(v**s,z) for v in lam]
    h=s//4
    def avg(W):
        return sum(w*a for w,a in zip(W,p))
    def eig_kernel(W,k,i,j):
        return sum((-1)**bin((i^j)&a).count("1")*W[a]*lam[a]**k for a in r)/4
    ratio=[F(c*v**u,lam[0]**u) for v in lam]
    plus=[a/(1+a) for a in ratio]
    T=[2*a-1 for a in plus]
    S=[v-avg(T) for v in T]
    V=avg([v*v for v in S])
    W=[a*v for a,v in zip(plus,S)]
    Wp=[(1-a)*v for a,v in zip(plus,S)]
    assert avg(W)==V/2 and avg(Wp)==-V/2
    D=F(largest_cov(K,h,s//2,z)[0],z*z)
    common=F(0)
    left=right=F(0)
    for i,j in product(r,repeat=2):
        k=s-h
        a=eig_kernel(W,k,i,j)
        b=eig_kernel(Wp,k+u,i,j)
        assert a*lam[0]**u == b*c and a*b>=0
        q=F(K[h][i][j]*K[k][i][j],z)
        qp=F(K[h-u][i][j]*K[k+u][i][j],z)
        da=abs(a/K[k][i][j]-V/2)
        db=abs(b/K[k+u][i][j]+V/2)
        assert max(da,db)>=V/2
        left+=q*da
        right+=qp*db
        common+=min(q,qp)
    assert left**2<=D*V and right**2<=D*V
    assert 0<common<=1 and common*V/2 <= left+right
    assert common**2*V<=16*D
    return common,common**2*V/(16*D)


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    results=test_reversals()
    cases=[balance(x,y,s,u,c) for (x,y),s,u,c in product(
        [(2,3),(4,11),(7,8),(31,50),(127,13)],(16,32),(2,),(1,3,9))]
    record={'scope':'finite bridge identities and Walsh spectral balance only',
            'reversals':results,
            'balance':{'cases':len(cases),'min_common_e9':int(min(a for a,b in cases)*10**9),
                       'max_final_ratio_e9':int(max(b for a,b in cases)*10**9)}}
    txt=json.dumps(record,indent=2,sort_keys=True)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text()==txt
    print(txt,end='')


if __name__=='__main__':
    main()
