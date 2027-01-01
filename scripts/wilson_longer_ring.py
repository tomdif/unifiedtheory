#!/usr/bin/env python3
"""Entropy and root distance regression for a one-step bridge reversal."""
import argparse
import json
from collections import Counter
from itertools import product
from pathlib import Path
from flint import arb,ctx
from wilson_cut_entropy_tests import powers

OUT = Path(__file__).resolve().parents[1]/'data'/'wilson_longer_ring.json'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def circulant(row):
    # Strict diagonal dominance and a common integer Perron row sum.
    n=len(row)
    assert min(row)>0 and row[0]>sum(row[1:])
    assert row[1:]==row[:0:-1]
    return [[row[(i-j)%n] for j in range(n)] for i in range(n)]


def sq(v):
    return v*v


def trial(A,s,i,j):
    n=len(A)
    r=range(n)
    T=s-i-j-1
    K=powers(A,s+2)
    lam=sum(A[0])
    z=sum(K[s][k][k] for k in r)
    z2=sum(K[s+2][k][k] for k in r)
    assert z2<z*lam**2
    # Compare coefficients of each log(integer), with common denominator z.
    logs=Counter()
    other=Counter()
    formula=Counter()
    alpha=rev=beta=mid=0
    h_ar=h_ab=h_rb=h_rm=h_mn=arb(0)
    tri=arb(0)
    for x,o,y,w in product(r,repeat=4):
        base=K[1][o][y]*K[j][w][x]
        u,v=K[i][x][o],K[T][y][w]
        U,V=K[i+1][x][y],K[T+1][o][w]
        a,b=K[i][x][y],K[T][o][w]
        p=u*base*v
        q=a*base*b
        t=U*base*b
        d=U*base*V
        alpha+=p
        rev+=q
        mid+=t
        beta+=d
        for log in (logs,other):
            log[u]+=p
            log[v]+=p
        logs[U]-=p
        logs[V]-=p
        other[a]-=p
        other[b]-=p
        P=(arb(p)/z).sqrt()
        R=(arb(q)/z).sqrt()
        B=(arb(d)/z2).sqrt()
        M=(arb(t)/z).sqrt()
        N=(arb(d)/z).sqrt()
        h_ar+=sq(P-R)
        h_ab+=sq(P-B)
        h_rb+=sq(R-B)
        h_rm+=sq(R-M)
        h_mn+=sq(M-N)
        tri+=arb((p-q)**2)/(z*(p+q))
    assert alpha==rev==z and beta==z2 and mid==sum(K[s+1][k][k] for k in r)
    logs[z2]+=z
    logs[z]-=z
    for lag,sign in [(i,1),(T,1),(i+1,-1),(T+1,-1)]:
        for x,y in product(r,repeat=2):
            formula[K[lag][x][y]]+=sign*K[lag][x][y]*K[s-lag][x][y]
        formula[lam]-=sign*lag*z
    # formula currently denotes the sum of two arc decrements in Perron units.
    incorrect=formula.copy()
    formula[z2]+=z
    formula[z]-=z
    formula[lam]-=2*z
    assert all(logs[u]==formula[u] for u in set(logs)|set(formula))
    def read(log):
        return sum(arb(c)*arb(a).log() for a,c in log.items() if c)/z
    def marginal(k,m):
        v=arb(0)
        for x,y in product(r,repeat=2):
            v+=K[m][x][y]*sq(arb(K[k+1][x][y]).sqrt()-arb(K[k][x][y]).sqrt())
        return v/z
    for a,b in [(h_rm,marginal(i,s-i)),(h_mn,marginal(T,s+1-T))]:
        assert (a-b).contains(0)
    d=read(logs)
    orig=read(other)
    old=read(incorrect)
    assert (old+(arb(z2)/(z*lam**2)).log()-d).contains(0)
    assert tri<2*h_ar and h_ab<d
    assert h_rb.sqrt()<2*(h_rm.sqrt()+h_mn.sqrt())
    assert h_ar.sqrt()<d.sqrt()+h_rb.sqrt()
    def floor(x):
        v=(x*10**12).floor()
        assert v.is_exact()
        return int(v.unique_fmpz())
    return dict(n=n,s=s,i=i,j=j,kl_reversed_e12=floor(orig),
                old_expression_e12=floor(old),kl_longer_e12=floor(d),
                root_squared_e12=floor(h_ar),error_e12=floor(h_rb),
                old_error_e12=floor(abs(orig-old)))


def regression(prec):
    ctx.prec=prec
    rows=[]
    for s in (32,64,96,128):
        for a in [[s,1],[s//2,1,1],[s,2,1,2],[3*s,1,3,3,1]]:
            for i,j in product((5*s//32,3*s//16),repeat=2):
                rows.append(trial(circulant(a),s,i,j))
    assert all(a['old_error_e12']>0 for a in rows)
    assert 40*32<32*64
    return rows


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    rows=regression(160)
    assert rows==regression(256)
    data={'scope':'finite reversal entropy correction and two kernel changes only',
          'precisions':[160,256],'cases':len(rows),'rows':rows}
    txt=json.dumps(data,indent=2,sort_keys=True)+'\n'
    if args.write:
        OUT.write_text(txt)
    assert OUT.read_text()==txt
    print(len(rows),rows[0])
    print('Largest discrepancy, units of 1e-12',max(a['old_error_e12'] for a in rows))


if __name__=='__main__':
    main()
