#!/usr/bin/env python3
"""Exact finite controls for the diagonal and Hankel rank calculations."""
from argparse import ArgumentParser
from pathlib import Path
from math import lcm
from itertools import combinations
from flint import fmpq as Q, fmpq_mat as Mat, fmpz_mat, fmpz_poly
import json

REC=Path(__file__).resolve().parents[1]/'data/wilson_prediction_rank.json'
if not __debug__:
    raise RuntimeError('Run without -O.')


def prod(values):
    y=Q(1)
    for v in values:
        y*=v
    return y


def test_cauchy():
    checks=0
    for size in range(2,9):
        xx=[Q(i,size+2) for i in range(size)]
        ww=[Q(i+1,size*(size+1)//2) for i in range(size)]
        a=Mat([[1/(1-x*y) for y in xx] for x in xx])
        b=Mat([[ww[j]*a[i,j] for j in range(size)] for i in range(size)])
        co=b.charpoly()
        for k in range(1,size+1):
            c=Q(0)
            for ix in combinations(range(size),k):
                sub=Mat([[a[i,j] for j in ix] for i in ix])
                det=prod(((xx[i]-xx[j])/(1-xx[i]*xx[j]))**2
                         for i,j in combinations(ix,2))
                det*=prod(1/(1-xx[i]**2) for i in ix)
                assert det==sub.det()
                c+=det*prod(ww[i] for i in ix)
                checks+=1
            assert c==(-1)**k*co[size-k]
    return checks


def test_box():
    checks=0
    # Finite reversible kernels with a common uniform law. Each nonstationary
    # direction has its own orthogonal eigenvectors and positive eigenvalues.
    for m in range(3,12):
        cols=[]
        for j in range(1,m):
            v=[int(i<j)-j*int(i==j) for i in range(m)]
            cols.append([Q(x) for x in v])
        cols.append([Q(1)]*m)
        for k in range(4):
            order=[v[k:]+v[:k] for v in cols]
            dot=lambda x,y:sum(a*b for a,b in zip(x,y))
            for i,j in combinations(range(m),2):
                assert dot(order[i],order[j])==0
            xx=[Q(2*i+1,4*m*m) for i in range(m-1)]+[Q(1)]
            weights=[1/(m*dot(v,v)) for v in order]
            def diag(j,a):
                return sum(v[a]**2*w*x**j for v,w,x in zip(order,weights,xx))
            def pairing(j,f):
                return sum(dot(v,f)**2*w*x**j for v,w,x in zip(order,weights,xx))
            assert pairing(3,[Q(1)]*m)==1
            # Parseval and Cauchy-Schwarz for any positive probability q.
            q=[Q(2*a+1,m*m) for a in range(m)]
            for j in range(2,7):
                d=[diag(j,a)-2*diag(j+1,a)+diag(j+2,a) for a in range(m)]
                trace=sum(p/l for p,l in zip(d,q))
                assert trace==sum(dot([x/y for x,y in zip(v,q)],v)*w*z**j*(1-z)**2
                                 for v,w,z in zip(order,weights,xx))
                for t in range(5):
                    f=[Q(((t+3)*a*a+1)%11-5,5) for a in range(m)]
                    lhs=pairing(j,f)-2*pairing(j+1,f)+pairing(j+2,f)
                    assert 0<=lhs<=trace*dot([u**2 for u in f],q)
                    checks+=1
    return checks


def bracket(rows,ranks):
    # If every root is real, the number of strictly positive ones is
    # the variation in the nonzero coefficient signs, by Descartes on
    # both half axes. Count roots of det((t+L/2^k)I-LH).
    n=len(rows)
    L=lcm(*(int(x.q) for row in rows for x in row))
    mat=fmpz_mat([[int(x*L) for x in row] for row in rows])
    assert mat.transpose()==mat
    cp=mat.charpoly()
    assert cp[n]==1 and cp[0]!=0
    cache={}
    def above(k):
        if k not in cache:
            den,num=2**max(0,k),L*2**max(0,-k)
            # den^n P((t+num)/den); all coefficients integral.
            scaled=fmpz_poly([cp[j]*den**(n-j) for j in range(n+1)])
            shifted=scaled(fmpz_poly([num,1]))
            sg=[int(c>0) for c in shifted.coeffs() if c]
            cache[k]=sum(x!=y for x,y in zip(sg,sg[1:]))
        return cache[k]
    ret=[]
    for r in ranks:
        lo,hi=-4,8*r+16
        while above(hi)<r:
            hi*=2
            assert hi<=2048
        assert above(lo)<r
        while hi-lo>1:
            mid=(hi+lo)//2
            if above(mid)>=r:
                hi=mid
            else:
                lo=mid
        assert above(hi)>=r>above(lo)
        # 2^(-hi) < eigenvalue <= 2^(-lo)
        ret.append([r,lo,hi])
    return ret


def test_hankel():
    d={}
    for n in (16,32,64):
        a=[Q(1,4**j*(j+1)) for j in range(2*n)]
        b=[Q(1,(j+1)**2) for j in range(2*n)]
        c=[u+v/Q(10**30) for u,v in zip(a,b)]
        for z in (Q(1),Q(1,2)):
            for k,s in [('quarter',a),('massless',b),('mixed',c)]:
                rows=[[z**(i+j)*(s[i+j]-s[i+j+1]) for i in range(n)] for j in range(n)]
                key=f'{k}_N{n}_d{int(1/z)}'
                d[key]=bracket(rows,[1,2,4,8,12,16])
                print(key,[w[1] for w in d[key]],flush=True)
    return d


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    x,y=test_cauchy(),test_box()
    print('determinants and directional tests',x,y,flush=True)
    checks=dict(determinants=x,box=y,brackets=test_hankel())
    body=json.dumps(checks,sort_keys=True,indent=2)+'\n'
    if args.write:
        REC.write_text(body)
    assert body==REC.read_text()


if __name__=='__main__':
    main()
