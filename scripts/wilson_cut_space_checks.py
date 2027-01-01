#!/usr/bin/env python3
"""Exact finite counterparts of the three-cut cancellation and partition argument."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random

OUT=Path(__file__).resolve().parents[1]/'data/wilson_cut_space_checks.json'
if not __debug__:
    raise RuntimeError('Assertions required.')


def mm(a,b):
    columns=list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in columns] for row in a]


def cut_laws():
    rng=random.Random(20261227)
    cells=diags=circles=0
    uneven=0
    for n in (2,3,4,5):
        for i in range(5):
            u=[[1+rng.randrange(6) for _ in range(n)] for __ in range(n)]
            if i==0:
                u[1]=list(u[0])  # actual null vectors
            elif i==1:
                # Two sectors with exactly zero cross-kernel.
                u=[[int((j==0)==(k==0))*(1+v) for k,v in enumerate(row)]
                   for j,row in enumerate(u)]
            Q=mm(u,list(zip(*u)))
            K=[[[int(a==b) for a in range(n)] for b in range(n)]]
            for _ in range(16):
                K.append(mm(K[-1],Q))
            for s in [6,8,12,16]:
                H=s//2
                d=[row[j] for j,row in enumerate(K[s])]
                z=sum(d)
                uneven+=int(len(set(d))>1)
                for j in range(n):
                    assert sum(x*x for x in K[H][j])==d[j]
                    diags+=1
                for a in range(1,H):
                    b=H-a
                    assert mm(K[a],K[b])==K[H]
                    total=0
                    for x,y in product(range(n),repeat=2):
                        left=right=0
                        for k in range(n):
                            # Integral against the true thermal marginal d[k]/z.
                            numerator=z*z*K[a][x][k]*K[b][k][y]*K[H][y][x]
                            left+=F(numerator,d[x]*d[k]*d[y])*F(d[k],z)
                            total+=K[a][x][k]*K[b][k][y]*K[H][y][x]
                            cells+=1
                        right=F(z*K[H][x][y]**2,d[x]*d[y])
                        assert left==right
                        den=K[s-a][x][y]
                        w=F(z*K[a][x][y]*den,d[x]*d[y])
                        if den:
                            assert w*d[x]*d[y]/(z*den)==K[a][x][y]
                        else:
                            assert not w
                    assert total==z
                    circles+=1
    assert uneven>0
    return dict(circles=circles,triples=cells,rows=diags,unequal=uneven)


def cone():
    # Nonnegative blocks A <= T and B <= U. If U has no empty rows,
    # A U = T U in this order suffices even without injectivity.
    mats=[(v[:2],v[2:]) for v in product([0,1],repeat=4)]
    invalid=valid=ordered=0
    for u,t in product(mats,repeat=2):
        for a in mats:
            if any(x>y for r,s in zip(a,t) for x,y in zip(r,s)):
                continue
            for b in mats:
                if any(x>y for r,s in zip(b,u) for x,y in zip(r,s)):
                    continue
                ab,tu,au=mm(a,b),mm(t,u),mm(a,u)
                ordered+=1
                for r,s,v in zip(ab,au,tu):
                    assert all(x<=y<=z for x,y,z in zip(r,s,v))
                if ab==tu:
                    if all(any(row) for row in u):
                        assert a==t
                        valid+=1
                    elif a!=t:
                        invalid+=1
    assert invalid
    return dict(ordered=ordered,identified=valid,loss_if_zero_rows=invalid)


def rectangle():
    # Compress two 3x3 densities on different two-cell partitions.
    signs=list(product([-1,1],repeat=3))
    rng=random.Random(194801)
    n=0
    for it in range(100):
        def prepare():
            a=[rng.randrange(6)+1 for _ in range(9)]
            return [F(9*x,sum(a)) for x in a]
        def block(m,q):
            ids=[(int(i==q),int(j==q)) for i,j in product(range(3),repeat=2)]
            return [sum(x for x,r in zip(m,ids) if r==p)/ids.count(p) for p in ids]
        a,b=prepare(),prepare()
        def dist(p,r):
            return sum(abs(x-y) for x,y in zip(p,r))/9
        for i,j in product(range(3),repeat=2):
            p,q=block(a,i),block(b,j)
            err=max(dist(a,p),dist(b,q))
            c=max(sum((x-y)*s[k//3]*t[k%3] for k,(x,y) in enumerate(zip(a,b)))/9
                  for s,t in product(signs,repeat=2))
            assert dist(a,b)<=4*err+2**4*c
            n+=1
    return dict(partitions=n,sign_products=n*len(signs)**2)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    x=dict(cuts=cut_laws(),ordered=cone(),rectangles=rectangle())
    body=json.dumps(x,sort_keys=True,indent=2)+'\n'
    if opt.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
