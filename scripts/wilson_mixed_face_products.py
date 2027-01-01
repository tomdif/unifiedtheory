"""Finite checks for WILSON_MIXED_FACE_PRODUCTS.

The S3 calculation is a toy instance of the operator estimate, with
single-site directions to include spatial and crossing faces very cheaply.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from pathlib import Path
import json
import argparse

if not __debug__:
    raise RuntimeError("Enable assertions")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_mixed_face_products.json"


def finite_toy(n):
    # Gauge fix n-1 of the n edges in direction 0 to e. The last is holonomy.
    G=list(permutations(range(3)))
    assert G[0]==(0,1,2)
    mul=[[G.index(tuple(g[h[k]] for k in range(3))) for h in G] for g in G]
    inv=[v.index(0) for v in mul]
    cl=[{3:0,1:1,0:2}[sum(i==v for i,v in enumerate(g))] for g in G]
    trans=[k for k in range(6) if cl[k]==1]
    def face(u,v,w,z):
        return cl[mul[mul[mul[u][v]][inv[w]]][inv[z]]]
    # Twice the ordinary weight, twice the translate, twice normalized deletion.
    rows=[[94,8,4],[8,34,8],[21,21,21]]
    for k in range(6):
        assert sum(rows[0][cl[mul[t][k]]] for t in trans)==3*rows[1][cl[k]]
    for dim,chi in [(1,(1,1,1)),(1,(1,-1,1)),(2,(2,0,-1))]:
        a,b,c=[F(sum(v[x]*chi[x] for x in cl),6*dim) for v in rows]
        assert a>0 and abs(b)<=a and 0<=c<=a
    labels=list(product(range(6),repeat=2))
    s=[face(u,v,u,v) for u,v in labels]
    twice=[[[face(h,i,h,j) for j in range(6)] for i in range(6)] for h in range(6)]
    def strip(h,i,j):
        x,y=labels[i]
        z,w=labels[j]
        return s[i]+3*twice[h][z][x]+9*twice[h][w][y]
    strip_codes=[[[strip(h,i,j) for j in range(36)] for i in range(36)] for h in range(6)]
    hist=[0]*27**n
    for a in product(range(36),repeat=n):
        code=0
        for i,j in zip(a,a[1:]):
            code=27*code + strip_codes[0][i][j]
        for h in range(6):
            hist[27*code+strip_codes[h][a[-1]][a[0]]]+=1
    assert sum(hist)==6**(2*n+1)
    # Three choices independently on each plaquette. Apply the table by axes.
    for j in range(3*n):
        t=3**j
        for base in range(0,len(hist),3*t):
            for l in range(base,base+t):
                p,q,r=hist[l],hist[l+t],hist[l+2*t]
                for k,(a,b,c) in enumerate(rows):
                    hist[l+k*t]=a*p+b*q+c*r
    assert hist[0]>max(hist[1:]) and min(hist)>0
    ratio=max(F(x,hist[0]) for x in hist[1:])
    return dict(lattice=[n,1,1],assignments=6**(2*n+1),
                patterns=len(hist),ordinary=hist[0],max_nonempty=str(ratio))


def verify():
    data=[]
    for b,k,animal in [("5.014",15,False),("6.2",15,True),
                        ("6.5",49,False),("7.61",49,True),("8",1,False)]:
        a=k*F(k,k-1)**(k-1) if animal else k
        h=sum(F(b)**(2*j)/factorial(2*j+1) for j in range(13))
        assert a<h and (b!="8" or h*5368>10**6)
        data.append(dict(b=b,k=k,animal=animal,lower_shc=str(h),
                         factor_times_count_ceil_ppb=-((-10**9*a)//h)))
    return dict(table=data,nonabelian=[finite_toy(n) for n in (2,3)])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    arg=ap.parse_args()
    res=verify()
    j=json.dumps(res,sort_keys=True,indent=2)+"\n"
    if arg.write:
        OUT.write_text(j)
    else:
        assert OUT.read_text()==j
    print("Five rational checks",[(m["lattice"],m["patterns"]) for m in res["nonabelian"]])

