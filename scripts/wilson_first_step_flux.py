#!/usr/bin/env python3
"""Exact Laurent coefficients of the mixed plane-wave test in WILSON_FIRST_STEP_FLUX.md.
Only diagnostics after 'symbols' use floating point. Cch and Cn here are
[p^2] K_uv, where p is in *fine* units. No magnetic unit cell or flux fit.
"""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
from collections import defaultdict
from itertools import product, combinations, permutations
from math import factorial, gcd
from pathlib import Path
from argparse import ArgumentParser
import json
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
D=(0,1,2,3)
OPT=(-1,0,1,1,2,2,2,1,3,0,1,0,3,0,3,1)
LEX=tuple(b.bit_length()-1 for b in range(16))
W=384
def basis(tree):
    taken={4*(b^(1<<tree[b]))+tree[b] for b in range(1,16)}
    assert len(taken)==15 and all(b&(1<<tree[b]) for b in range(1,16))
    return {i:j for j,i in enumerate(sorted(set(range(64))-taken))}
def paths(i):
    other=[j for j in D if j!=i]
    for dirs in product((-1,0,1),repeat=3):
        seq=tuple((j,z) for j,z in zip(other,dirs) if z)
        for path in permutations(seq):
            yield W//((8<<len(seq))*factorial(len(seq))), path+((i,1),(i,1))+tuple((j,-z) for j,z in path[::-1])
def lin(a,r,b,s):
    return tuple(r*x+s*y for x,y in zip(a,b))
def J(a):
    return a[1]**2-a[0]*a[2]
def cross(a,b):
    return 2*a[1]*b[1]-a[0]*b[2]-a[2]*b[0]
def shift(d,z):
    a,b,c=d
    return a,b-z*a,c-2*z*b+z*z*a
def pair(e,f):
    x,i=e
    y,j=f
    return (lin(y,1,x,-1),i,j),x[0]+y[0]
def walk(start,path,free):
    x=list(start)
    a=(0,0,0)
    es=[]
    for h,(i,s) in enumerate(path):
        if s<0: x[i]-=1
        m=(1,x[0],x[0]**2)
        if s<0 and i==1: a=lin(a,1,m,-1)
        r=4*sum((v%2)<<j for j,v in enumerate(x))+i
        if r in free:
            e=(tuple(v//2 for v in x),free[r])
            es.append((h,s,e,a))
        if s>0 and i==1: a=lin(a,1,m,1)
        if s>0: x[i]+=1
    return es,a
def coefficients(tree=OPT,precision=12):
    """Integer table (H,T0,T1,T2,Cch,Cn) divided by common denominator.
    precision=0 extracts Wilson. Integer differences give the pin per unit precision.
    """
    F=basis(tree)
    L=401*W**4
    table=defaultdict(lambda:[0]*6)
    def add(key,vals,weight):
        row=table[key]
        for t,z in enumerate(vals): row[t]+=weight*z
    for start in product((0,1),repeat=4):
        for i,j in combinations(D,2):
            es,phi=walk(start,((i,1),(j,1),(i,-1),(j,-1)),F)
            assert phi[0]==0
            for h,s,e,a in es:
                for l,t,f,b in es:
                    key,z=pair(e,f)
                    d=lin(lin(b,2,a,-2),1,phi,(h>l)-(h<l))
                    add(key,(1,*shift(d,z),-J(phi if h==l else d),-J(phi)),s*t*L)
    for i in D:
        items=[(w,*walk((0,)*4,p,F)) for w,p in paths(i)]
        assert len(items)==79 and sum(w for w,_,_ in items)==W
        mean=tuple(sum(w*phi[l] for w,_,phi in items) for l in range(3))
        # Weighted J of the centered phases times W^2
        S=W*sum(w*J(phi) for w,_,phi in items)-J(mean)
        assert S==(2*W**2 if i<2 else 0)
        E=defaultdict(lambda:[0,(0,0,0),0,0])
        for w,es,phi in items:
            delta=lin(phi,W,mean,-1)
            for h,s,e,a in es:
                d=lin(a,2,phi,-1)
                u=E[e]
                u[0]+=w*s
                u[1]=lin(u[1],1,d,w*s)
                u[2]+=w*s*J(d)
                u[3]+=w*s*J(delta)
        for e,(r,a,A,P) in E.items():
            for f,(s,b,B,Q) in E.items():
                key,z=pair(e,f)
                v=401*W**2
                common=801*S*r*s
                add(key,(v*r*s,*shift(lin(b,v*r,a,-v*s),z),
                         common-v*(A*s+B*r-cross(a,b)),
                         common-401*(P*s+Q*r)),precision)
    table={key:row for key,row in table.items() if any(row)}
    g=gcd(L,*(z for row in table.values() for z in row))
    table={key:tuple(z//g for z in row) for key,row in table.items()}
    for (d,i,j),(h,a,b,c,u,v) in table.items():
        assert table[tuple(-x for x in d),j,i]==(h,-a,-b,-c,u,v)
        assert max(map(abs,d))<=1
    return L//g,table
def symbols(data):
    den,table=data
    n=49
    ds=sorted(set(d for d,i,j in table))
    block=np.zeros((len(ds),6,n,n))
    idx={d:r for r,d in enumerate(ds)}
    for (d,i,j),row in table.items():
        block[idx[d],:,i,j]=np.array(row,dtype=float)/den
    ds=np.array(ds,dtype=int)
    return ds,np.column_stack((block.reshape(len(ds),-1),
        (ds[:,0,None]*block[:,0].reshape(len(ds),-1)),
        (ds[:,0,None]**2*block[:,0].reshape(len(ds),-1))))
def tr(A,B):
    return np.einsum('...ij,...ji->...',A,B)
def evaluate(sym,k,extra=False):
    ds,block=sym
    dense=(np.exp(1j*(k@ds.T))@block).reshape(-1,8,49,49)
    H,T0,T1,T2,C,N,H1,H2=dense.transpose(1,0,2,3)
    G=np.linalg.inv(H)
    A0=G@(1j*T0)
    A1=G@(-T1-1j*H1@A0)
    A2=G@(-.5j*T2-1j*H1@A1+.5*H2@A0)
    fish=2*tr(A0,A2)-tr(A1,A1)
    cols=[.5*tr(G,N),tr(G,C),fish]
    if extra: cols.extend([np.linalg.eigvalsh(H)[:,0],np.linalg.slogdet(H)[1],tr(A0,A0)])
    return np.column_stack(cols)
def run_grid(sym,q,chunk=32,offset=.0):
    from itertools import islice
    # Simultaneous complex conjugation, not four independent reflections.
    grid=product(range(q),repeat=4)
    tot=0.
    err=0.
    while batch:=list(islice(grid,chunk)):
        values=evaluate(sym,(np.array(batch)+offset)*2*np.pi/q)
        tot+=values.real.sum(0)
        err=max(err,float(np.max(abs(values.imag))))
    n,d,f=tot/(16*q**4)
    return dict(q=q,offset=offset,neutral=float(-n),charged_seagull=float(-d),
                charged_bubble=float(f),charged=float(f-d),radial=-3/3208,
                decrement=float(f-d-n-3/3208),max_imag=err)
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--grids',nargs='+',type=int,default=[3,4,6,8])
    args=parser.parse_args()
    out={}
    for name,tree in [('balanced',OPT),('lex',LEX)]:
        data=coefficients(tree)
        sym=symbols(data)
        print(name,data[0],len(data[1]),len(sym[0]),flush=True)
        checks=[]
        for q in args.grids:
            row=run_grid(sym,q)
            checks.append(row)
            print(row,flush=True)
        out[name]=dict(den=data[0],entries=len(data[1]),shifts=len(sym[0]),grids=checks)
    if args.write:
        (ROOT/'data/wilson_first_step_flux.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main()
