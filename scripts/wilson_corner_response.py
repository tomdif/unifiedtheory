"""First pair test for SU(2) blocks, using fixed train/test groups of independent chains.

See WILSON_CORNER_RESPONSE.md for definitions and limitations.
"""
import argparse
from itertools import combinations,product
from pathlib import Path
import numpy as np
import json
import math

PAIRS=list(combinations(range(8),2))
CORNERS=[x for x in product((0,1),repeat=4) if sum(x)%2==0]
NEG={(0,2),(0,5),(0,7),(2,6),(5,6)}
I,J=np.array(PAIRS).T
LPLUS=(7*np.eye(8)-np.eye(8)[np.arange(8)^1])/48
DIFF=np.eye(8)[I]-np.eye(8)[J]
K=DIFF@LPLUS@DIFF.T
A,B,C,D=I[:,None],J[:,None],I[None,:],J[None,:]


def pairs(c):
    full=[(a,b) for a,b in PAIRS if a//2!=b//2]
    out=[(a,b) for a,b in full if (a%2!=c[a//2] or b%2!=c[b//2])]
    inside=[p for p in full if p not in out]
    assert len(out)==18 and len(inside)==6
    return out,inside


def load_data(p):
    raw=np.fromfile(p,dtype=np.float32).reshape(-1,451)
    u=raw[:,:448].reshape(-1,8,14,4)
    return u,raw[:,-3:].astype(float).mean(0)


def qmul(q,r):
    a=q[...,:1]; b=q[...,1:]; c=r[...,:1]; d=r[...,1:]
    return np.concatenate((a*c-(b*d).sum(axis=-1,keepdims=True),a*d+c*b+np.cross(b,d)),axis=-1)


def rev(q):
    return q*np.array([1,-1,-1,-1])


def check_formula():
    rng=np.random.default_rng(921034)
    q=rng.normal(size=(8,4))
    q/=np.linalg.norm(q,axis=1,keepdims=True)
    g=q@q.T
    t=qmul(qmul(q[I,None,:],np.eye(4)[None,1:]),rev(q[J,None,:]))[...,1:]
    actual=np.einsum("ijk,pjk->ip",t,t)
    expr=2*(g[A,C]*g[B,D]+g[A,D]*g[B,C])-g[A,B]*g[C,D]
    np.testing.assert_allclose(actual,expr,rtol=0,atol=3e-15)


def sample(u):
    # Global conjugation averaging. Each vector entry estimates one fixed colour.
    v=u[:,:8].astype(float)
    v/=np.linalg.norm(v,axis=-1,keepdims=True)
    part=u[:,8:].astype(float)
    part/=np.linalg.norm(part,axis=-1,keepdims=True)
    x=qmul(v[:,I],rev(v[:,J]))
    y=np.concatenate([x[...,1:],part[...,1:]],axis=1)
    yy=y.transpose(1,0,2).reshape(34,-1)
    cov=(yy@yy.T)/(3*len(u))
    g=(v@v.transpose(0,2,1)).reshape(len(u),64)
    gg=((g.T@g)/len(u)).reshape(8,8,8,8)
    grad=np.zeros((34,34))
    grad[:28,:28]=K*(2*gg[A,C,B,D]+2*gg[A,D,B,C]-gg[A,B,C,D])/3
    grad[28:,28:]=(7/24)*np.diag(1-np.diag(cov)[28:])
    return grad,cov


def solution(grad,cov,rows,cols):
    ix=np.ix_(rows,rows)
    w,m=np.linalg.eigh(grad[ix])
    assert w.min()>1e-6
    ir=(m/np.sqrt(w))@m.T
    mat=ir@cov[np.ix_(rows,cols)]
    p,s,r=np.linalg.svd(mat,full_matrices=False)
    f=np.zeros(34)
    f[rows]=ir@p[:,0]
    h=np.zeros(34)
    h[cols]=r[0]
    return f,h,s[0]


def score(f,h,grad,cov,prefactor):
    a=np.einsum("i,kij,j->k",f,grad,f)
    b=np.einsum("i,kij,j->k",f,cov,h)
    estimate=prefactor*b.mean()/np.sqrt(a.mean())
    first=prefactor*(b-b.mean()*(a-a.mean())/(2*a.mean()))/np.sqrt(a.mean())
    se=first.std(ddof=1)/np.sqrt(len(a))
    gap=prefactor**2*2*b.mean()-prefactor*a.mean()
    return dict(estimate=estimate,se=se,blocks=(prefactor*b/np.sqrt(a)).tolist(),
                mean_grad=a.mean(),mean_cov=b.mean())


def analyze(folder,L,b,train=8,n=16,save_witness=True):
    check_formula()
    data=[load_data(folder/f"{i}.bin") for i in range(n)]
    stats=np.array([x[1] for x in data])
    prefactor=math.sqrt(2*L-1)/L*b
    results=[]
    for k,c in enumerate(CORNERS):
        out,inside=pairs(c)
        cols=[PAIRS.index(p) for p in out]
        mats=np.array([sample(x[0][:,k]) for x in data])
        ga,co=mats[:,0],mats[:,1]
        cases={}
        for name,rows in (("cut",cols),("all",list(range(28))),("neighbors",list(range(34)))):
            f,h,s=solution(ga[:train].mean(0),co[:train].mean(0),rows,cols)
            ans=score(f,h,ga[train:],co[train:],prefactor)
            ans["train"]=prefactor*s
            if name=="neighbors" and save_witness:
                ans["f"]=f.tolist();ans["h"]=h.tolist()
            cases[name]=ans
        results.append(dict(corner=c,negative=len(NEG.intersection(out)),cases=cases))
    return dict(L=L,b=b,n=n,train=train,records_per_chain=len(data[0][0]),
                stats=stats.tolist(),corners=results)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("folder",type=Path)
    ap.add_argument("--L",type=int,default=4)
    ap.add_argument("--b",type=float,default=1.2)
    ap.add_argument("--train",type=int,default=8)
    ap.add_argument("--n",type=int,default=16)
    args=ap.parse_args()
    print(json.dumps(analyze(args.folder,args.L,args.b,args.train,args.n),indent=2))

