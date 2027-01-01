"""Fixed trial directions on the corner star plus the six opposite even sites."""
from pathlib import Path
import argparse
import json

import numpy as np
from wilson_corner_response import PAIRS, DIFF,K,I,J,A,B,C,D, rev,qmul,pairs,CORNERS,score
from wilson_corner_polynomial import base_jets,T,N


def geometry(L):
    def move(v,d):
        x=list(v)
        x[d//2]+=1-2*(d%2)
        return tuple(x)
    def inside(v):
        return all(0<=x<L for x in v)
    def deep(v):
        return all(0<x<L-1 for x in v)
    v=(L-1,0,0,L-1)
    sites=[v]+[move(move(v,i),j) for i,j in pairs(CORNERS[4])[1]]
    assert len(set(sites))==7 and L>=4
    cols=[]
    for s,w in enumerate(sites):
        assert inside(w) and not any(deep(move(w,i)) for i in range(8))
        for q,(i,j) in enumerate(PAIRS):
            if i//2!=j//2 and not inside(move(move(w,i),j)):
                cols.append(28*s+q)
    assert len(cols)==84
    return sites,cols


def load(path):
    ar=np.fromfile(path,dtype='f').reshape(-1,227)
    return ar[:,:-3].reshape(-1,7,8,4),ar[:,-3:].astype(float).mean(0)


def moments(raw,coef):
    f=coef[:28]
    w=coef[28:N].reshape(28,28)
    n=len(raw)
    p=7*28
    gram=np.zeros((p+1,p+1))
    vals=np.empty((p+1,n,3))
    for j in range(7):
        q=raw[:,j].astype(float)
        q/=np.linalg.norm(q,axis=-1,keepdims=True)
        x=qmul(q[:,I],rev(q[:,J]))
        sl=slice(j*28,(j+1)*28)
        vals[sl]=x[...,1:].transpose(1,0,2)
        g=(q@q.transpose(0,2,1)).reshape(n,64)
        gg=((g.T@g)/n).reshape(8,8,8,8)
        gram[sl,sl]=K*(2*gg[A,C,B,D]+2*gg[A,D,B,C]-gg[A,B,C,D])/3
    for i in range(0,n,256):
        x,dx,_=base_jets(raw[i:i+256,0])
        val=x[:,1:]
        v=f+x[:,0]@w.T
        vals[p,i:i+256]=(val*v[:,None,:]).sum(2)
        grad=(dx[:,:,1:]*v[:,None,None,:]).sum(3)
        grad+=(dx[:,:,:1]*(val@w)[:,None]).sum(3)
        gram[p,p]+=(grad**2).sum()/(3*n)
        gram[p,:28]+=(grad[:,:,:,None]*dx[:,:,1:]).sum((0,1,2))/(3*n)
    gram[:28,p]=gram[p,:28]
    vec=vals.reshape(p+1,-1)
    return gram,vec@vec.T/(3*n)


def solve(G,H,rows,cols,ridge):
    w,m=np.linalg.eigh(G[np.ix_(rows,rows)])
    assert min(w)>1e-6
    q=(m/np.sqrt(w+ridge))@m.T
    u,s,v=np.linalg.svd(q@H[np.ix_(rows,cols)],full_matrices=False)
    f=np.zeros(len(G));h=f.copy()
    f[rows]=q@u[:,0];h[cols]=v[0]
    return f,h


def analyze(folder,L,b,n,train,initial,ridge,model=None):
    sites,cols=geometry(L)
    coef=np.array(initial["coefficients"])
    data=[load(folder/f"{k}.bin") for k in range(n)]
    g,h=np.array([moments(raw,coef) for raw,t in data]).transpose(1,0,2,3)
    pref=b*np.sqrt(2*L-1)/L
    trials={}
    for name,dim,cc in (("linear",196,cols),("outer",197,cols[:18]),("both",197,cols)):
        if model is None:
            f,r=solve(g[:train].mean(0),h[:train].mean(0),list(range(dim)),cc,ridge)
        else:
            f=np.array(model[name]['f']);r=np.array(model[name]['h'])
        ans=score(f,r,g[train:],h[train:],pref)
        if train:
            ans["training_score"]=score(f,r,g[:train],h[:train],pref)["estimate"]
        ans.update(f=f.tolist(),h=r.tolist(),raw=[[float(f@G@f),float(f@H@r)]
                  for G,H in zip(g[train:],h[train:])])
        trials[name]=ans
    return dict(L=L,b=b,sites=sites,cols=cols,independent=n-train,train=train,ridge=ridge,
                trials=trials,checks=[t.tolist() for raw,t in data])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("folder",type=Path)
    ap.add_argument("poly",type=Path)
    ap.add_argument("--L",type=int,default=6)
    ap.add_argument("--b",type=float,default=1.2)
    ap.add_argument("--penalty",default='0.001')
    ap.add_argument("--model",type=Path)
    ap.add_argument("--ridge",type=float,default=.001)
    ap.add_argument("--n",type=int,default=16)
    ap.add_argument("--train",type=int,default=8)
    a=ap.parse_args()
    initial=json.load(a.poly.open())["models"][a.penalty]
    model=None
    if a.model:
        a.train=0
        model=json.load(a.model.open())["trials"]
    print(json.dumps(analyze(a.folder,a.L,a.b,a.n,a.train,initial,a.ridge,model),indent=2))

