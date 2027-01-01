"""Degree-four corner trial functions for Wilson blocks. No fitted direction on test chains."""
import argparse
import json
from pathlib import Path
import numpy as np
from wilson_corner_response import (CORNERS, I,J, LPLUS,DIFF, PAIRS, load_data,pairs,
                                    qmul,rev)

# Whiten the right-spoke metric on the zero-sum subspace.
W,Q=np.linalg.eigh(LPLUS-np.ones((8,8))/64)
assert abs(W[0])<1e-14 and W[1]>0
R=(Q[:,1:]*np.sqrt(W[1:]))
T=DIFF@R
N=28+28**2
M=N+6


def base_jets(raw):
    q=raw.astype(np.float64)
    q/=np.linalg.norm(q,axis=-1,keepdims=True)
    n=len(q)
    x=qmul(q[:,I],rev(q[:,J]))
    dx=qmul(qmul(q[:,I,None,:],np.eye(4)[None,None,1:]),rev(q[:,J,None,:]))
    # n observation, 7 orthogonal spoke directions, 3 tangent directions, 4 outputs, 28 pair features
    dx=(dx[:,None]*T.T[None,:,:,None,None]).transpose(0,1,3,4,2).reshape(n,21,4,28)
    return x.transpose(0,2,1),dx,q[:,8:,1:].transpose(0,2,1)


def moments(raw, batch=128):
    a=np.zeros((M,M))
    b=np.zeros((M,28))
    for k in range(0,len(raw),batch):
        x,dx,part=base_jets(raw[k:k+batch])
        x=x.astype('f');dx=dx.astype('f')
        f=x[:,1:]
        g=x[:,0:1]
        df=dx[:,:,1:]
        dg=dx[:,:,0:1]
        vals=np.concatenate((f,(f[...,None]*g[...,None,:]).reshape(len(x),3,28**2),
                              part.astype('f')),axis=-1).reshape(-1,M)
        b+=vals.T@f.reshape(-1,28)
        grad=np.empty((*df.shape[:-1],N),dtype='f')
        grad[...,:28]=df
        prod=grad[...,28:].reshape((*df.shape,28))
        np.multiply(df[...,None],g[:,None,:,None,:],out=prod)
        prod+=f[:,None,:,:,None]*dg[...,None,:]
        flat=grad.reshape(-1,N)
        a[:N,:N]+=flat.T@flat
        a[N:,N:]+=np.diag((7/24)*(3*len(x)-np.sum(part**2,axis=(0,1))))
    return a/(3*len(raw)),b/(3*len(raw))


def evaluate(raw,coef,source,batch=512):
    f=coef[:28]
    w=coef[28:N].reshape(28,28)
    r=coef[N:]
    A=B=0.
    for k in range(0,len(raw),batch):
        x,dx,part=base_jets(raw[k:k+batch])
        val=x[:,1:]
        g=x[:,0]
        v=f+g@w.T
        trial=(val*v[:,None,:]).sum(2)+part@r
        tangent=(val@source)
        B+=(trial*tangent).sum()
        grad=(dx[:,:,1:]*v[:,None,None,:]).sum(3)
        grad+=(dx[:,:,:1]*(val@w)[:,None]).sum(3)
        A+=np.sum(grad**2)+(7/24)*((3*len(x)-np.sum(part**2,axis=(0,1)))@r**2)
    return A/(3*len(raw)),B/(3*len(raw))


def train(folder,corner,ids,b,L,ridge):
    cols=[PAIRS.index(p) for p in pairs(CORNERS[corner])[0]]
    grad=np.zeros((M,M));cov=np.zeros((M,28))
    for i in ids:
        raw=load_data(folder/f"{i}.bin")[0][:,corner]
        a,c=moments(raw)
        grad+=a;cov+=c
    grad/=len(ids);cov/=len(ids)
    grad=(grad+grad.T)/2
    dn,rot=np.linalg.eigh(grad)
    assert dn.min()>-1e-5
    output={}
    last_a,last_c=a,c
    for penalty in ridge:
        W=(rot/np.sqrt(dn+penalty))@rot.T
        u,s,v=np.linalg.svd(W@cov[:,cols],full_matrices=False)
        f=W@u[:,0]
        h=np.zeros(28);h[cols]=v[0]
        a0=f@grad@f; c0=f@cov@h
        a,c=evaluate(raw,f,h)
        np.testing.assert_allclose([a,c],[f@last_a@f,f@last_c@h],rtol=3e-5,atol=1e-5)
        output[str(penalty)]=dict(coefficients=f.tolist(),source=h.tolist(),
                        train=b*np.sqrt(2*L-1)/L*c0/np.sqrt(a0),mean_norm=a0)
    return output


def test(folder,corner,ids,b,L,model):
    f=np.array(model["coefficients"])
    h=np.array(model["source"])
    a,c=np.array([evaluate(load_data(folder/f"{i}.bin")[0][:,corner],f,h) for i in ids]).T
    pref=b*np.sqrt(2*L-1)/L
    value=pref*c.mean()/np.sqrt(a.mean())
    lin=pref*(c-c.mean()*(a-a.mean())/(2*a.mean()))/np.sqrt(a.mean())
    return dict(estimate=value,se=lin.std(ddof=1)/np.sqrt(len(a)),mean_grad=a.mean(),
                mean_cov=c.mean(),raw=np.stack((a,c)).T.tolist())


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("folder",type=Path)
    ap.add_argument("--L",type=int,default=6)
    ap.add_argument("--b",type=float,default=1.2)
    ap.add_argument("--corner",type=int,default=4)
    ap.add_argument("--n",type=int,default=16)
    ap.add_argument("--train",type=int,default=8)
    ap.add_argument("--ridge",type=float,nargs="+",default=[.01])
    ap.add_argument("--model",type=Path)
    a=ap.parse_args()
    if a.model:
        models=json.load(a.model.open())["models"]
        a.train=0
    else:
        models=train(a.folder,a.corner,range(a.train),a.b,a.L,a.ridge)
    result=dict(L=a.L,b=a.b,corner=CORNERS[a.corner],train=a.train,n=a.n,
                models=models,tests={})
    for penalty,m in models.items():
        result["tests"][penalty]=test(a.folder,a.corner,range(a.train,a.n),a.b,a.L,m)
    print(json.dumps(result,indent=2))

