"""Finite tests of moving Lie derivatives, local score, cube identity and scale budgets."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations
from fractions import Fraction as Fr
from scipy.linalg import lu_factor, lu_solve
from wilson_price_diagrams import grid

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_second_price_checks.json"

def im(x):
    return x[...,1:]


def cat(r,x):
    return np.concatenate([np.asarray(r)[...,None],x],axis=-1)


def qmul(x,y):
    a,b=im(x),im(y)
    return cat(x[...,0]*y[...,0]-np.sum(a*b,axis=-1),
               x[...,0,None]*b+y[...,0,None]*a+np.cross(a,b))


def inv(x):
    return x*np.array([1.,-1.,-1.,-1.])


def exp(x):
    p=np.linalg.norm(x,axis=-1)
    return cat(np.cos(p),x*np.sinc(p/np.pi)[...,None])


def log(x):
    n=np.linalg.norm(im(x),axis=-1)
    assert np.all(x[...,0]>0.5)
    return im(x)/np.sinc(np.arctan2(n,x[...,0])/np.pi)[...,None]


def skew(v):
    # skew(v) h = v cross h.
    return np.cross(v[...,None,:],np.eye(3)).swapaxes(-1,-2)


def rot(x):
    K=skew(im(x))
    return np.eye(3)+2*x[...,0,None,None]*K+2*(K@K)


def reverse(w):
    return [(e,-s) for e,s in w[::-1]]


def quaternion(U,w):
    q=np.array([1.,0.,0.,0.])
    for e,s in w:
        q=qmul(q,U[e] if s==1 else inv(U[e]))
    return q


def shift(w,k):
    return w[k:]+w[:k]


def cubes(vs,fs,n):
    lookup={(x,i,j):r for r,(x,i,j) in enumerate(
        (x,i,j) for x in vs for i,j in combinations(range(4),2)
        if x[i]+1<n and x[j]+1<n)}
    def plus(x,i):
        return tuple(t+(j==i) for j,t in enumerate(x))
    out=[]
    for x in vs:
        for i,j,k in combinations(range(4),3):
            if any(x[a]==n-1 for a in (i,j,k)):
                continue
            # d_2 F = D_i F_jk - D_j F_ik + D_k F_ij.
            ids=[(lookup[x,i,j],-1),(lookup[x,j,k],-1),(lookup[x,i,k],1),
                 (lookup[plus(x,i),j,k],1),(lookup[plus(x,j),i,k],-1),
                 (lookup[plus(x,k),i,j],1)]
            word=reverse(fs[ids[0][0]])
            root=[]
            factors=[(*ids[0],[])]
            for f,s in ids[1:]:
                attach=fs[f] if s==1 else reverse(fs[f])
                choices=[]
                for r in range(len(word)):
                    for h in range(4):
                        for a in range(1,min(4,len(word))+1):
                            if shift(attach,h)[-a:]==reverse(shift(word,r)[:a]):
                                choices.append((a,r,h))
                a,r,h=max(choices)
                root=root+word[:r]
                word=shift(attach,h)[:-a]+shift(word,r)[a:]
                factors.insert(0,(f,s,root+reverse(attach[:h])))
            assert not word
            out.append(factors)
    return out


def face_values(U,fs):
    ix=np.array(fs)
    rows=U[ix[:,:,0]]
    rows=np.where(ix[:,:,1,None]>0,rows,inv(rows))
    return qmul(qmul(rows[:,0],rows[:,1]),qmul(rows[:,2],rows[:,3]))


def bianchi(U,A,W,cells,g,cnt):
    F=im(W)/g
    worst=0.
    for cell in cells:
        q=np.array([1.,0.,0.,0.])
        total=np.zeros(3)
        lead=np.zeros(3)
        for f,s,p in cell:
            H=quaternion(U,p)
            w=W[f] if s==1 else inv(W[f])
            q=qmul(q,qmul(qmul(H,w),inv(H)))
            cap=sum((a*A[e] for e,a in p),np.zeros(3))
            lead+=2*np.cross(cap,s*F[f])+np.cross(total,s*F[f])
            total+=s*F[f]
        assert np.linalg.norm(q-[1,0,0,0])<2e-13
        worst=max(worst,np.linalg.norm(total+g*lead))
        cnt['exact_cube_words_tested_in_double']+=1
    return worst


def system(n,rng):
    vs,es,fs,D,d=grid(4,n)
    D,d=map(lambda x:np.asarray(x,float),(D,d))
    E=len(es)
    J=np.linalg.solve(D.T@D+1/len(vs),D.T)
    P=np.eye(E)-D@J
    A=P@rng.normal(size=(E,3))*.32
    assert np.linalg.norm(D.T@A)<3e-14
    heads=np.argmax(D,axis=1)
    tails=np.argmin(D,axis=1)
    return (vs,fs,D,d,J,P,A,heads,tails,cubes(vs,fs,n))


def block(x):
    return np.einsum('ij,iab->iajb',np.eye(len(x)),x).reshape(3*len(x),-1)


def linearization(A,D,U,g):
    h=g*np.linalg.norm(A,axis=1)
    a=skew(A)
    K=np.eye(3)-g*a+((1-h/np.tan(h))/np.sum(A*A,axis=1))[:,None,None]*(a@a)
    grad=np.kron(D,np.eye(3))
    neg=np.kron((D<0)*1.,np.eye(3))
    pos=np.kron((D>0)*1.,np.eye(3))
    base=block(K)
    T=base@(neg-block(rot(U))@pos)
    m=len(D.T)
    factor=lu_factor(grad.T@T+np.kron(np.ones((m,m))/m,np.eye(3)))
    zeta=lu_solve(factor,-grad.T@base)
    deriv=base+T@zeta
    assert np.linalg.norm(grad.T@deriv)<1e-11
    return zeta.reshape(m,3,len(A),3),deriv.reshape(len(A),3,len(A),3),factor


def check_lift(A,D,U,g,heads,tails,fs,zeta,deriv,Fd,factor,rng,cnt):
    h=3e-5
    for _ in range(3):
        v=rng.normal(size=A.shape)
        dp=np.einsum('uivj,vj->ui',deriv,v)
        dz=np.einsum('uivj,vj->ui',zeta,v)
        df=np.einsum('uivj,vj->ui',Fd,v)
        vals=[]
        for t in [-h,h]:
            up=qmul(exp(g*t*v),U)
            w=t*dz
            for k in range(5):
                Z=exp(g*w)
                out=qmul(qmul(Z[tails],up),inv(Z[heads]))
                logs=log(out)/g
                residual=D.T@logs
                if np.max(np.abs(residual))<2e-13:
                    break
                w-=lu_solve(factor,residual.reshape(-1)).reshape(-1,3)
            assert np.max(np.abs(residual))<2e-13
            vals.append((w,logs,im(face_values(out,fs))/g))
        for idx,target in enumerate((dz,dp,df)):
            observed=(vals[1][idx]-vals[0][idx])/(2*h)
            assert np.max(np.abs(observed-target))<2e-8
            cnt['lift_directional_scalar_checks']+=target.size
def evaluate(sys,g,cnt,rng,checks=True):
    vs,fs,D,d,J,P,A,heads,tails,cells=sys
    E=len(A)
    U=exp(g*A)
    W=face_values(U,fs)
    F=im(W)/g
    zeta,deriv,factor=linearization(A,D,U,g)
    bases=tails[np.array(fs)[:,0,0]]
    # Differentiating the conjugation at the plaquette base.
    Fd=-2*g*np.einsum('fij,fjek->fiek',skew(F),zeta[bases])
    score=np.zeros_like(A)
    quad=np.zeros_like(A)
    for k,w in enumerate(fs):
        for i,(e,s) in enumerate(w):
            cap=w[:i] if s>0 else w[:i+1]
            R=rot(quaternion(U,cap))
            u=sum((t*A[j] for j,t in cap),np.zeros(3))
            Fd[k,:,e,:]+=s*(W[k,0]*np.eye(3)-g*skew(F[k]))@R
            score[e]+=s*(R.T@F[k])
            quad[e]-=2*s*np.cross(u,F[k])
    div=np.zeros_like(A)
    for j in range(3):
        div+=2*g*np.cross(zeta[tails,:,np.arange(E),j],np.eye(3)[j])
    if checks:
        check_lift(A,D,U,g,heads,tails,fs,zeta,deriv,Fd,factor,rng,cnt)
        for k in range(4):
            v=rng.normal(size=A.shape)
            h=2e-6
            vals=[]
            for t in [-h,h]:
                wt=face_values(qmul(exp(g*t*v),U),fs)
                vals.append(.5*np.sum((wt-[1,0,0,0])**2)/g**2)
            assert abs((vals[1]-vals[0])/(2*h)-np.sum(v*score))<3e-7
            cnt['oriented_wilson_score_checks']+=1
    # All these errors should be second order in g.
    return np.array([np.max(np.abs(np.einsum('fiei->fe',Fd)-3*d)),
                     np.max(np.abs(div)),
                     np.max(np.abs(score-div-d.T@F-g*quad)),
                     bianchi(U,A,W,cells,g,cnt)])


def powers(cnt):
    q=Fr(7,10)
    eps=Fr(1,1000)
    assert 3*q/2>1 and 4*q>2 and q+2*eps<1
    a=Fr(4,5)
    losses=(1-3*a/2,1-(1-2*eps)/q,-1+a,1-1/q,
            1+a/2-1/q,2+a-(2-2*eps)/q,1+a-2/q)
    assert max(losses)==-Fr(1,35)
    assert losses[-2]==-Fr(19,350)
    assert all(k<=-Fr(1,50) for k in losses)
    cnt['exact_scale_inequalities']=len(losses)+3


def test(n,cnt):
    rng=np.random.default_rng(n+2121)
    sys=system(n,rng)
    h=[.02,.01,.005,.0025]
    err=np.array([evaluate(sys,t,cnt,rng,i==0) for i,t in enumerate(h)])
    ratio=err[1:]/err[:-1]
    assert np.all((ratio>.21)&(ratio<.30)),(err,ratio)
    cnt['second_order_halvings']+=ratio.size


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    powers(cnt)
    for n in (2,3):
        test(n,cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite open 4D SU(2) tests in double precision and rational power budgets, no measure limit."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

