"""Deterministic screens on lists with collisions and varying strengths."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_screened_riesz_checks.json"


def equilibrium(K,q):
    a=np.zeros_like(q)
    sq=q*q
    for _ in range(10000):
        for i in range(len(q)):
            a[i]=sq[i]*max(0,1-K[i]@a+K[i,i]*a[i])/(1+K[i,i]*sq[i])
        res=np.maximum(1-K@a,0)*sq-a
        if np.linalg.norm(res)<2e-13*(1+np.linalg.norm(a)):
            return a
    raise RuntimeError("equilibrium tolerance")


def run(cnt):
    rng=np.random.default_rng(8301)
    for j in range(144):
        n=int(rng.integers(8,38))
        L=64
        xyz=rng.uniform(-L/2,L/2,(n,4))*(.04 if j%3==0 else .8)
        xyz[1]=xyz[0]
        s=1./L**4
        D=2.**rng.integers(0,6,size=n)
        D[1]=D[0]
        w=np.sum((xyz[:,None]-xyz[None,:])**2,axis=-1)
        if j%2:
            A=w+D[:,None]**2+D[None,:]**2
            K=np.exp(-s*A)/A
            r=D
        else:
            D.fill(12.)
            K=(1+w/144.)**(-1.25)
            r=np.ones(n)
        assert np.linalg.eigvalsh(K).min()>-1e-12
        q=rng.uniform(0.,1.,n)
        q[::4]=0
        q[2::5]=1
        p=np.clip(q+rng.normal(0.,.4 if j%5 else 1.e-3,n),0,1)
        a=equilibrium(K,r*q)
        b=equilibrium(K,r*p)
        h=K@a
        k=K@b
        err=np.sum((r*(q-p))**2)
        assert (a-b)@(h-k)+np.sum((r*(q*np.maximum(0,1-h)-p*np.maximum(0,1-k)))**2)<=err+1.e-9
        cnt["equilibrium_pairs"]+=1
        cnt["changed_active_sets"]+=int(np.any((h>1)!=(k>1)))

        def model(x,u):
            z=x-xyz
            if j%2:
                A=(z*z).sum(1)+1+D**2
                val=np.exp(-s*A)/A
                c=2*(1/A+s)
            else:
                A=144.+(z*z).sum(1)
                val=(144./A)**1.25
                c=2.5/A
            H=u@val
            vec=(u*val)@z
            J=H*np.eye(4)-z.T@((c*val*u)[:,None]*z)
            return H,vec,J
        for i in range(n):
            e=rng.normal(size=4)
            x=xyz[i]+D[i]*e/np.linalg.norm(e)
            H,V,J=model(x,a)
            t,v,z=model(x,b)
            assert H>=q[i]**2/20-1e-10 and H<=12
            assert np.linalg.norm(V-v)**2<=(20*np.log(2*L) if j%2 else 12*D[i]**2)*err+1e-10
            assert (H-t)**2<=err+1.e-11
            assert np.linalg.norm(J-z)**2<=(24 if j%2 else 24/D[i]**2)*err+1.e-10
            delta=2.e-5
            Jfd=np.array([(model(x+delta*u,a)[1]-model(x-delta*u,a)[1])/(2*delta)
                          for u in np.eye(4)])
            assert np.max(np.abs(J-Jfd))<2.e-8
            assert np.linalg.eigvalsh((J.trace()-.5*H)*np.eye(4)-J).min()>=-1.e-12
            cnt["spatial_tests"]+=1
    assert cnt["changed_active_sets"]>0


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite lists, active sets, derivatives and stress signs only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

