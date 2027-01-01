"""Check binary persistence and sign decisions on finite transfers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bridge_sign_tests.json"

def model(n,p,q,r,odd):
    # The last bit is discarded by the symmetry. Its gap can be tiny.
    psi=np.sqrt(np.array([p]+[(1-p)/(n-1)]*(n-1)))
    e=np.eye(n)[:,0]
    other=psi.copy()
    other[0]=0
    other/=np.linalg.norm(other)
    g=np.outer(e,e)+np.outer(other,other)
    main=r*np.eye(n)+(q-r)*g+(1-q)*np.outer(psi,psi)
    bit=(1-odd)*np.ones((2,2))*.5+odd*np.eye(2)
    return np.kron(main,bit), np.kron(np.eye(n),np.ones((2,2))*.5)


def logpower(e,j):
    h=e[-1]
    assert h>0
    return j*np.log(h)+np.log(sum((np.maximum(0,e)/h)**j))


def table(k,q,l,a,m,cnt):
    ev=np.linalg.eigvalsh(k)
    z0=logpower(ev,m)
    z1=logpower(ev,m+1)
    assert logpower(ev,l)<a
    n=len(ev)//2
    tab={}
    for mask in range(1<<n):
        keep=np.repeat([(mask>>i)&1 for i in range(n)],2).astype(bool)
        if not keep.any():
            tab[mask]=np.zeros(3)
            continue
        e=np.linalg.eigvalsh(k[np.ix_(keep,keep)])
        kap=float(e[-1])
        u=logpower(e,m)-z0
        v=logpower(e,m+1)-z1
        b=np.exp(u/m)
        c=np.exp(v-u)
        assert kap*np.exp(-a/m)-1.e-8<=b<=np.exp(a/m)*kap**(1-l/m)+1.e-8
        assert kap**(m/(m-l))*np.exp(-a/(m-l))-1.e-8<=c
        assert c<=kap*np.exp(a/(m-l))+1.e-8
        tab[mask]=np.array([b,c,kap])
        cnt["constrained_traces"]+=1
    final=(1<<n)-1
    d={mask:np.minimum(tab[mask],tab[final-mask]) for mask in tab}
    b,c,t=np.max(list(d.values()),axis=0)
    assert q-1.e-8<=t<=(1+q)/2+1.e-8
    assert q*np.exp(-a/m)-1.e-8<=b
    assert q**(m/(m-l))*np.exp(-a/(m-l))-1.e-8<=c
    if q>=15/16:
        assert min(b,c)>.92
    if q<=.4:
        assert max(b,c)<.72
    cnt["all_event_pairs"]+=len(d)//2
    return d


def directions(w,tab,cnt):
    vals=[]
    for i in range(64):
        angle=i*np.pi/32
        x=w[:,0]*np.cos(angle)+w[:,1]*np.sin(angle)
        # Average within each exact symmetry pair to suppress roundoff.
        m=x.reshape(-1,2).mean(axis=1)>0
        mask=sum(1<<j for j,v in enumerate(m) if v)
        vals.append(tab[mask])
    cnt["sign_events"]+=64
    return np.max(vals,axis=0)


def run(cnt):
    rng=np.random.default_rng(866)
    # Small lists for finite-model examples only. No mesh-limit certification.
    for n in [2,3,5,7]:
        for p in [.5,.03,1.e-6,1.e-12]:
            for q in [.08,.3,.4,.7,.99,.999,.99999]:
                k,proj=model(n,p,q,q/3,.9999999)
                l,a=16,4
                tab=table(k,q,l,a,256*(l+a),cnt)
                h=np.linalg.matrix_power(k,l)
                h2=h@h
                pr=np.diag(h2)/np.trace(h2)
                f=h/np.sqrt(np.diag(h2))[None,:]
                assert np.allclose((f*f).sum(axis=0),1,atol=1.e-10)
                g=proj@f
                c=(g*pr[None,:])@g.T
                assert np.max(abs(c-proj@h2@proj/np.trace(h2)))<1.e-11
                cnt["exact_mean_matrices"]+=1
                for _ in range(5):
                    count=rng.multinomial(512,pr)
                    # Repeated columns give the same covariance after grouping.
                    b=g*np.sqrt(count/512.)[None,:]
                    eig,vec=np.linalg.eigh(b.T@b)
                    emp=b@b.T
                    assert np.max(abs(np.linalg.eigvalsh(emp)-eig))<1.e-11
                    cnt["sample_grams"]+=1
                    if eig[-2]<1.e-11:
                        assert q<=.7
                        cnt["numerically_rank_one"]+=1
                        continue
                    w=(b@vec[:,[-1,-2]])/np.sqrt(eig[[-1,-2]])[None,:]
                    assert np.max(abs(w.T@w-np.eye(2)))<1.e-4
                    score=directions(w,tab,cnt)
                    if q>=.99:
                        assert min(score[:2])>.80
                        cnt["detected_slow"]+=1
                        if p<1.e-10:
                            cnt["detected_rare"]+=1
                    if q<=.4:
                        assert max(score[:2])<.72
    assert cnt["detected_rare"]==60


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite positive transfers only, using reduced sample sizes"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

