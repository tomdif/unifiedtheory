"""Finite checks of reflection-wall conditioning on signs and transfer matrices."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_wall_channel_checks.json"


def arc_checks(cnt,rng):
    # One temporal step of a periodic two-site transverse by four-site
    # longitudinal sign gauge lattice.  Give each plaquette its own
    # oriented word; no collapsing of parallel transverse edges.
    def signs(shape):
        return rng.choice([-1,1],size=shape)
    def action(U,Y,V,periodic):
        q=U.shape[1]
        rows=q if periodic else q-1
        s=0
        for j in range(rows):
            k=(j+1)%q
            for x in range(2):
                y=1-x
                for t in range(2):
                    # spatial weight 1/2; all contributions measured in quarters
                    s+=2*U[t,j,x]*Y[t,j,y]*U[t,k,x]*Y[t,j,x]
                s+=4*Y[0,j,x]*V[k,x]*Y[1,j,x]*V[j,x]
        for j in range(q):
            w=4 if periodic or j==1 else 2
            for x in range(2):
                s+=w*U[0,j,x]*V[j,1-x]*U[1,j,x]*V[j,x]
        return s
    for _ in range(200):
        U,Y=signs((2,4,2)),signs((2,4,2))
        V=signs((4,2))
        # Check the exact distribution of action exponents after summing over
        # temporal links on each arm, conditionally on the two walls.
        a,b=Counter(),Counter()
        for x in product([-1,1],repeat=2):
            V[1]=x
            a[action(U[:,:3],Y[:,:2],V[:3],False)]+=1
            V[3]=x
            b[action(U[:,[0,3,2]],Y[:,[3,2]],V[[0,3,2]],False)]+=1
        full=Counter()
        for x in product([-1,1],repeat=4):
            V[1]=x[:2]
            V[3]=x[2:]
            full[action(U,Y,V,True)]+=1
        together=Counter()
        for i in a:
            for j in b:
                together[i+j]+=a[i]*b[j]
        assert full==together
        cnt["sign_wall_assignments"]+=1
        cnt["exact_sign_actions"]+=16


def bridge(cnt,rng):
    for n in (2,3,4,5):
        k=2
        for _ in range(3):
            # Time-symmetric two-arm model, with each time bisection
            # obtained by a positive rectangular matrix times its transpose.
            A=rng.uniform(.2,1,size=(k,k,n,n))**3
            T=np.block([[np.kron(A[i,j],A[i,j]) for j in range(k)] for i in range(k)])
            T=T.T@T
            for h,l in [(0,1),(1,1),(1,2),(2,1)]:
                z=np.linalg.matrix_power(T,2*h+l).sum()
                wsum=0.
                hprob=0.
                condloss=0.
                g=rng.normal(size=(k,n,n))+1j*rng.normal(size=(k,n,n))
                g-=g.transpose(0,2,1)
                g/=np.maximum(abs(g),1e-30)
                p0=np.linalg.matrix_power(T,h).sum(1)
                val=p0*g.ravel()
                c=(val.conj()@np.linalg.matrix_power(T,l)@val).real
                for w in product(range(k),repeat=2*h+l+1):
                    for mid in product(range(k),repeat=2*h+l):
                        m=[A[mid[i],w[i]].T@A[mid[i],w[i+1]] for i in range(len(mid))]
                        a,b=np.ones(n),np.ones(n)
                        for i in range(h):
                            a=a@m[i]
                            b=m[-1-i]@b
                        R=m[h] if l==1 else m[h]@m[h+1]
                        Z=a@R@b
                        wsum+=Z*Z
                        joint=R*np.outer(a,b)/Z
                        D=R*np.sqrt(np.outer(a/(R@b),b/(R.T@a)))
                        assert np.max(abs(joint/np.sqrt(np.outer(joint.sum(1),joint.sum(0)))-D))<1e-9
                        rank=np.sum(np.linalg.svd(D,compute_uv=False)>.8)
                        e=(g[w[h]].conj()*(joint@g[w[h+l]]@joint.T)).sum().real
                        hprob+=Z*Z*e
                        condloss+=Z*Z*(1-.8**2)/(48*(1+rank*rank))
                        cnt["conditional_words"]+=1
                assert abs(1-wsum/z)<1e-9 and abs((c-hprob)/z)<1e-9
                assert 1-c/z>=condloss/z-1e-9
                cnt["open_chain_pairings"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(417)
    arc_checks(cnt,rng)
    bridge(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"exact sign-action and floating finite-bridge checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

