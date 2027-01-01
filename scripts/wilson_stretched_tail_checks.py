"""Finite Gaussian tilt bounds and bounded angular reflection tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_color_gram_checks import adj,pairs

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_stretched_tail_checks.json"

def angular(cnt):
    rng=np.random.default_rng(41289)
    for v,l in [(1,1),(3,.125),(14,3.25),(95,70)]:
        def readings(x):
            g=x@x.transpose(0,2,1)
            a=np.trace(g,axis1=1,axis2=2)
            psi=np.clip((np.sqrt(a)-v)/l,0,1)
            shapes=[g[:,i,j] for i,j in pairs]+[g[:,i,i]-g[:,j,j] for i,j in adj]
            P=np.stack(shapes,axis=1)
            h=P*(psi/np.maximum(a,1e-12))[:,None]
            assert np.max(abs(h))<=1+1e-13
            assert np.all(psi*psi<=12*(h*h).sum(axis=1)+5e-13)
            return h
        x=rng.normal(size=(1024,6,3))
        x/=np.linalg.norm(x,axis=(1,2))[:,None,None]
        x*=np.maximum(0,v+l*rng.uniform(-2,3,(len(x),1,1)))
        x[0]=0
        z=x+rng.normal(size=x.shape)*l*rng.lognormal(-3,2,size=(len(x),1,1))
        Q=np.linalg.qr(rng.normal(size=(len(x),3,3)))[0]
        h=readings(x)
        j=readings(z@Q)
        assert np.max(abs(j-readings(z)))<2e-13
        assert np.all(abs(h-j).max(axis=1)<=5*np.linalg.norm(x-z,axis=(1,2))/l+2e-12)
        cnt["bounded_rank_checks"]+=3*len(x)
        cnt["aligned_lipschitz_tests"]+=len(x)

def bounded(cnt):
    from itertools import product
    x,w=np.polynomial.hermite_e.hermegauss(44)
    w/=np.sqrt(2*np.pi)
    for z,V,a in product([2,4,12,20,50], [.25,.75,1.,2.,4.,5.],[-.5,0.,.5]):
        alpha=z/12
        arg=alpha*(a+np.sqrt(V)*x-z)
        h=1/(1+np.exp(-arg))
        d=alpha*h*(1-h)
        assert w@d<=alpha*(w@h)+1e-17
        assert w@h<=np.exp(alpha*(a-z)+alpha**2*V/2)*(1+1e-11)
        cnt["logistic_bounds"]+=1
    for q in (0,1e-25,1e-10,.01):
        for length in range(1,32):
            x=1.
            for j in range(length*length):
                x=.5*x+np.exp(-length*length/4)+q
            assert x<=.5**(length*length)+2*np.exp(-length*length/4)+2*q+1e-15
            cnt["geometric_tail_iterations"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    angular(cnt)
    bounded(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite bounded reflection, logistic and scalar contraction tests."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

