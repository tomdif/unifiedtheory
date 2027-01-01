"""Finite checks of the rank-one tail argument for bridge sampling."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import exp, expm1, log
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bridge_sample_size.json"

def matrix_excess(a):
    return np.expm1(np.linalg.eigvalsh(a)).sum()


def trace_checks(cnt):
    r=np.random.default_rng(866)
    for n in range(2,10):
        for trial in range(12):
            q=r.normal(size=(n,n))
            a=q@q.T
            a/=np.linalg.norm(a,ord=2)
            u=r.normal(size=n)
            u*=r.uniform(.2,1)/np.linalg.norm(u)
            vals,vec=np.linalg.eigh(a)
            w=(vec.T@u)**2
            c=w@np.exp(vals)
            for theta in (.125, .5, 1.,2.):
                diff=matrix_excess(a+theta*np.outer(u,u))-matrix_excess(a)
                assert diff<=expm1(theta)*c+1.e-10
                cnt["one_rank_increments"]+=1
            for s in np.linspace(0.,1.,21):
                assert (w@np.exp(s*vals))*(w@np.exp((1-s)*vals))<=c+1.e-10
                cnt["holder_pairs"]+=1
    for dim in (2,3,5):
        a=r.uniform(-1,1,(dim,3))
        a=a/np.linalg.norm(a,axis=0)
        prob=np.array([.2,.3,.5])
        mats=[np.outer(u,u) for u in a.T]
        c=(a*prob)@a.T
        vals,vec=np.linalg.eigh(c)
        h=vals[-1]
        for size in (1,2,3,4,5):
            for theta in (.125,1.):
                mean_excess=0.
                mean_error=0.
                for seq in product(range(3),repeat=size):
                    p=np.prod(prob[list(seq)])
                    mat=sum(mats[i] for i in seq)
                    mean_excess+=p*matrix_excess(mat*theta)
                    b=vec[:,-2:]/np.sqrt(vals[-2:])
                    whitened=b.T@mat@b/size
                    mean_error+=p*np.linalg.norm(whitened-np.eye(2))**2
                    cnt["independent_words"]+=1
                assert mean_excess<=((1+h*expm1(theta))**size-1)/h+1.e-10
                assert mean_error<=2/(size*vals[-2])+1.e-9
                cnt["expectation_bounds"]+=1


def constants(cnt):
    assert 1.25/8-expm1(.125)>.02
    assert .002-.0004*expm1(1)>.001
    assert exp(-8)<.0004
    assert .81**(256/255)*exp(-1/255)>.80
    assert 1-(5/64+.002/.9)/.43>.81
    for L in range(32,5001):
        # Evaluate the logarithm to avoid huge intermediate values.
        assert log(5000)+L-.001*1.e6*(1+L)<log(.001)
        assert log(1+L)+L<2*L
        cnt["scale_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    trace_checks(cnt)
    constants(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite tests of the concentration estimates only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

