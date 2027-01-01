"""Check ordered eigenvalues under a spatial tilt and the two spectator updates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_spatial_interpolation_checks.json"

def spectra(cnt):
    rng=np.random.default_rng(52882613)
    for n in [2,4,7,14,21]:
        for sweep in range(80):
            # Each nonzero kernel is a Gram form, possibly rectangular.
            m=n+3
            C=rng.standard_normal((m,n))+1j*rng.standard_normal((m,n))
            S=rng.uniform(-2.25,2.25,m)
            if sweep%4==0:
                C[:,1]=0
            elif sweep%4==1:
                C=np.linalg.qr(C)[0]
                C*=np.exp(-S/2)[:,None]
            elif sweep%4==2:
                C[:,1]=C[:,0]+1.e-6*C[:,1]
            def levels(a):
                w=C*np.exp((a/2)*S)[:,None]
                return np.maximum(np.linalg.eigvalsh(w.conj().T@w)[::-1],0)
            lo=levels(1.)
            hi=levels(1.6)
            for theta in [0.,.005,.04,.22,.5,.83,1.]:
                z=levels(1.+theta*.6)
                assert np.all(z <= lo**(1-theta)*hi[0]**theta+1.e-11*hi[0])
                cnt["ordered individual eigenvalues"]+=n
                if theta<=.5:
                    # Exact endpoint scale avoids any monotonicity assumption here.
                    x=lo[1:]/lo[0]
                    p=(lo[0]**(1-theta)*hi[0]**theta/z[0])**4
                    bound=p*np.sum(x**4)**(1-2*theta)*np.sum(x**2)**(2*theta)
                    assert np.sum((z[1:]/z[0])**4)<=bound+1.e-10
                    cnt["fourth moment inequalities"]+=1


def spectator(cnt):
    rng=np.random.default_rng(8998191)
    for s in range(6000):
        n=2+s%11
        # coordinatewise smaller or averaged twist spectrum implies all
        # the needed comparisons at powers >=1, including the early clock.
        a=np.r_[1., np.sort(rng.uniform(0.,.9,n-1))[::-1]]
        b=a*rng.uniform(.9,1.,n)
        if s%2==0:
            t=rng.uniform(.0,.2)
            b=(1-t)*b+t*np.roll(b,1)
        b=np.sort(b)[::-1]
        e=sum(a[1:]**4)
        H=sum(a[1:]**2)
        U=sum(a[1:]**6)
        p=.5*(1-sum(b**6)/(1+U))
        d=1-b[0]**6
        D=1-((1-2*p)/(1+e))**3
        assert d<=D+1.e-12
        assert all(sum(b**k)<=sum(a**k)+1.e-12 for k in [2,4,6,12])
        assert U+1.e-14>=e*e/H
        for _ in range(12):
            D=min(D,2*p-(1-2*p)*e*e/H+(e+1-(1-D)**(2/3))**1.5)
            assert d<=D+1.e-12
            cnt["spectator updates with retained second moment"]+=1
        for v in [1.,7/6,1.5,2.,4.,8.]:
            z=sum(a**(6*v))
            P=.5*(1-sum(b**(6*v))/z)
            assert P<=.5*(1-(1-D)**v/z)+1.e-12
            cnt["spectator final inequalities"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    spectra(cnt)
    spectator(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite matrix tests, not Wilson integral bounds"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

