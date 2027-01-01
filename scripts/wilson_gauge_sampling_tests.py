"""Polar frame, curl reconstruction and energy saturation diagnostics."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.spatial.transform import Rotation

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_gauge_sampling_tests.json"


def polar_tests(cnt):
    rng=np.random.default_rng(290501)
    for _ in range(250):
        a=Rotation.random(4,random_state=rng).as_matrix()
        M=(a[0]+.3*a[1])/1.3
        N=(a[2]+.2*a[3])/1.2
        u,s,v=np.linalg.svd(M)
        p=u@v
        w,t,z=np.linalg.svd(N)
        r=w@z
        assert np.linalg.det(p)>0 and np.linalg.det(r)>0
        assert np.linalg.norm(M-N)+1.e-13>=min(min(s),min(t))*np.linalg.norm(p-r)
        # The lift is fixed relative to the nearest member of the coordinate tree.
        q=Rotation.from_matrix(a[0].T@p).as_quat()
        assert q[-1]>0
        assert abs(np.linalg.norm(p-a[0])**2-8*np.sum(q[:3]**2))<1e-12
        cnt["polar_pairs_and_lifts"]+=1


def curl_test(cnt):
    rng=np.random.default_rng(984703)
    for d in (3,4):
        for n in (3,4,6,9):
            x=rng.normal(size=(d,3)+(n,)*d)
            axes=tuple(range(2,d+2))
            z=np.fft.fftn(x,axes=axes,norm="ortho")
            g=np.exp((2j*np.pi/n)*np.indices((n,)*d))[:,None]-1
            w=np.sum(abs(g)**2,axis=0)
            a=z-g*np.sum(g.conj()*z,axis=0)/np.where(w>0,w,1.)
            a*=w>0
            b=np.fft.ifftn(a,axes=axes,norm="ortho").real
            D=lambda f,i: np.roll(f,-1,axis=i+1)-f
            Dt=lambda f,i: np.roll(f,1,axis=i+1)-f
            Z=np.array([[D(b[j],i)-D(b[i],j) for j in range(d)] for i in range(d)])
            y=np.array([sum(Dt(Z[i,j],i) for i in range(d)) for j in range(d)])
            def op(t):
                return sum(np.roll(t,-1,axis=i+2)+np.roll(t,1,axis=i+2)-2*t for i in range(d))
            assert np.max(abs(y+op(b)))<1e-11
            Xk=0.
            for k in range(1,25):
                Xk=Xk+y/16
                y+=op(y)/16
                diff=np.fft.fftn(b-Xk,axes=axes,norm="ortho")
                assert np.linalg.norm(diff-(1-w/16)**k*a)<1.e-10
                cnt["finite_filter_residuals"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    polar_tests(cnt)
    curl_test(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

