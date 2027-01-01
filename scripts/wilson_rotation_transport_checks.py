"""Finite Gaussian derivative of a weighted rotation and error margins."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rotation_transport_checks.json"


def gaussian(cnt):
    # Two or four sites, three colors and a color-invariant quadratic interaction.
    rng=np.random.default_rng(752244)
    J0=np.array([[0.,-2.,0.],[2.,0.,0.],[0.,0.,0.]])
    for d in (2,4):
        def col(z):
            return np.kron(z,np.eye(3))
        J=np.kron(np.eye(d),J0)
        I=np.eye(3*d)
        for _ in range(30):
            O=np.linalg.qr(rng.normal(size=(d,d)))[0]
            h=rng.uniform(.3,3,size=d)
            u=rng.uniform(.2,.8,size=d)
            v=rng.uniform(.15,.95,size=d)
            H=col((O*h)@O.T)
            C=col((O*(u/h))@O.T)
            K=col(O*np.sqrt(v/h))
            dot=K@K.T
            M=I-C@H
            E=rng.normal(size=(d,d))
            U=col(E@E.T/4+np.eye(d)/10)
            G=np.linalg.inv(H+U)
            F1=np.linalg.inv(I+U@C)@U
            T=np.linalg.inv(I+U@C)
            dT=-F1@dot@T
            assert np.max(abs(F1-F1.T))<2e-13
            assert np.max(abs(T@U-F1))<2e-13
            R=J@col(np.diag(rng.uniform(size=d)))
            Rp=J@col(np.diag(rng.normal(size=d)))
            Y=J@col(np.diag(rng.uniform(size=d)))
            D=R@K-K@Y
            B=K@Y@K.T
            assert np.max(abs(B+B.T))<2e-13
            assert np.max(abs(B+D@K.T-R@dot))<2e-13
            # E[Y_s a^t]=M G, E[rho_s a^t]=K^t H G.
            direct=dT.T@R@M@G+T.T@(Rp@M@G-R@dot@H@G)
            velocity=(Rp+R@dot@F1-dot@F1@R-D@K.T@F1)@M@G-D@K.T@H@G
            curvature=T.T@B@T
            pred=T.T@velocity-curvature
            assert np.max(abs(pred-direct))<1e-12
            cnt["rotation_matrix_entries"]+=direct.size
            for A in (rng.normal(size=G.shape),np.eye(3*d),curvature):
                left=np.sum(A*direct)
                right=np.sum(A*(T.T@velocity))-.5*np.sum((A-A.T)*curvature)
                assert abs(left-right)<1e-11
                cnt["linear_one_forms"]+=1
                if abs(np.sum(A*(T.T@D@K.T@H@G)))>1e-7:
                    cnt["column_term_required"]+=1
                if abs(np.sum(A*curvature))>1e-7:
                    cnt["curl_required"]+=1
    assert cnt["column_term_required"]>=60
    assert cnt["curl_required"]>=60

def margins(cnt):
    for i in range(1,10001):
        z=F(5,100000)*600*(i+1)
        assert z-i+F(2*i+1,10)<=-F(3*i,5)
        assert z-i+F(2*i+6,10)<=-F(3*i,4)+F(7,10)
        cnt["coefficient_allowances"]+=2
    for n in range(1,24):
        t=F(6*n)
        for j in range(401):
            v=F(j,3)
            assert (v/(v+t))**2<=F(14,6)*v/(v+14*n)
            cnt["resolvent_ratios"]+=1
    for r,m in product(range(0,600),range(1,31)):
        w=(np.hypot(m,r)-(m-1))**2
        assert 1-1e-9<=w<=1+r*r+1e-9
        assert 1+r*r<=4*m*m*w
        cnt["weight_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    gaussian(cnt)
    margins(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite real Gaussian calculations in floating point and scalar allowance checks only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

