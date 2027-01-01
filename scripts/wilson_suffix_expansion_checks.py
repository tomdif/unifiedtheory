"""Test the mixed path Taylor coefficient, prefix cancellation and two-frame rotations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_second_price_checks import exp, inv, rot, qmul, skew
from wilson_path_insertion_checks import normalize, path

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_suffix_expansion_checks.json"


def piece(v,j,u,s):
    # Return the g, t and g*t coefficients of the logarithm of a
    # clock followed by a normalized midpoint in direction s.
    # Through mixed degree the normalized mean averages the two logs.
    paths=([[0,1],[0,2,3,-4]] if s>0 else [[0,-1],[0,4,-3,-2]])
    X=np.zeros((3,3))
    for word in paths:
        a,c,d=np.zeros((3,3))
        for k in word:
            sign=1 if k>=0 else -1
            p=sign*v[abs(k)]
            q=sign*u*(abs(k)==j)
            # A negative occurrence inverts the whole perturbed link.
            d+=np.cross(a,q)+np.cross(c,p)+sign*np.cross(q,p)
            a+=p
            c+=q
        X+=.5*np.array([a,c,d])
    return X


def mixed(a,c,d,z):
    A,C=skew(a),skew(c)
    return 2*(skew(d)+A@C+C@A)+4*C@skew(z)


def test(cnt,rng):
    for s in (-1,1):
        for j in range(5):
            for _ in range(8):
                v=rng.normal(size=(5,3))*.4
                z=rng.normal(size=3)*.7
                pr=rng.normal(size=3)*.5
                u=normalize(rng.normal(size=3))
                a,c,d=piece(v,j,u,s)
                assert np.linalg.norm(skew(c)@u)<1e-14
                coeff=mixed(a,c,d,z)@u
                v2=rng.normal(size=(5,3))*.6
                z2=rng.normal(size=3)
                A,C,D=piece(v2,j,u,s)
                total=mixed(*piece(v+v2,j,u,s),z+z2)
                assert np.linalg.norm(total-mixed(a,c,d,z)-mixed(A,C,D,z2))<3e-14
                cnt["linear_identities"]+=1
                for g in (1/20,1/45,1/100,1/230):
                    U=exp(g*v)
                    def phi(t):
                        W=U.copy()
                        W[j]=qmul(exp(t*u),U[j])
                        return rot(path(W,s))
                    h=3e-5
                    J=(phi(-2*h)-8*phi(-h)+8*phi(h)-phi(2*h))/(12*h)
                    raw=g*J@rot(exp(g*z))@u
                    assert np.linalg.norm(raw-g*g*coeff)<120*g**3
                    theta=g**.4
                    prefix=rot(exp(theta*pr))
                    assert np.linalg.norm((prefix-np.eye(3))@raw)<60*theta*g*g
                    cnt["mixed_path_checks"]+=1

def endpoint(cnt,rng):
    for _ in range(30):
        r,a,b=rng.uniform(-1,1,size=(3,3))
        u=normalize(rng.normal(size=3))
        const=2*np.cross(np.cross(a-b,u),u)
        for n in (1,3,7):
            for g in (1/120,1/320,1/900):
                theta=g**.4
                P=rot(exp(theta*r))
                d=n*g
                Pe=rot(exp(-d*b))@P@rot(exp(d*a))
                val=np.cross(Pe@u,P@u)
                assert np.linalg.norm(val-np.cross((Pe-P)@u,P@u))<3e-15
                assert np.linalg.norm(val-d*const)<60*(d*theta+d*d)
                approx=np.eye(3)+2*d*skew(a-b)
                assert np.linalg.norm(Pe@P.T-approx)<60*(d*theta+d*d)
                cnt["two_frame_tests"]+=1
                if np.linalg.norm(const)>.3:
                    assert np.linalg.norm((Pe@P.T-np.eye(3))@u)>.01*d or theta>.06


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(323332)
    test(cnt,rng)
    endpoint(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"Finite quaternion products and mixed derivative checks in double precision."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

