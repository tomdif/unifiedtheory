"""Exact octahedral minor, quaternion Cayley changes and derivative chain rules."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
import sympy as sp
from wilson_target_rotation_tests import inv,mul,unit,cayley,norm


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_octahedron_tests.json"


EDGES=np.array([(i,j) for i,j in combinations(range(6),2) if i%3!=j%3])
INC=np.eye(6,dtype=int)[EDGES[:,0]]-np.eye(6,dtype=int)[EDGES[:,1]]
SEL=np.array([4,7,8]+list(range(9,18)))


def rows(a):
    return (INC[:,:,None]*a[:,None,:]).reshape(12,18)


def integer_minor(cnt):
    w=np.vstack([np.eye(3,dtype=int),-np.eye(3,dtype=int)])
    M=sp.Matrix(rows(INC@w)[:,SEL].tolist())
    assert M.det(method="bareiss")==16
    cnt["integer_minor"]+=1


def hol(X,A):
    return mul(mul(X[EDGES[:,0]],A),inv(X[EDGES[:,1]]))


def test(rng,h,case,cnt):
    X=unit(rng.normal(size=(6,4)))
    H=unit(rng.normal(size=(12,4)))
    if case==0:
        H[:,0]=0.
        H=unit(H)
    if case==1:
        H=cayley(rng.normal(size=(12,3))*h)
    if case==2:
        H=np.tile([1.,0.,0.,0.],(12,1))
    A=mul(mul(inv(X[EDGES[:,0]]),H),X[EDGES[:,1]])
    assert np.max(abs(hol(X,A)-H))<1.e-12
    z=rng.normal(size=(12,3))/12
    Hn=mul(cayley(z*h),H)
    An=mul(mul(inv(X[EDGES[:,0]]),Hn),X[EDGES[:,1]])
    a=H[:,1:]
    c=H[:,0:1]
    d=1+.25*h*h*norm(z)**2
    r=(2-d)*a/h+c*z+np.cross(z,a)
    assert np.max(abs(Hn[:,1:]*d/h-r))<3.e-12
    for x,u in zip(a,c):
        l,m,n=x
        cross=np.array([[0,-n,m],[n,0,-l],[-m,l,0]])
        L=np.column_stack([x/h,u[0]*np.eye(3)-cross])
        assert np.max(abs(L@L.T-np.eye(3)-(h**(-2)-1)*np.outer(x,x)))<1.e-9
        cnt["row_coefficient_grams"]+=1
    M=rows(Hn[:,1:]/h)[:,SEL]
    N=rows(r)[:,SEL]
    assert np.max(abs(d*M-N))<1.e-11
    assert np.allclose(np.linalg.det(M)*np.prod(d),np.linalg.det(N),atol=1.e-9,rtol=1.e-9)
    cnt["determinant_clearing"]+=1

    # Outer link product An stays fixed under this derivative.
    y=rng.normal(size=(6,3))
    eps=3.e-6
    plus=hol(mul(cayley(eps*h*y),X),An)
    minus=hol(mul(cayley(-eps*h*y),X),An)
    jac=rows(Hn[:,1:]/h)
    dp=(minus[:,0]-plus[:,0])/(2*h*h*eps)
    assert np.max(abs(jac@y.ravel()-dp))<5.e-7
    coeff=rng.normal(size=12)
    T=lambda q:(1.-q[:,0])
    F=lambda t:coeff@t+2*t[2]*t[3]**2
    D=coeff.copy()
    D[2]+=2*T(Hn)[3]**2
    D[3]+=4*T(Hn)[2]*T(Hn)[3]
    change=(F(T(plus))-F(T(minus)))/(2*eps)
    assert abs(change-h*h*D@jac@y.ravel())<1.e-7
    cnt["chain_rules"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(70807)
    integer_minor(cnt)
    for h in [1.,.4,.2,.06,.02]:
        for i in range(20):
            test(rng,h,i%4,cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

