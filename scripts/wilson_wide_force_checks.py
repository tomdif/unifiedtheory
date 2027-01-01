"""Test the scaled log derivative and gauge restoration on open SU(2) cubes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_chart_row_checks import grid

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_wide_force_checks.json"


def hat(a):
    x,y,z=a.T
    o=np.zeros_like(x)
    return np.array([[o,-z,y],[z,o,-x],[-y,x,o]]).transpose(2,0,1)


def block(T):
    n=len(T)
    return (np.eye(n)[:,:,None,None]*T[:,None]).transpose(0,2,1,3).reshape(3*n,3*n)


def mul(x,y):
    t,u=x[:,:1],x[:,1:]
    s,v=y[:,:1],y[:,1:]
    return np.hstack((s*t-(u*v).sum(axis=1,keepdims=True),t*v+s*u+np.cross(u,v)))


def expq(x):
    m=np.linalg.norm(x,axis=1,keepdims=True)
    return np.hstack((np.cos(m),x*np.sinc(m/np.pi)))


def logq(q):
    v=q[:,1:]
    m=np.linalg.norm(v,axis=1,keepdims=True)
    return v*(np.arctan2(m,q[:,:1])/m)


def check(cnt,rng,shape):
    _,D,d,c,J,P,T=grid(shape)
    m,n=D.shape
    E=np.eye(3)
    J3=np.kron(J,E)
    P3=np.kron(P,E)
    tail=np.kron(np.maximum(0,-D),E)
    head=np.kron(np.maximum(0,D),E)
    assert not (c@d).any()
    a=P@rng.normal(size=(m,3))*.65
    A=block(hat(a))
    identity=np.eye(3*m)
    root=rng.integers(n)
    def atroot(Z):
        return np.tile(Z[3*root:3*root+3],(m,1))
    first=-A@(identity+(tail+head)@J3)
    z1=J3@first
    rooted=P3@first+2*A@atroot(J3)
    # A linear combination of actual curl rows, with perpendicular correction.
    u=E[2]
    v=(T@rng.normal(size=d.shape[0]))[:,None]*u
    w=d.T@np.cross(u,rng.normal(size=(len(d),3)))
    assert np.max(abs(J@v))+np.max(abs(J@w))<2e-13
    assert np.max(abs(w@u))<1e-13
    assert np.linalg.norm(J@rng.normal(size=(m,3)))>.1
    cnt['transverse_insertions']+=1
    prev=None
    for g in (1/12,1/24,1/48,1/96,1/192):
        x=g*a
        r=np.linalg.norm(x,axis=1)
        X=hat(x)
        mid=block(E+((1-r/np.tan(r))/r**2)[:,None,None]*(X@X))
        left=mid-g*A
        right=mid+g*A
        N=left@tail-right@head
        constraint=np.kron(np.ones((n,n))/n,E)-J3@N
        Z=np.linalg.solve(constraint,J3@left)
        raw=left+N@Z
        rootD=raw+2*g*A@atroot(Z)
        assert np.max(abs(J3@raw))+np.max(abs(J3@rootD))<2e-13
        assert np.max(abs(Z.reshape(n,3,-1).sum(axis=0)))<1e-12
        test=(v+g*w).reshape(-1)
        zet=Z@test
        assert np.linalg.norm(zet)<10*g
        errors=np.array([np.linalg.norm(Z-J3-g*z1),
                         np.linalg.norm(rootD-P3-g*rooted),
                         np.linalg.norm(zet-g*z1@v.reshape(-1))])
        assert np.max(errors)<50*g*g
        if prev is not None:
            assert np.all((prev/errors>3.4)&(prev/errors<4.6))
            cnt['halving_ratios']+=len(errors)
        prev=errors
        # Differentiate the full quaternion product directly, with the
        # instantaneous restoring velocity, including subtraction at root.
        for h in [test,rng.normal(size=3*m),identity[rng.integers(3*m)]]:
            z=Z@h
            t=g*(tail@z-atroot(Z)@h).reshape(-1,3)
            f=g*(head@z-atroot(Z)@h).reshape(-1,3)
            def restored(e):
                return logq(mul(mul(expq(e*t),expq(e*g*h.reshape(-1,3))),
                                mul(expq(x),expq(-e*f))))/g
            eps=2e-5
            diff=(restored(eps)-restored(-eps))/(2*eps)
            assert np.max(abs(diff.reshape(-1)-rootD@h))<2e-9
            cnt['quaternion_differentials']+=1
        for j in range(m):
            M=(Z[3*np.argmin(D[j]):3*np.argmin(D[j])+3]-
               Z[3*root:3*root+3])[:,3*j:3*j+3]
            # Trace with a color bracket kills the scalar block.
            scalar=J[np.argmin(D[j]),j]-J[root,j]
            assert np.linalg.norm(np.cross(scalar*E,E).sum(axis=0))<1e-15
            assert np.linalg.norm(np.cross(M.T,E).sum(axis=0))<10*g
            cnt['trace_terms']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(94328)
    for shape in [(2,2,2),(2,2,2,2),(3,2,3,2)]:
        check(cnt,rng,shape)
    s=json.dumps({"counts":cnt, "scope":"finite linear solves, quaternion derivatives and Taylor scaling only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

