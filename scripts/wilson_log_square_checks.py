"""Check the derivative of the entire corrected velocity, the trace and the log projector."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_second_price_checks import system, exp, linearization, skew, block, rot
from wilson_comparable_force_checks import incidence

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_log_square_checks.json"


def check(cnt,rng,root):
    sys=system(2,rng)
    vs,fs,D,d,J,P,A,heads,tails,cells=sys
    d2,C1,C3,lap=incidence(sys)
    G=np.linalg.inv(lap)
    beta=d.T@G
    E=np.eye(3)
    m=len(A)
    q=beta@beta.T
    K=d.T@d
    assert np.max(abs(q@K-P))<1e-13
    assert np.max(abs(K@q-P))<1e-13
    assert np.max(abs(q+q.T-q.T@K@q-q))<1e-13
    for _ in range(8):
        h=beta@rng.normal(size=beta.T.shape)
        cost=q-(h+h.T-h.T@K@h)
        diff=d@(h-q)
        assert np.max(abs(cost-diff.T@diff))<2e-12
        cnt['log_square_projectors']+=1

    f=rng.integers(len(fs))
    C=np.einsum('e,eik->ik',beta[:,f],C1)+np.einsum('c,cik->ik',(d2@G)[:,f],C3)
    u=E[rng.integers(3)]
    W=np.kron(beta@C,skew(u))
    w=(W@A.ravel()).reshape(m,3)
    v=beta[:,f,None]*u
    assert np.max(abs(w@u))<1e-14
    assert np.max(abs(D.T@w))<1e-14
    J3=np.kron(J,E)
    P3=np.kron(P,E)
    def at(z,i):
        return z.reshape(len(J),3,-1)[i].reshape(-1,3*m)
    def rootmap(z):
        return np.tile(at(z,root),(m,1))
    B=-block(skew(A))@(np.eye(3*m)+at(J3,tails)+at(J3,heads))
    Z1=J3@B
    first=P3@B+2*block(skew(A))@rootmap(J3)
    def rotate(z):
        return 2*(at(z,tails)-rootmap(z))
    M=block(skew(v))@(rotate(J3)+np.eye(3*m))+W@P3
    L=(block(skew(w))@(rotate(J3)+np.eye(3*m))+
       block(skew(v))@rotate(Z1)+W@first)
    prev=None
    for g in (1/25,1/50,1/100,1/200):
        z,da,_=linearization(A,D,exp(g*A),g)
        z=z.reshape(-1,3*m)
        da=da.reshape(3*m,-1)+2*g*block(skew(A))@rootmap(z)
        corrected=v+g*w
        N=block(skew(corrected))@(rotate(z)+np.eye(3*m))+W@da
        # Trace of the square is not the squared matrix norm.
        assert abs(np.trace(N@N)-np.sum(N*N))>1e-4
        errors=np.array([np.linalg.norm(z-J3-g*Z1),
            np.linalg.norm(da-P3-g*first),np.linalg.norm(N-M-g*L),
            abs(np.trace(N@N)-np.trace(M@M)-2*g*np.trace(M@L))])
        if prev is not None:
            assert np.all((prev/errors>3.25)&(prev/errors<4.75)),prev/errors
            cnt['trace_and_derivative_ratios']+=4
        prev=errors
        h=rng.normal(size=3*m)
        omega=(rotate(z)@h).reshape(m,3)/2
        def tangent(t):
            moved=corrected+t*(W@da@h).reshape(m,3)
            # Transport back to raw coordinates and project ambient
            # derivative at the base link, in its right-translated frame.
            return np.einsum('jab,jb->ja',rot(exp(-t*omega)),moved)
        dt=1e-6
        derivative=(tangent(dt)-tangent(-dt))/(2*dt)+np.cross(corrected,h.reshape(m,3))
        assert np.max(abs(N@h-derivative.ravel()))<3e-9
        cnt['moving_tangent_coordinates']+=3*m
        cnt['nonsymmetric_trace_controls']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(51398)
    for o in (0,5,9,15):
        check(cnt,rng,o)
    s=json.dumps({"counts":cnt, "scope":"finite inverse curl, rooted moving velocity and connection calculations only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

