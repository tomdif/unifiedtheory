"""Rooted Haar Jacobian and cyclic force derivatives on small four-dimensional cubes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_chart_row_checks import grid
from wilson_second_price_checks import exp, skew, rot, block

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_transverse_score_checks.json"


def score(shape,cnt,rng):
    _,D,d,_,J,P,T=grid(shape)
    n=len(D)
    nv=len(J)
    a=P@rng.normal(size=(n,3))*.55
    w=P@rng.normal(size=a.shape)*.3
    A=block(skew(a))
    dA=block(skew(w))
    J3=np.kron(J,np.eye(3))
    grad=np.kron(D,np.eye(3))
    total=np.abs(grad)
    root=np.arange(3,3*nv)
    E=np.linalg.qr(grad[:,root],mode='complete')[0][:,3*(nv-1):]
    base=np.linalg.slogdet(np.column_stack([E,grad[:,root]]))[1]
    assert np.max(abs(grad.T@E))<3e-12

    def field(x,g):
        t=np.linalg.norm(x,axis=1)*g
        U=exp(x*g)
        W=skew(x*g)
        H=np.eye(3)+(W@W)*((1-t/np.tan(t))/(t*t))[:,None,None]
        chain=block(H-W)
        C=block(H)-np.eye(3*n)
        B=(C@grad+block(W)@total)
        Z=block(rot(U))@np.maximum(grad,0)+np.minimum(grad,0)
        assert np.max(abs(chain@Z-grad-B))<2e-13
        det=np.linalg.slogdet(np.eye(3*nv)+J3@B)
        assert det[0]==1
        return chain,B,Z,det[1]

    for g in (.22,.11,.055,.0275):
        chain,Q,Z,f=field(a,g)
        jac=np.linalg.slogdet(np.column_stack([np.linalg.solve(chain,E),Z[:,root]]))[1]-base
        direct=np.sum(2*np.log(np.sinc(g*np.linalg.norm(a,axis=1)/np.pi)))
        assert abs(jac-direct-f)<3e-11
        assert np.max(abs((J3@Q).reshape(3*nv,nv,3).sum(axis=1)))<2e-13
        cnt["rooted_chart_jacobians"]+=1
        h=1e-5
        q1,f1=field(a+h*w,g)[1::2]
        q2,f2=field(a-h*w,g)[1::2]
        fp=-np.trace(np.linalg.solve(np.eye(3*nv)+J3@Q,J3@(q1-q2)/(2*h)))
        assert abs(fp+(f1-f2)/(2*h))<4e-9
        cnt["directional_force_checks"]+=1

    # Full Taylor coefficients of Q from r*cot r. Here A is skew, so
    # the fourth coefficient is -A^4/45 on the orthogonal plane.
    Q1=A@total
    Q2=A@A@grad/3
    Q4=-np.linalg.matrix_power(A,4)@grad/45
    dQ1=dA@total
    dQ2=(dA@A+A@dA)@grad/3
    dQ4=-sum(np.linalg.matrix_power(A,j)@dA@np.linalg.matrix_power(A,3-j)
             for j in range(4))@grad/45
    mats={1:J3@Q1,2:J3@Q2,4:J3@Q4}
    dmats={1:J3@dQ1,2:J3@dQ2,4:J3@dQ4}
    inv=[np.eye(3*nv)]
    coeff=[]
    for k in range(1,5):
        inv.append(-sum(mats[i]@inv[k-i] for i in mats if i<=k))
        coeff.append(-np.trace(sum(inv[k-i]@dmats[i] for i in dmats if i<=k)))
    assert abs(coeff[0])<1e-13
    assert abs(coeff[1]+np.trace(J3@dQ2)-np.trace(mats[1]@dmats[1]))<1e-13
    errors=[]
    for g in (.18,.09,.045):
        # Differentiate the analytic Q using the exact expression for
        # r*cot r on the orthogonal plane.
        t=g*np.linalg.norm(a,axis=1)
        dt=g*g*np.sum(a*w,axis=1)/t
        j=(1-t/np.tan(t))/(t*t)
        dj=(-1/np.tan(t)+t/np.sin(t)**2)/t**2-2*j/t
        X=skew(a*g)
        W=skew(w*g)
        dH=(dj*dt)[:,None,None]*(X@X)+j[:,None,None]*(W@X+X@W)
        dQ=block(dH)@grad+block(W)@total
        Q=field(a,g)[1]
        exact=-np.trace(np.linalg.solve(np.eye(3*nv)+J3@Q,J3@dQ))
        errors.append(abs(exact-sum(c*g**(i+1) for i,c in enumerate(coeff))))
    assert np.max(np.array(errors[1:])/errors[:-1])<.08,errors
    cnt["quartic_force_halvings"]+=2


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(86857)
    for shape in ((2,2,2,2),(3,2,2,2),(2,3,3,2)):
        score(shape,cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"Finite Haar density and determinant derivatives in double precision."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

