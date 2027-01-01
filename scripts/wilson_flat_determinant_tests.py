"""Direct quaternion face Hessians, channel determinants, and loop trace cancellations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_flat_determinant_tests.json"


def qm(x,y):
    return np.r_[x[0]*y[0]-np.dot(x[1:],y[1:]),
                 x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])]


def ex(v):
    t=np.linalg.norm(v)
    return np.r_[np.cos(t),np.sinc(t/np.pi)*v]


def direct(p,c,t):
    # Compute each first variation by the actual SU(2) plaquette word.
    # The Hessian at a flat word is the real Gram of these variations.
    faces=list(combinations(range(4),2))
    deriv=np.zeros((6,4),complex)
    def link(i,increment):
        return ex(np.array([increment.real,increment.imag,t*c[i]]))
    conj=np.array([1,-1,-1,-1])
    for b,(i,j) in enumerate(faces):
        def face(v):
            a=link(i,v[i])
            y=link(j,np.exp(1j*p[i])*v[j])
            z=link(i,np.exp(1j*p[j])*v[i])
            r=link(j,v[j])
            return qm(qm(a,y),qm(z*conj,r*conj))
        assert np.linalg.norm(face(np.zeros(4))-np.array([1,0,0,0]))<1e-12
        for k in (i,j):
            e=np.eye(4)[k]
            q=2.**-13
            w=(8*(face(q*e)-face(-q*e))-(face(2*q*e)-face(-2*q*e)))/(12*q)
            assert abs(w[0])+abs(w[3])<1e-10
            deriv[b,k]=w[1]+1j*w[2]
    return deriv.conj().T@deriv


def channel(p,c,t):
    g=np.exp(1j*p)-1
    k=np.exp(1j*(p+2*t*c))-1
    L=np.diag(np.exp(1j*t*c)*np.sinc(t*c/np.pi))
    w=np.vdot(g,g).real
    wt=np.vdot(k,k).real
    E=np.linalg.qr(g[:,None],mode="complete")[0][:,1:]
    D=L.conj().T@(wt*np.eye(4)-np.outer(k,k.conj()))@L
    Q=E.conj().T@D@E
    M=np.vdot(g,np.linalg.solve(L,k))/w
    return D,Q,L,M,w,wt


def direct_tests(cnt):
    rng=np.random.default_rng(11045)
    for i in range(48):
        p=rng.uniform(-np.pi,np.pi,4)
        c=rng.normal(size=4)
        t=rng.uniform(-.48,.48)
        D,Q,L,M,w,wt=channel(p,c,t)
        assert np.linalg.norm(D-direct(p,c,t))<1e-10
        assert abs(np.linalg.det(Q)-w*wt**2*abs(np.linalg.det(L)*M)**2)<1e-9
        cnt["direct_quaternion_hessians"]+=1
        cnt["flat_channel_determinants"]+=1


def derivatives(cnt):
    rng=np.random.default_rng(4488)
    for it in range(256):
        p=rng.uniform(-np.pi,np.pi,4)
        c=rng.normal(size=4)
        D,Q,L,M,w,wt=channel(p,c,0.)
        v=2*c
        g=np.exp(1j*p)-1
        dg=1j*v*(g+1)
        ddg=-v**2*(g+1)
        dw=2*np.sum(v*np.sin(p))
        ddw=2*np.sum(v*v*np.cos(p))
        W=w*np.eye(4)-np.outer(g,g.conj())
        Wp=dw*np.eye(4)-np.outer(dg,g.conj())-np.outer(g,dg.conj())
        Wpp=ddw*np.eye(4)-np.outer(ddg,g.conj())-2*np.outer(dg,dg.conj())-np.outer(g,ddg.conj())
        Lp=1j*np.diag(c)
        Lpp=-4/3*np.diag(c*c)
        Dp=Wp-Lp@W+W@Lp
        Dpp=Wpp-2*Lp@Wp+2*Wp@Lp+Lpp@W+W@Lpp-2*Lp@W@Lp
        Mp=np.vdot(g,dg-Lp@g)/w
        Mpp=np.vdot(g,ddg-2*Lp@dg+(2*Lp@Lp-Lpp)@g)/w
        volume=-np.trace(Lpp-Lp@Lp)-Mpp+Mp*Mp
        C=W/w**2
        action=.5*np.trace(C@Dpp-C@Dp@C@Dp)
        assert abs((action+volume).real-ddw/w+(dw/w)**2)<1e-10
        assert abs(volume.imag)<1e-10
        cnt["fourier_second_derivatives"]+=1
        # Directional t derivative via the direct words on a subsample.
        if it<8:
            d=.0009
            Dp1=direct(p,c,d)
            Dm1=direct(p,c,-d)
            Dp2=direct(p,c,2*d)
            Dm2=direct(p,c,-2*d)
            assert np.linalg.norm((8*(Dp1-Dm1)-(Dp2-Dm2))/(12*d)-Dp)<1e-6
            assert np.linalg.norm((16*(Dp1+Dm1)-(Dp2+Dm2)-30*D)/(12*d*d)-Dpp)<1e-5
            cnt["direct_cubic_and_quartic_traces"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    direct_tests(cnt)
    derivatives(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

