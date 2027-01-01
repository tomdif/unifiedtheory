"""Check the charged determinant, momentum shift and marked trace through second order."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_flat_shift_checks.json"


pairs=list(combinations(range(4),2))


def curl(d):
    a=np.zeros((6,4),complex)
    for i,(m,n) in enumerate(pairs):
        a[i,m]=-d[n]
        a[i,n]=d[m]
    return a


def gram(V,k):
    return sum(V[i].conj().T@V[k-i] for i in range(k+1))


def symbols(p,h,cnt):
    # h=charged signed background. q=p+2*g*h.
    ep=np.exp(1j*p)
    d=ep-1
    l=np.vdot(d,d).real
    P=np.eye(4)-np.outer(d,d.conj())/l
    C=P/l
    D=[d,2j*h*ep,-2*h*h*ep]
    R=[np.ones(4),1j*h,-(2/3)*h*h]
    # Use endpoint form H*D+A*S, independent of the q-shift formula.
    B=[d,1j*h*(ep+1),-h*h*d/3]
    V=[]
    for j in range(3):
        got=sum(B[i]*R[j-i] for i in range(j+1))
        assert np.linalg.norm(got-D[j])<1e-12
        V.append(sum(curl(D[i])*R[j-i] for i in range(j+1)))
        cnt["endpoint_polynomial_coefficients"]+=4
    H=[gram(V,j) for j in range(3)]
    assert np.linalg.norm(C@H[0]-P)<2e-13
    haar=sum(h*h)/6
    m1,m2=[np.vdot(d,b)/l for b in B[1:]]
    ghost=-(m2-.5*m1**2).real
    c1=C@H[1]
    quadratic=.5*np.trace(C@H[2]-.5*(c1@c1)).real
    sing1=4*h*np.sin(p)
    sing2=4*h*h*np.cos(p)
    l1,l2=sing1.sum(),sing2.sum()
    shifted=l2/l-.5*(l1/l)**2
    assert abs(haar+ghost+quadratic-shifted)<1e-11*(1+abs(shifted))
    cnt["charged_log_determinant"]+=1
    if abs(ghost)>.05 and abs(haar)>.05:
        assert abs(quadratic+ghost-shifted)>.049
        assert abs(quadratic+haar-shifted)>.049
        cnt["omitted_jacobian_controls"]+=2
    propagators=[C,-c1@C,(c1@c1-C@H[2])@C]
    for m,(mu,nu) in enumerate(pairs):
        Y=[v[m:m+1] for v in V]
        obs=sum(np.trace(gram(Y,j)@propagators[2-j]) for j in range(3))
        ids=[mu,nu]
        n=np.vdot(d[ids],d[ids]).real
        n1,n2=sing1[ids].sum(),sing2[ids].sum()
        want=n2/l-n1*l1/l**2+n*(l1*l1/l**3-l2/l**2)
        assert abs(obs-want)<3e-11*(1+abs(want))
        cnt["oriented_second_coefficients"]+=1

def finite(p,h,g,cnt):
    d=np.exp(1j*p)-1
    q=p+2*g*h
    w=np.exp(1j*q)-1
    l=np.vdot(d,d).real
    u=np.vdot(w,w).real
    R=np.exp(1j*g*h)*np.sinc(g*h/np.pi)
    E=np.linalg.qr(d[:,None],mode="complete")[0][:,1:]
    m=np.vdot(d,w/R)/l
    V=(curl(w)*R)@E
    H=V.conj().T@V
    obs=.5*np.linalg.slogdet(H/l)[1]-np.log(abs(m))-np.log(abs(R)).sum()
    assert abs(obs-np.log(u/l))<1e-11
    orient=np.diag(V@np.linalg.solve(H,V.conj().T))
    wanted=np.array([np.sum(abs(w[[i,j]])**2)/u for i,j in pairs])
    assert np.linalg.norm(orient-wanted)<4e-11
    cnt["finite_shift_nonzero_background"]+=1
    cnt["finite_face_ratios"]+=6


def torus(cnt):
    # Midpoint grid, one charged direction. Tending to zero is a
    # diagnostic of the momentum integral, not its proof.
    last=None
    for n in (4,8,16,32):
        b=2*np.pi*((np.arange(n)+.5)/n-.5)
        x,y,z,w=np.meshgrid(2-2*np.cos(b),*[2-2*np.cos(b)]*3,indexing='ij',sparse=True)
        sine=4*np.sin(b)[:,None,None,None]
        cosine=4*np.cos(b)[:,None,None,None]
        l=x+y+z+w
        a=cosine/l-.5*(sine/l)**2
        c=cosine/l-(sine/l)**2+(x+y)*(sine**2/l**3-cosine/l**2)
        err=np.abs([np.mean(a),np.mean(c)])
        assert max(err)*n*n<6
        if last is not None:
            assert np.all(err<last*.48),(n,err,last)
        last=err
        cnt["midpoint_torus_modes"]+=n**4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(13454)
    for _ in range(100):
        p=rng.uniform(-np.pi,np.pi,4)
        h=rng.normal(size=4)
        symbols(p,h,cnt)
        finite(p,h,.23,cnt)
    torus(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite Fourier modes in double precision, with midpoint integration diagnostics."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

