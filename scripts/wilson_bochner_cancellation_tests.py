"""Bochner vertical and transverse coefficient diagnostics on finite Fourier grids."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import i0e

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bochner_cancellation_tests.json"


def check(cnt):
    for n in (4,5,7,9,12):
        d=4
        p=np.indices((n,)*4).reshape(4,-1).T[1:]*2*np.pi/n
        g=np.exp(1j*p)-1
        w=(abs(g)**2).sum(axis=1)
        W=w[:,None,None]
        Q=g[:,:,None]*g.conj()[:,None,:]/W
        P=np.eye(4)[None,:,:]-Q
        den=n**4
        for k in range(d):
            B=np.zeros((len(w),d),dtype=complex)
            B[:,k]=2+g[:,k]
            M=-B[:,:,None]*g.conj()[:,None,:]/W
            top=Q@M
            assert np.max(abs(top+top.conj().transpose(0,2,1)))<1.e-11
            color=np.array([[0.,1.,0.],[-1.,0.,0.],[0.,0.,0.]])
            H=np.kron(top[:40],color)
            assert np.max(abs(H-H.conj().transpose(0,2,1)))<1.e-11
            # Conjugation of a full tensor includes transposing the skew
            # color operation. Its square norm is twice the scalar norm.
            V=M-M.conj().transpose(0,2,1)-top
            vertical=2*np.sum(abs(V)**2)
            assert abs(vertical-2*(2*np.sum(abs(M)**2)-np.sum(abs(top)**2)))<1.e-6
            cnt["vertical_projection_fibers"]+=len(w)
            K=np.zeros_like(P)
            K[:,k]=P[:,k]
            Z=g[:,:,None]*P[:,k,None,:]-g[:,k,None,None]*P
            D=-W*K-2*(2+g[:,k,None,None].conj())*Z
            U=-P@(D/W+K)
            goal=(-2j*np.sin(p[:,k])[:,None,None]/W)*P
            assert np.max(abs(U-2*goal))<1.e-11
            cnt["transverse_optimum_fibers"]+=len(w)
            a=2*np.sum(abs(goal)**2)/den
            old=2*a
            for j in (1,2,4,8,16,32):
                T=(1-(1-W/16)**j)**3*goal
                c=np.real(np.sum((-D/W).conj()*T))/den
                r=2*np.sum(abs(T)**2)/den
                loss=2*a-4*c+2*r
                assert abs(loss-4*np.sum(abs(T-goal)**2)/den)<1.e-10
                assert -1.e-10<loss<old+1.e-10
                old=loss
                cnt["finite_cell_square_checks"]+=1

def continuum(cnt):
    G=quad(lambda t:i0e(2*t)**4,0,np.inf,epsabs=1e-13,epsrel=1e-13)[0]
    vertical=12*G-.5
    spin=1.5-36*G
    transverse=24*G-3
    assert spin+2+vertical<0 and abs(spin+2+vertical+transverse)<1.e-14
    assert .47<9*spin**2/(32*np.pi**2)<.48
    cnt["continuum_scalar_sums"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    continuum(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

