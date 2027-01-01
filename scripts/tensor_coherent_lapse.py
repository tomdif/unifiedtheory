"""Unitary dilation of a curvature pulse on a finite quantum spatial register."""
from math import comb

import numpy as np
import scipy.linalg as la
from numpy.polynomial.legendre import leggauss


def frame(degree):
    # Spin-coherent resolution of the identity, integrated exactly on the sphere.
    poles,weights=leggauss(degree+2)
    angles=np.arange(2*degree+3)*2*np.pi/(2*degree+3)
    frame_rows,coords=[],[]
    for z,w in zip(poles,weights):
        for phi in angles:
            a,b=np.sqrt((1+z)/2),np.exp(1j*phi)*np.sqrt((1-z)/2)
            ket=np.array([np.sqrt(comb(degree,n))*a**(degree-n)*b**n for n in range(degree+1)])
            weight=(degree+1)*w/(2*len(angles))
            frame_rows.append(np.sqrt(weight)*ket.conj())
            coords.append([np.sqrt(1-z*z)*np.cos(phi),np.sqrt(1-z*z)*np.sin(phi)])
    v=np.array(frame_rows)
    np.testing.assert_allclose(v.conj().T@v,np.eye(degree+1),atol=8e-16)
    return v,coords


def pulse_distributions(coords,capacity,width,eta):
    n=np.arange(capacity+1)
    lower=np.diag(np.sqrt(n[1:]*(1-(n[1:]-1)/capacity)),1)
    q=(lower+lower.T)/np.sqrt(2)
    p=(lower-lower.T)/np.sqrt(2)
    x,basis=la.eigh(q)
    mask=np.exp(-(x/width)**2)/width
    signal=np.einsum('a,b,c->abc',mask,mask,mask).ravel()
    def distribution(frequencies):
        one=[]
        for freq in frequencies:
            _,vac=la.eigh((-p@p+freq**2*(q@q))/2+np.diag(n**2/capacity),subset_by_index=(0,0))
            one.append(abs(basis.T@vac[:,0])**2)
        return np.einsum('a,b,c->abc',*one).ravel()
    arms=[]
    for position,momentum in coords:
        area=np.array([1+.22*position,.97,1.08])
        boost=np.array([.8*momentum,.45,-.35])
        curvature=-np.roll(boost,1)*np.roll(boost,-1)
        arms.append([distribution(area+eta*curvature),distribution(area-eta*curvature)])
    return signal,np.array(arms)


def check():
    v,coords=frame(4)
    eta,time=.19,.62
    signal,arms=pulse_distributions(coords,6,.84,eta)
    means=((arms[:,0]-arms[:,1])@signal)/eta
    h=v.conj().T@(means[:,None]*v)
    perfect=la.expm(-1j*time*h)
    # The register moves coherently; a frozen area label cannot model this clock.
    pointer=np.diag(np.arange(len(h)))
    current=la.norm(h@pointer-pointer@h)
    assert current>.01
    errors=[]
    for repeats in (8,32,128,512):
        gate=np.exp(-1j*time*signal/(eta*repeats))
        amplitude=(arms[:,0]@gate)*(arms[:,1]@gate.conj())
        single=v.conj().T@(amplitude[:,None]*v)
        observed=np.linalg.matrix_power(single,repeats)
        errors.append(la.norm(observed-perfect,2))
        assert la.norm(observed,2)<1+1e-12
    print(f'coherent spin-register current {current:.7f}; return errors {errors}')
    assert errors[-1]<errors[0]/40


def vacuum_line_phase():
    # Local canonical chart w=(u+i v)/sqrt(2), with gauge-fixed real blank.
    # The coherent spin frame has exact curvature -du wedge dv per copy.
    capacity=7
    def ket(u,p):
        w=(u+1j*p)/np.sqrt(2)
        return np.array([np.sqrt(1-abs(w)**2),w])
    corners=np.array([[.05,-.11],[.36,-.11],[.36,.21],[.05,.21]])
    area=(.36-.05)*(.21+.11)
    target=np.exp(-1j*capacity*area)
    errors=[]
    for n in (16,64,256):
        pts=[(1-f)*a+f*b for a,b in zip(corners,np.roll(corners,-1,axis=0))
             for f in np.arange(n)/n]
        states=[ket(*u) for u in pts]
        amp=np.prod([np.vdot(v,u)**capacity for u,v in zip(states,states[1:]+states[:1])])
        errors.append(abs(amp-target))
    assert errors[-1]<errors[0]/14 and errors[-1]<.004
    # A nonzero Berry curvature forbids a section satisfying all covariant
    # momentum conditions simultaneously: their commutator is a scalar.
    print(f'spatial carrier Berry phase {np.angle(target):.6f}, coherent return errors {errors}')


if __name__=='__main__':
    check()
    vacuum_line_phase()
