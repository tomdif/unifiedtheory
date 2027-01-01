#!/usr/bin/env python3
"""Spin-resolved mixed strain holonomy and the flavor-blind clock minimum."""
import numpy as np
import scipy.linalg as la
from scipy.integrate import solve_ivp
from numpy.polynomial.legendre import leggauss

from tensor_dirac_reflection_regulator import spin_matrices
from tensor_dirac_flavor_contrast import samples

alpha,beta,fifth = spin_matrices()
gamma=np.array([*alpha,beta,fifth])
eye=np.eye(4)


def cliff(v):
    return np.einsum("i,ijk->jk", v, gamma[:len(v)])


def project(d):
    return (eye-cliff(d)/la.norm(d))/2


def curvature(d, v, w):
    p=project(d)
    return p @ (cliff(v) @ cliff(w)-cliff(w) @ cliff(v)) @ p/(4*(d @ d))


def circles(r=.34, total_time=1.4):
    x,y,z,m=.7,.2,.6,.4
    M=np.hypot(z,m)
    c,s=np.cosh(r),np.sinh(r)
    def path(theta):
        v=np.array([x*np.cos(theta)+y*np.sin(theta), x*np.sin(theta)-y*np.cos(theta)])
        dv=np.array([-x*np.sin(theta)+y*np.cos(theta), x*np.cos(theta)+y*np.sin(theta)])
        return np.r_[c*np.array([x,y])-s*v,z,m], np.r_[-s*dv,0.,0.]
    d0,_=path(0.)
    eig,vec=la.eigh(cliff(d0))
    basis=vec[:,eig<0]
    def integrate(cancel):
        def rhs(t, vec):
            d,v=path(2*np.pi*t/total_time)
            H,V=cliff(d),cliff(v)*2*np.pi/total_time
            connection=1j*(V@H-H@V)/(4*(d@d))
            # Remove the negative dynamical phase by adding +e I at every time.
            return (-1j*(H+la.norm(d)*eye+cancel*connection) @ vec.reshape(4,2)).ravel()
        sol=solve_ivp(rhs,(0,total_time),np.asarray(basis,dtype=complex).ravel(),method="DOP853",
                      rtol=2e-12,atol=2e-13)
        assert sol.success
        result=sol.y[:,-1].reshape(4,2)
        return la.norm((eye-basis@basis.conj().T)@result), basis.conj().T@result
    leakage,U=integrate(True)
    native_leak,_=integrate(False)
    angles=np.sort(np.angle(la.eigvals(U)))
    # The planar loop encloses a disk. Its two central eigenspaces carry
    # the two opposite spin-1/2 solid angles.
    nodes,weights=leggauss(48)
    radius=s*np.hypot(x,y)
    rad=(1+nodes)*radius/2
    angular=2*np.pi*np.arange(96)/96
    xx=c*np.hypot(x,y)+rad[:,None]*np.cos(angular)
    yy=rad[:,None]*np.sin(angular)
    half_angle=.5*np.pi*radius*np.sum(weights*rad*np.mean(M/(M*M+xx*xx+yy*yy)**1.5,axis=1))
    np.testing.assert_allclose(angles,[-half_angle,half_angle],atol=5e-12)
    np.testing.assert_allclose(la.det(U),1,atol=8e-12)
    assert leakage<1e-11 and native_leak>.01
    return half_angle,leakage,native_leak


def mixed_curvatures():
    z,m=.78,.39
    d=np.array([0,0,z,m])
    v,w,t=np.c_[-z*np.eye(3),np.zeros(3)]
    f,g=curvature(d,v,w),curvature(d,w,t)
    norm=la.norm(f@g-g@f,2)
    np.testing.assert_allclose(norm,z**4*m/(2*la.norm(d)**5))
    # Compose two finite squares based at the same strain and compare their orders.
    sz=np.array([[0,0,1.],[0,0,0],[1.,0,0]])
    tz=np.array([[0,0,0],[0,0,1.],[0,1.,0]])
    dz=np.diag([-.5,-.5,1.])
    _,view=la.eigh(cliff(d))
    occupied=view[:,:2]
    def square(S,T,width):
        mat=np.eye(4,dtype=complex)
        prev=d/la.norm(d)
        for left,right in zip([(0,0),(1,0),(1,1),(0,1)],[(1,0),(1,1),(0,1),(0,0)]):
            for frac in np.linspace(0,1,17)[1:]:
                a,b=width*((1-frac)*np.asarray(left)+frac*np.asarray(right))
                vector=np.r_[la.expm(-a*S-b*T) @ d[:3],m]
                nxt=vector/la.norm(vector)
                step=(eye+cliff(nxt)@cliff(prev))/np.sqrt(2*(1+nxt@prev))
                mat=step@mat
                prev=nxt
        return occupied.conj().T@mat@occupied
    finite=[]
    for width in [.08,.04,.02,.01]:
        h1,h2=square(sz,tz,width),square(tz,dz,width)
        finite.append(la.norm(h1@h2-h2@h1,2)/width**4)
    assert abs(finite[-1]/norm-1) < .023
    print("noncommuting finite squares, order difference / side^4",finite)
    p=np.array([.7,-.41,.62,.8,.13])
    x,y=p[:2]
    F=curvature(p,np.array([-x,y,0,0,0]),np.array([-y,-x,0,0,0]))
    expected=(x*x+y*y)/(2*(p@p))*project(p)@alpha[0]@alpha[1]@project(p)
    np.testing.assert_allclose(F,expected,atol=3e-14)
    return norm


def best_common(p, v, physical_masses, a, counts):
    rho=la.norm(p)
    vr=v@p/rho
    masses=a*np.asarray(physical_masses)
    n=np.asarray(counts)
    es=np.hypot(rho,masses)
    weights=n/es
    target=masses*vr/(2*es**2)
    common=weights@target/sum(weights)
    return 2*weights@((common-target)**2)


def least_squares_test():
    p=np.array([.23,-.48,.61])
    q=np.r_[-p[0],p[1],0.]
    mass=np.array([.2,.6,1.1])
    count=np.array([2,1,2])
    basis=[]
    for i in range(4):
        for j in range(i+1):
            slot=np.zeros((4,4),complex)
            slot[i,j]=slot[j,i]=1
            basis.append(slot)
            if i!=j:
                imag=np.zeros((4,4),complex)
                imag[i,j],imag[j,i]=1j,-1j
                basis.append(imag)
    cols=[]
    targets=[]
    for m,num in zip(mass,count):
        h=cliff(np.r_[p,m])
        V=cliff(q)
        E=la.norm(np.r_[p,m])
        P=(eye-h/E)/2
        K=1j*(V@h-h@V)/(4*E**2)
        weight=np.sqrt(num/E)
        cols.append(weight*np.column_stack([((eye-P)@op@P).ravel() for op in basis]))
        targets.append(weight*((eye-P)@K@P).ravel())
    real=lambda z: np.concatenate([z.real,z.imag],axis=0)
    A,goal=real(np.vstack(cols)),real(np.concatenate(targets))
    coeff,*_=la.lstsq(A,goal,cond=1e-12)
    residual=la.norm(A@coeff-goal)**2
    predicted=best_common(p,q,mass,1.,count)
    np.testing.assert_allclose(residual,predicted,rtol=5e-13)
    return residual


def lattice_integrals(order=25):
    masses=np.array([1.,2.,4.])
    counts=np.array([2.,3.,1.])
    mean=counts@masses/counts.sum()
    expected=8/(15*np.pi**2)*counts@((masses-mean)**2)
    previous=None
    for a in (.04,.02,.01,.005,.0025):
        total=0.
        for p,weights in samples(order):
            rho=np.sqrt(np.sum(p*p,axis=0))
            dr=(p[1]**2-p[0]**2)/rho
            e2=rho[None,:,:]**2+(a*masses[:,None,None])**2
            rates=counts[:,None,None]/np.sqrt(e2)
            targets=a*masses[:,None,None]*dr[None,:,:]/(2*e2)
            best=(rates*targets).sum(axis=0)/rates.sum(axis=0)
            density=2*np.sum(rates*(targets-best)**2,axis=0)/a**2
            total+=np.sum(density*weights)
        if previous is not None:
            increment=(total-previous)/np.log(2)
            print(f"a={a:g}: optimum inertia={total:.8f}, log slope {increment:.8f}")
        previous=total
    np.testing.assert_allclose(increment,expected,rtol=.003)
    return expected


def onsite_orthogonality():
    q=2*np.pi*np.arange(9)/9
    total=np.zeros((4,4),complex)
    S=np.array([[.57,-.39,.16],[-.39,-.2,.31],[.16,.31,-.37]])
    for p in np.array(np.meshgrid(q,q,q)).reshape(3,-1).T:
        k=np.sin(p)
        d=np.r_[k,.34,np.sum(1-np.cos(p))]
        H,V=cliff(d),cliff(-S @ k)
        total+=1j*(V@H-H@V)/(4*la.norm(d)**3)
    assert la.norm(total)/9**3<1e-13


if __name__=="__main__":
    print("closed planar loop (half-angle, transitionless leakage, unmodified leakage)",circles())
    print("noncommuting curvature commutator norm",mixed_curvatures())
    print("matrix-optimized common-connection residual",least_squares_test())
    onsite_orthogonality()
    print("predicted integrated logarithmic slope",lattice_integrals())
