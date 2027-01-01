"""Unpolarized two-cell ground, three-cell clock noise, and a finite-mesh shear loop."""
from math import cosh, pi, sinh, sqrt

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal
from scipy.special import jv


def radial_ground(A, J, count, xmax):
    """Radial hyperbolic Laplacian in x=cosh d, with measure dx and natural left end."""
    step=(xmax-1)/count
    faces=1+step*np.arange(count+1)
    x=faces[:-1]+step/2
    conductance=2*A*(faces**2-1)/step**2
    diagonal=conductance[:-1]+conductance[1:]+J*(x-1)
    diagonal[-1]+=conductance[-1]
    E,vectors=eigh_tridiagonal(diagonal,-conductance[1:-1],select='i',select_range=(0,1))
    f=vectors[:,0]
    if f[0]<0:
        f=-f
    kinetic=(E[0]-sum(J*(x-1)*f*f))/2
    return E,x,f/sqrt(step),kinetic


def overlapping_clocks():
    A,J=.5,1.2
    E0=radial_ground(A,J,2400,41)[0][0]
    E,x,f,T=radial_ground(A,J,4800,41)
    E_far=radial_ground(A,J,7200,61)[0][0]
    assert abs(E[0]-E0)<1e-4 and abs(E[0]-E_far)<1e-7
    spline=CubicSpline(x,f)
    r=.86
    cr,sr=cosh(r),sinh(r)
    score=sr*spline(cr,1)/spline(cr)
    def middle(s1,s3):
        def value(t,direction):
            z1=cr*np.cosh(t)-s1*direction*sr*np.sinh(t)
            z3=cr*np.cosh(t)-s3*direction*sr*np.sinh(t)
            g=np.exp(.17*direction*np.sinh(t))
            return spline(z1)*spline(z3)*g
        dt=3e-4
        center=value(0,1)
        lap=sum((value(dt,v)+value(-dt,v)-2*center)/dt**2 for v in (0,1))
        return -A*lap/center+J*(cr-1)
    contrast=sum(s1*s3*middle(s1,s3) for s1 in (-1,1) for s3 in (-1,1))
    np.testing.assert_allclose(contrast,-8*A*score**2,rtol=5e-6)
    dA=1e-3
    T_hf=A*(radial_ground(A+dA,J,4800,41)[0][0]-radial_ground(A-dA,J,4800,41)[0][0])/(4*dA)
    np.testing.assert_allclose(T_hf,T,rtol=5e-6)
    print(f'two-cell E={E[0]:.9f}, first radial gap={E[1]-E[0]:.8f}; '
          f'middle mixed angular contrast={contrast:.9f} vs {-8*A*score**2:.9f}; '
          f'minimum middle standard deviation={sqrt(2)*T:.9f}')


def shell_energy(count,v,L):
    a=L/count
    k=np.arange(1,count)
    modes=2*np.sin(pi*k/(2*count))/a
    hyperbolic_mass=(2*np.sinh(a*v/2)/a)**2
    transverse=np.sum(hyperbolic_mass/(np.sqrt(modes**2+hyperbolic_mass)+modes))/(2*L)
    shift=2*np.sinh(a*v/2)**2/(np.sqrt(np.cosh(a*v))+1)
    longitudinal=shift*np.sum(modes)/(2*L)
    return transverse,longitudinal


def one_loop():
    v,L=.8,3.2
    old=None
    ds=[]
    for n in (128,256,512,1024,2048,4096,8192):
        pair=shell_energy(n,v,L)
        if old is not None:
            ds.append((pair[0]-old[0])/(v*v*np.log(2)/(4*pi)))
        old=pair
    extrapolated=2*ds[-1]-ds[-2]
    assert abs(extrapolated-1)<8e-7 and abs(ds[-1]-1)<2e-4
    # The longitudinal term has a finite nearest-neighbor contact v²/(2π) in this scheme.
    np.testing.assert_allclose(old[1],v*v/(2*pi),rtol=2e-4)
    # Independent position-space Hessian of the actual measured cosh link.
    a=.22
    q=np.array([0.,.21,-.11,.15,-.25,0.])
    def links(t):
        d=t*q
        return np.sum(np.cosh(d[:-1])*np.cosh(d[1:])*cosh(a*v)-np.sinh(d[:-1])*np.sinh(d[1:]))
    dt=1e-3
    second=(links(dt)+links(-dt)-2*links(0))/dt**2
    expected=sum(cosh(a*v)*(q[:-1]**2+q[1:]**2)-2*q[:-1]*q[1:])
    np.testing.assert_allclose(second,expected,rtol=2e-7)
    print(f'transverse one-loop shell divided by ħv² log(2)/(4π): {ds[-1]:.10f}, extrapolated {extrapolated:.10f}; '
          f'longitudinal finite contact {old[1]:.9f}')


def pressure_clock():
    L,chi=3.2,2.56
    def span(n):
        e1=sum(shell_energy(n,chi/L,L))*L
        e2=sum(shell_energy(2*n,chi/(2*L),2*L))*2*L
        return -(2*L*e2-L*e1)/(L*L*np.log(2))
    slope=-chi**2/(4*pi*L*L)
    relative=(2*span(8192)-span(4096))/slope
    assert abs(relative-1)<2e-6
    a=L/8192
    bond=lambda I:I*2*np.sinh(a*chi/(2*L))**2/a**2
    force_I=-(bond(1.01)-bond(.99))/.02
    np.testing.assert_allclose((2*span(8192)-span(4096)),force_I/(2*pi),rtol=1e-6)
    k,amplitude=.8,.7
    left,right=.8,2.4
    def trace(x,t):
        px=-amplitude*k*jv(0,k*t)*np.sin(k*x)
        pt=-amplitude*k*jv(1,k*t)*np.cos(k*x)
        return -(px*px-pt*pt)/(4*pi)
    loop=quad(lambda t:trace(pi/(2*k),t)-trace(0,t),left,right)[0]
    direct=-amplitude**2*k*k*quad(lambda t:jv(0,k*t)**2+jv(1,k*t)**2,left,right)[0]/(4*pi)
    np.testing.assert_allclose(loop,direct,atol=1e-14)
    assert loop<0
    print(f'one-loop pressure minus energy / anomaly {relative:.10f}; '
          f'areal standing-wave energy-clock loop {loop:.9f}')


def harmonic_repair():
    n=31
    L=2*np.eye(n)-np.roll(np.eye(n),1,axis=0)-np.roll(np.eye(n),-1,axis=0)
    spring=L.T@L
    for j in (1,2,5,11):
        k=2*pi*j/n
        u=np.exp(1j*k*np.arange(n))
        np.testing.assert_allclose(spring@u,(4*np.sin(k/2)**2)**2*u,atol=4e-14)
    k=2*pi/n
    print(f'first harmonic frequency ratio ω(2k)/ω(k): native {2*np.cos(k/2):.6f}, '
          f'local common-ground repair {4*np.cos(k/2)**2:.6f}')


def interior_clock_spectrum():
    A,J=.5,1.2
    lo,hi=2.15,3.05
    def conditional(z):
        E,x,phi,_=radial_ground(A/2,J*z/2,1024,21)
        step=x[1]-x[0]
        return E+J*(z-2)/2, (J/2)*step*np.vdot(phi,x*phi)
    ends=[conditional(z)[0] for z in (lo,hi)]
    assert min(ends[1]-ends[0])>J*(hi-lo)/2
    bandwidth=ends[1][0]-ends[0][0]
    nodes,weights=np.polynomial.legendre.leggauss(24)
    amplitude=0j
    probability=0.
    for s,w in zip(nodes,weights):
        E,slope=conditional(lo+(hi-lo)*(1+s)/2)
        probability_weight=w*(hi-lo)*slope/(2*bandwidth)
        probability+=probability_weight
        amplitude+=probability_weight*np.exp(-2j*pi*(E[0]-ends[0][0])/bandwidth)
    assert abs(probability-1)<3e-8 and abs(amplitude)<3e-8
    print(f'interior conditional ground energy band {bandwidth:.9f}, first zero-time '
          f'{2*pi/bandwidth:.8f}, relative return {abs(amplitude):.2e}')


if __name__=='__main__':
    overlapping_clocks()
    one_loop()
    pressure_clock()
    harmonic_repair()
    interior_clock_spectrum()
