"""Dynamical two-derivative response of the filled Dirac band to time-dependent shear."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigvalsh

from tensor_dirac_static_shear import difference as spatial_difference
from tensor_dirac_static_shear import gradient as spatial_integrand


def interband_weight(x, y, z, mass):
    norm = np.sqrt(x*x + y*y + z*z + mass*mass)
    return norm, 2*(x*x + y*y - ((y*y-x*x)/norm)**2)


def temporal_integrand(x,y,z,mass):
    energy, weight = interband_weight(x,y,z,mass)
    return weight / (8*energy**3)


def filled_euclidean_cycle(amplitude, samples, frequency, momentum, mass):
    """Half-filled Floquet ground price from the time-ordered imaginary-time matrices."""
    sx = np.array([[0,1],[1,0]])
    sy = np.array([[0,-1j],[1j,0]])
    sz = np.diag([1.,-1.])
    ax, ay, az = [np.kron(sx, p) for p in (sx,sy,sz)]
    beta = np.kron(sz,np.eye(2))
    x,y,z = momentum
    period=2*np.pi/frequency
    dt=period/samples
    cycle=np.eye(4, dtype=complex)
    for j in range(samples):
        h=amplitude*np.cos(2*np.pi*(j+.5)/samples)
        xx,yy = np.exp(-h)*x, np.exp(h)*y
        energy=np.sqrt(xx*xx+yy*yy+z*z+mass*mass)
        hamiltonian=mass*beta+xx*ax+yy*ay+z*az
        step=np.cosh(dt*energy)*np.eye(4) - np.sinh(dt*energy)*hamiltonian/energy
        cycle=step@cycle
    # Time reflection of the cosine profile makes this product positive Hermitian.
    assert np.linalg.norm(cycle-cycle.conj().T) < 3e-9*np.linalg.norm(cycle)
    levels=eigvalsh((cycle+cycle.conj().T)/2)
    assert min(levels)>0 and min(levels[-2:])>1.
    return -sum(np.log(levels[-2:]))/period


def check_cycle():
    p=(.37,-.58,.31)
    mass, frequency = .28,.87
    energy, weight=interband_weight(*p,mass)
    expected=weight*frequency**2/(2*energy*(4*energy**2+frequency**2))
    def static(h):
        x,y,z=p
        return -2*np.sqrt(np.exp(-2*h)*x*x+np.exp(2*h)*y*y+z*z+mass**2)
    def response(amp,n):
        def drive(h):
            return filled_euclidean_cycle(h,n,frequency,p,mass)
        # Both coefficients are divided by the mean-square strain of their own profile.
        return ((drive(amp)+drive(-amp)-2*drive(0.))/amp**2
                -(static(amp)+static(-amp)-2*static(0.))/(2*amp**2))
    raw=[]
    for n in [32,64,128,256]:
        raw.append((4*response(.004,n)-response(.008,n))/3)
    extrapolated=(4*raw[-1]-raw[-2])/3
    assert abs(extrapolated-expected)<2e-8
    assert abs(raw[-1]-expected)<abs(raw[0]-expected)/13.
    print(f"ordered Euclidean cycle and interband response {extrapolated:.10f}, {expected:.10f}")


def zone(order, mass, background=0.):
    t,wt = leggauss(order)
    t=(t+1)/2
    p=np.pi*t*t/2
    # Each independent axis uses the complete sine Brillouin zone by symmetry.
    measure=wt*t
    x=np.exp(-background)*np.sin(p[:,None,None])
    y=np.exp(background)*np.sin(p[None,:,None])
    z=np.sin(p[None,None,:])
    vol=measure[:,None,None]*measure[None,:,None]*measure[None,None,:]
    raw=np.sum(vol*temporal_integrand(x,y,z,mass))
    spatial_raw=np.sum(vol*spatial_integrand(x,y,z,mass))
    sub=(temporal_integrand(x,y,z,4*mass)-5*temporal_integrand(x,y,z,2*mass)
         +4*temporal_integrand(x,y,z,mass))
    return raw,spatial_raw,np.sum(vol*sub)/(12*mass**2*np.log(2))


def check_lattice():
    exact=1/(3*np.pi**2)
    values=[]
    for m in [.04,.01,.0025]:
        t_raw,s_raw,sub=zone(90,m)
        space=spatial_difference(m,24)
        print(f"am={m:.4f} absolute time/space {t_raw:.8f}/{s_raw:.8f}, "
              f"three-mass time/space {sub:.9f}/{space:.9f}")
        values.append(sub)
    assert abs(t_raw-s_raw)>.005
    assert abs(values[-1]/exact-1)<.002 and abs(values[-1]-space)<8e-5
    assert abs(values[-1]-zone(110,.0025)[2])<5e-8
    sheared=zone(110,.0025,.45)[2]
    assert abs(sheared/exact-1)<.002
    print(f"background h=.45: {sheared:.10f}; coefficient {exact:.10f}, "
          f"2π times coefficient {2*np.pi*exact:.10f}")


if __name__ == "__main__":
    check_cycle()
    check_lattice()
