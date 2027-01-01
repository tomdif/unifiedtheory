"""Positive finite readouts of wave-dependent longitudinal lapse contrasts.

Use normalized spatial averaging, ħ=1, and omit the homogeneous wave pair.
The homogeneous longitudinal length is fixed on one positive-time slice.
Undo its canonical momentum shear W_h to use spatial diffeomorphism charges.
The marked origin can instead be carried on a jointly translated circle rotor.
"""
import numpy as np
from scipy.linalg import eigh


def ramsey(log_factor):
    """Spin signal 1+sin(2(F−1))/2, F=exp(−log_factor).

    A bounded clock coupling min(F,2) is identical around its calibration
    F=1. This option keeps the entire applied spin Hamiltonian norm ≤2.
    """
    factor = np.exp(np.minimum(-log_factor,np.log(2.)))
    return 1+.5*np.sin(2*(factor-1))


def dipole_meter(x, eigenvalues, eigenvectors, gain):
    rotated = eigenvectors.conj().T @ x @ eigenvectors
    signal = ramsey(gain*(eigenvalues[:,None]-eigenvalues[None,:]))
    return eigenvectors @ (rotated*signal) @ eigenvectors.conj().T


def dipoles(cutoff):
    # One right-moving and one left-moving quantum as a Hilbert–Schmidt matrix.
    n = np.arange(1,cutoff)
    raise_op = np.diag(np.sqrt(n*(n+1)),-1)
    x = np.zeros((cutoff,cutoff),complex)
    x[0,0] = 1
    spec_a = eigh((raise_op+raise_op.T)/2)
    spec_b = eigh((raise_op-raise_op.T)/(2j))
    def difference(g):
        a = lambda y: dipole_meter(y,*spec_a,g)
        b = lambda y: dipole_meter(y,*spec_b,g)
        return np.linalg.norm(a(b(x))-b(a(x)))/g**3
    scores = np.array([difference(g) for g in (.10,.05,.025,.0125)])
    print(f"dipole cutoff {cutoff:3d}, commutator/u³ {scores}, limit {1/np.sqrt(2):.8f}")
    np.testing.assert_allclose(scores[-1],1/np.sqrt(2),rtol=.004)
    return scores


def disjoint_windows():
    grid = 4096
    z = 2*np.pi*np.arange(grid)/grid
    frequencies = np.fft.fftfreq(grid)*grid
    def bump(center):
        angle = np.angle(np.exp(1j*(z-center)))
        scaled = angle/(np.pi/4)
        values = np.zeros_like(z)
        active = abs(scaled)<1
        values[active] = np.exp(-1/(1-scaled[active]**2))
        return values/values.mean()
    def primitive(profile):
        coeffs = np.fft.fft(profile-1)
        coeffs[0] = 0
        coeffs[1:] /= 1j*frequencies[1:]
        return np.fft.ifft(coeffs).real
    qa,qb = bump(0),bump(np.pi)
    va,vb = primitive(qa),primitive(qb)
    u = va*(qb-1)-vb*(qa-1)
    # Each open gap occupies a quarter of the circumference, and q_i has
    # normalized mean 1, hence the two constant bracket values differ by 2π.
    gap_a = (z>np.pi/4)&(z<3*np.pi/4)
    gap_b = (z>5*np.pi/4)&(z<7*np.pi/4)
    jump = abs(u[gap_a].mean()-u[gap_b].mean())
    np.testing.assert_allclose(jump,2*np.pi,atol=1e-11)
    lower = 2*np.pi/np.sqrt(8)
    modes = np.arange(1,grid//2)
    fu = np.fft.fft(u)/grid
    predicted = np.sqrt(2*np.sum((modes+1)*abs(fu[modes])**2))
    print(f"disjoint windows: gap jump {jump:.9f}, universal neutral bound "
          f"{lower:.8f}, exact projected response {predicted:.8f}")
    assert predicted > lower
    # Independent cutoff calculation of the two-advance commutator including
    # virtual three-particle excursions. The two chiralities have equal
    # off-diagonal norms on |one right,one left>; central scalars drop out.
    for cutoff in (24,64,160):
        m = np.arange(1,cutoff+1)
        scale = np.sqrt(m[:,None]*m[None,:])
        def blocks(v):
            fv = np.fft.fft(v)/grid
            number = -scale*fv[(m[:,None]-m[None,:])%grid]
            pair = scale*fv[(m[:,None]+m[None,:])%grid]
            return number,pair
        ha,ka = blocks(va)
        hb,kb = blocks(vb)
        image = (ha@hb[:,0]-hb@ha[:,0]+kb@ka[0].conj()-ka@kb[0].conj())
        measured = np.sqrt(2)*np.linalg.norm(image[1:])
        print(f"  quantum modes {cutoff:3d}, projected bracket norm {measured:.8f}")
    np.testing.assert_allclose(measured,predicted,rtol=1e-6)

    # If an extra homogeneous log observable B is supplied, exterior
    # windows E_i=B+C_i still obey sum_cyc [E_i,E_j]=[C1-C3,C2-C3].
    # Compute the latter bracket on three disjoint supports.
    q1,q2,q3 = [bump(center) for center in (0,2*np.pi/3,4*np.pi/3)]
    d1,d2 = q1-q3,q2-q3
    w1 = primitive(d1+1)+.31
    w2 = primitive(d2+1)-.57
    u3 = w1*d2-w2*d1
    start = np.argmin(abs(z-5*np.pi/3))
    c1,c2 = w1[start],w2[start]
    np.testing.assert_allclose(u3,-c2*q1+(c1+2*np.pi)*q2+(c2-c1)*q3,atol=1e-10)
    np.testing.assert_allclose(u3.mean(),2*np.pi)
    fu3 = np.fft.fft(u3)/grid
    projected = np.sqrt(2*np.sum((modes+1)*abs(fu3[modes])**2))
    support_fraction = .75
    cyclic_bound = 2*np.pi*np.sqrt((1-support_fraction)/support_fraction)
    assert projected > cyclic_bound
    print(f"three absolute logs: invariant bracket mean {u3.mean():.9f}, "
          f"cyclic projected norm {projected:.8f}, "
          f"guaranteed single-bracket norm >= {cyclic_bound/3:.8f}")


if __name__ == "__main__":
    a = dipoles(24)
    b = dipoles(64)
    np.testing.assert_allclose(a,b,rtol=.002)
    disjoint_windows()
