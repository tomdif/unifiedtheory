"""Optimal covariant bend readout and its dimension-independent overlap estimate."""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh_tridiagonal


def cosine_profile(x):
    return np.where(np.abs(x)<1,np.cos(np.pi*x/2)**2,0.)


def check_optimal_probe():
    for n in (3,17,65):
        k = np.arange(n)
        amp = np.sqrt(2/(n+1))*np.sin(np.pi*(k+1)/(n+1))
        values,states = eigh_tridiagonal(np.zeros(n),np.full(n-1,.5),select='i',select_range=(n-1,n-1))
        np.testing.assert_allclose(np.abs(states[:,-1]),amp,atol=5e-14)
        np.testing.assert_allclose(values[-1],np.cos(np.pi/(n+1)),atol=5e-14)
        error = 2-2*(amp[1:]@amp[:-1])
        print(f'  {n} recoupling labels, minimum mean circular loss {error:.8g}')
    x = np.linspace(-1.3,1.3,1031)
    for shift in (0,.05,.25,.49):
        product = np.sqrt(cosine_profile(x+shift)*cosine_profile(x-shift))
        exact = np.maximum(0.,cosine_profile(x)-np.sin(np.pi*shift/2)**2)
        np.testing.assert_allclose(product,exact,atol=5e-15)


def check_joint_sums():
    # The three comparisons have redundant rows. The two-dimensional tangent
    # has an irrational direction relative to the underlying integer lattice.
    normal = np.array([1.,np.sqrt(2)])
    tangent = np.array([-normal[1],normal[0]])/np.linalg.norm(normal)
    bends = np.array([1.,.7,-.5])
    widths = np.array([.8,.7,.6])
    def fourier(x):
        # Characteristic function of cos^2(pi*u/2) on [-1,1], with integral one.
        return np.sinc(x/np.pi)+.5*(np.sinc(x/np.pi+1)+np.sinc(x/np.pi-1))
    for T in (8,16,32,64):
        k = np.arange(-6*T,6*T+1)
        x,y = np.meshgrid(k+.317,k-.419,indexing='ij')
        n,t = normal[0]*x+normal[1]*y,tangent[0]*x+tangent[1]*y
        packet = np.exp(-(x*x+y*y)/(2*T*T))
        for w,b in zip(widths,bends):
            packet *= fourier(w*b*n)
        def amplitude(residual):
            return abs(np.sum(packet*np.exp(1j*(.2*n+residual*t)))/packet.sum())
        central = amplitude(0)
        resolving = amplitude(1/T**2)
        rejected = amplitude(.33)
        np.testing.assert_allclose(resolving/central,np.exp(-.5/T**2),atol=4e-8)
        print(f'  width {T:2d}, curved {central:.7f}, near-stationary {resolving:.7f}, off-shell {rejected:.3g}')
    assert central>.85 and rejected<1e-7
    for shift in (.05,.3,.49):
        for radius in (.1,.5,.8,1.):
            den = quad(cosine_profile,-radius,radius)[0]
            num = quad(lambda u:max(cosine_profile(u)-np.sin(np.pi*shift/2)**2,0.),
                       -radius,radius,points=[v for v in (shift-1,1-shift) if abs(v)<radius])[0]
            assert num/den >= np.cos(np.pi*shift)-1e-13


if __name__=='__main__':
    check_optimal_probe()
    check_joint_sums()
