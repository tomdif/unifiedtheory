"""Recover intrinsic spatial curvature from a direction-sensitive spin vacuum return."""
import numpy as np
from scipy.linalg import eigvalsh_tridiagonal

from tensor_spatial_cauchy import cof
from tensor_vacuum_curvature_selection import twist


def spin_port_spectrum(n, twist_axis):
    """Construct and square the actual one-excitation difference ports."""
    h = 2*np.pi/n
    base = np.diag([2.,1.,1.])
    differences = np.zeros((n**3,3,n**3))
    ports = np.empty_like(differences)
    for pos in np.ndindex(n,n,n):
        i = np.ravel_multi_index(pos,(n,n,n))
        for j in range(3):
            nbr = list(pos)
            nbr[j] = (nbr[j]+1)%n
            differences[i,j,np.ravel_multi_index(nbr,(n,n,n))] = 1/h
            differences[i,j,i] = -1/h
        e = twist(h*pos[twist_axis])@base
        ports[i] = (cof(e).T/np.linalg.det(e))@differences[i]
    ports = ports.reshape(-1,n**3)
    return np.linalg.eigvalsh(ports.T@ports)


def twist_bands(axis, cutoff, n=None):
    """Fourier blocks of the same operator, or of its continuum limit."""
    modes = np.arange(-cutoff,cutoff+1) if n is None else np.arange(n)
    # Fourier coefficients of the inverse metric rotating in the xy plane.
    mean = np.array([.625,.625,1.])
    plus_two = (-.375/2)*np.array([[1,-1j,0],[-1j,-1,0],[0,0,0]])
    transverse = [i for i in range(3) if i!=axis]
    for p in modes:
        for q in modes:
            momenta = np.empty((len(modes),3))
            momenta[:,axis] = modes
            momenta[:,transverse] = p,q
            if n is None:
                grad = 1j*momenta
            else:
                h = 2*np.pi/n
                grad = np.expm1(1j*momenta*h)/h
            diag = (abs(grad)**2)@mean
            if n is not None:
                idx = np.arange(n)
                up = (idx+2)%n
                lower = np.einsum('ij,ij->i', grad[up].conj(), grad@plus_two.T)
                block = np.diag(diag.astype(complex))
                block[up,idx] += lower
                block[idx,up] += lower.conj()
                yield np.linalg.eigvalsh(block)
            else:
                off = np.einsum('ij,ij->i', grad[2:].conj(), grad[:-2]@plus_two.T)
                # Each nonperiodic parity chain can gauge away all link phases.
                for parity in (0,1):
                    yield eigvalsh_tridiagonal(diag[parity::2], abs(off[parity::2]),
                                               check_finite=False)


def curvature_estimate(axis, cutoff, scales):
    spec = np.concatenate(list(twist_bands(axis,cutoff)))
    volume = 2*(2*np.pi)**3
    return np.array([6/s*((4*np.pi*s)**1.5*np.sum(np.exp(-s*spec))/volume-1)
                     for s in scales])


if __name__ == '__main__':
    for axis in (0,2):
        actual = spin_port_spectrum(5,axis)
        frequency = np.sort(np.concatenate(list(twist_bands(axis,0,5))))
        error = max(abs(actual-frequency))
        assert error<1e-12
        print(f'axis {axis}, finite-spin one-particle matrix residual {error:.3g}')
    scales = np.array([.48,.32,.20,.12,.08])
    for axis, target in [(0,0.),(2,-9/8)]:
        estimates = curvature_estimate(axis,36,scales)
        higher = curvature_estimate(axis,40,scales[-1:])
        assert abs(higher[0]-estimates[-1])<2e-6
        # The normalized order-s remainder is removed by linear extrapolation.
        intercept = (scales[-2]*estimates[-1]-scales[-1]*estimates[-2])/(scales[-2]-scales[-1])
        print(f'axis {axis}, heat estimates {estimates.round(5)}, extrapolated {intercept:.6f}, '
              f'geometric {target:.6f}')
        assert abs(intercept-target)<.01
