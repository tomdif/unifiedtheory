"""Finite coframe/clock stress of the filled nearest-neighbor Weyl sea."""

import numpy as np
from functools import lru_cache
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh, eigvalsh
from scipy.special import i0


def weyl_bonds(size, spacing):
    sigma = (np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
             np.diag([1, -1]))
    sites = np.array(list(np.ndindex(size, size, size)))
    bonds = []
    for i, x in enumerate(sites):
        for j, pauli in enumerate(sigma):
            y = x.copy()
            y[j] = (x[j]+1) % size
            target = np.ravel_multi_index(y, (size,)*3)
            twist = -1 if j == 0 and y[j] == 0 else 1
            bonds.append((i, target, j, twist*pauli/(2j*spacing)))
    return sites, bonds


def matrix(sites, bonds, u, n, ordering=0):
    matrix = np.zeros((2*len(sites),)*2, complex)
    for i, j, _, hop in bonds:
        multiplier = np.exp((n[i]+n[j]-u[i]-u[j])/2)
        multiplier *= 1 + ordering*2*np.sinh((n[i]-n[j])/4)**2
        block = multiplier*hop
        matrix[2*i:2*i+2, 2*j:2*j+2] += block
        matrix[2*j:2*j+2, 2*i:2*i+2] += block.conj().T
    return matrix


def sea(matrix):
    spectrum = eigvalsh(matrix)
    return np.sum(np.minimum(spectrum, 0))


def bond_sums(size):
    coordinates = np.array(list(np.ndindex(size, size, size)), float)
    coordinates[:, 0] += .5
    sines = np.sin((2*np.pi/size)*coordinates)
    return np.mean(sines**2/np.linalg.norm(sines, axis=1)[:, None], axis=0)


def check_exact_lattice():
    size = 4
    spacing = 2*np.pi/size
    sites, bonds = weyl_bonds(size, spacing)
    f = np.sin(spacing*sites[:, 0])+.32*np.cos(spacing*(sites[:, 0]+sites[:, 2]))
    n = .3*np.cos(spacing*(sites[:, 0]+sites[:, 2]))
    u = -.2*np.sin(spacing*sites[:, 1])
    step = 1.e-3
    h = matrix(sites, bonds, u, n)
    d, basis = eigh(h)
    occupied = basis[:, d < 0]
    projector = occupied @ occupied.conj().T
    insertion = np.repeat(f, 2)
    response = np.sum(insertion*np.diag(h @ projector).real)
    clock = (sea(matrix(sites, bonds, u, n+step*f))
             - sea(matrix(sites, bonds, u, n-step*f)))/(2*step)
    coframe = (sea(matrix(sites, bonds, u+step*f, n))
               - sea(matrix(sites, bonds, u-step*f, n)))/(2*step)
    assert abs(response-clock) < 2.e-6 and abs(coframe+clock) < 5.e-10
    zero = np.zeros_like(f)
    flat = matrix(sites, bonds, zero, zero)
    assert np.array_equal(flat, matrix(sites, bonds, u, u))
    e, v = eigh(flat)
    neg, pos = e < 0, e > 0
    a, c = -e[neg, None], e[None, pos]
    interband = v[:,neg].conj().T @ (np.repeat(f, 2)[:,None]*v[:,pos])
    stiffness = np.sum(2*a*c/(a+c)*abs(interband)**2)
    local_piece = np.sum(e[neg])*np.mean(f**2)
    total_hessian = (sea(matrix(sites, bonds, zero, step*f))
                     + sea(matrix(sites, bonds, zero, -step*f))-2*sea(flat))/step**2
    assert stiffness > 0 and abs(total_hessian-local_piece-stiffness) < 2.e-5
    print(f"Sea Hessian after the homogeneous contact: {total_hessian-local_piece:.7f}, "
          f"positive interband sum {stiffness:.7f}")
    base = sea(flat)
    weights = bond_sums(size)
    predicted = -sum(weights[axis]*(f[i]-f[j])**2 for i,j,axis,_ in bonds)/(4*spacing)
    measured = []
    for ordering in (0, .4, 1):
        eplus = sea(matrix(sites, bonds, step*f, step*f, ordering))
        eminus = sea(matrix(sites, bonds, -step*f, -step*f, ordering))
        hessian = (eplus+eminus-2*base)/step**2
        assert abs(hessian-ordering*predicted) < 5.e-7
        measured.append(hessian)
    print(f"Exact finite source density {response:.8f}; clock/coframe slopes "
          f"{clock:.8f}, {coframe:.8f}; diagonal Hessians {np.round(measured,7)}, "
          f"endpoint prediction {predicted:.8f}")


def check_curvature_and_cutoff():
    z = 2*np.pi*np.arange(4096)/4096
    a = .31
    # Volume-matched conformal deformation, with continuum torus period 2pi.
    u = a*np.cos(z) - .25*np.log(i0(4*a))
    up, upp = -a*np.sin(z), -a*np.cos(z)
    scalar = np.exp(-2*u)*(-4*upp-2*up**2)
    mean_action = np.mean(np.exp(4*u)*scalar)
    assert abs(np.mean(np.exp(4*u))-1) < 1.e-13
    assert abs(mean_action - 6*np.mean(np.exp(2*u)*up**2)) < 1.e-13
    print(f"Identical A-sea and fixed four-volume: mean N sqrt(g) R={mean_action:.9f}")
    scaled = []
    for size in (8, 16, 32, 64):
        h = 2*np.pi/size
        f = np.sin(h*np.arange(size))
        hessian = -bond_sums(size)[0]*size**2*sum((np.roll(f, -1)-f)**2)/(4*h)
        scaled.append(h*h*hessian/(2*np.pi)**3)
    assert max(abs(x-scaled[-1]) for x in scaled[-2:]) < .0003
    print(f"Cutoff-squared response h² E''/volume: {np.round(scaled,6)}")


def check_optical_stiffness():
    results = []
    for size in (16, 32, 64):
        k = 2*np.pi*np.arange(size)/size
        p, y, z = np.meshgrid(k+np.pi/size, k, k, indexing="ij", sparse=True)
        x = np.sin(p)
        transverse = np.sin(y)**2+np.sin(z)**2
        length = np.sqrt(x*x+transverse)
        xnext = np.roll(x, -1, axis=0)
        next_length = np.sqrt(xnext*xnext+transverse)
        dot = (x*xnext+transverse)/(length*next_length)
        kernel = length*next_length/(length+next_length)*(1-dot)
        results.append(np.mean(kernel)/(2*np.pi/size)**2)
        coefficient = np.mean(np.cos(p)**2 * transverse / length**3)/4
    assert abs(results[-1] / coefficient - 1) < .01 and coefficient > 0
    print(f"Long-wave optical stiffness: {np.round(results,7)}, "
          f"direct zone coefficient {coefficient:.7f}")


@lru_cache(maxsize=None)
def infinite_lattice_kernel(q):
    abscissas, weights = leggauss(32)

    def quadrature(breaks):
        edges = np.unique(np.clip(breaks, 0, np.pi/2))
        points, masses = [], []
        for lo, hi in zip(edges[:-1], edges[1:]):
            points.extend((lo+hi)/2+(hi-lo)*abscissas/2)
            masses.extend((hi-lo)*weights/2)
        return np.array(points), np.array(masses)

    xs, wx = quadrature([0, q/2, q, 3*q, .2, .65, np.pi/2])
    ys, wy = quadrature([0, q, 3*q, .2, .65, np.pi/2])
    transverse = np.sin(ys[:, None])**2 + np.sin(ys[None, :])**2
    yz_masses = wy[:, None]*wy[None, :]
    total = 0
    for x, mass in zip(xs, wx):
        lo, hi = np.sin(x-q/2), np.sin(x+q/2)
        left = np.sqrt(lo*lo+transverse)
        right = np.sqrt(hi*hi+transverse)
        dot = lo*hi+transverse
        # Rationalize only where subtraction cancels the leading terms.
        numerator = np.where(dot > 0, transverse*(hi-lo)**2/(left*right+dot),
                             left*right-dot)
        total += mass*np.sum(yz_masses*numerator/(left+right))
    return total * 8/np.pi**3


def check_log_coefficient():
    estimates = []
    for q in (.12, .06, .03, .015, .0075):
        numerator = (infinite_lattice_kernel(4*q)-20*infinite_lattice_kernel(2*q)
                     + 64*infinite_lattice_kernel(q))
        estimates.append(numerator/(192*q**4*np.log(2)))
    exact = 1/(30*np.pi**2)
    assert abs(estimates[-1]/exact-1) < .001
    print(f"Contact-subtracted logarithmic coefficient: {np.round(estimates,8)}, "
          f"eight-cone value {exact:.8f}")


if __name__ == "__main__":
    check_exact_lattice()
    check_curvature_and_cutoff()
    check_optical_stiffness()
    check_log_coefficient()
