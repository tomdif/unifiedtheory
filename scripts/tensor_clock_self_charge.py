"""Check the reference-clock self-charge equation and the measured boundary lapse."""

from itertools import combinations

import numpy as np
import sympy as sy
from scipy.fft import dstn, idstn
from scipy.linalg import solve_banded
from scipy.optimize import root


class GroundedCube:
    def __init__(self, size):
        self.h = 1/(size+1)
        axis = (np.arange(size)+1)*self.h
        self.grid = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"))
        freq = 4*np.sin(np.pi*axis/2)**2/self.h**2
        self.ell = freq[:,None,None] + freq[None,:,None] + freq[None,None,:]

    def inverse(self, source):
        return idstn(dstn(source, type=1, norm="ortho")/self.ell, type=1, norm="ortho")

    def flux(self, potential):
        # Sum the outgoing normal difference from interior cells to the
        # grounded boundary, weighted by the corresponding face areas.
        return self.h*sum(np.sum(np.take(potential, [0,-1], axis=d)) for d in range(3))

    def squared_field(self, potential):
        padded = np.pad(potential, 1)
        total = np.zeros_like(potential)
        for axis in range(3):
            for offset in [-1,1]:
                slices = [slice(1,-1)]*3
                slices[axis] = slice(None,-2) if offset == -1 else slice(2,None)
                total += (padded[tuple(slices)] - potential)**2/(2*self.h**2)
        return total


def fixed_point(initial, update):
    value = initial
    for _ in range(200):
        new = update(value)
        if np.max(abs(new-value)) < 3e-15:
            return new
        value = new
    raise RuntimeError("static clock iteration failed to converge")


def harmonic_clocks(box, rest, shear2, g, boundary_scale=1.):
    a = g/4
    correction = fixed_point(np.zeros_like(rest), lambda v: box.inverse(
        a*rest/(boundary_scale+v) + g*g*shear2/(8*(boundary_scale+v)**7)))
    return boundary_scale+correction, box.flux(correction)/a


def check_local_charge():
    g = 1.2
    previous = None
    for size in [15, 31, 63]:
        box = GroundedCube(size)
        rest = 5*np.prod(np.sin(np.pi*box.grid), axis=0)**2
        shear2 = np.prod(np.sin(2*np.pi*box.grid), axis=0)**2
        phi = fixed_point(np.zeros_like(rest), lambda v: box.inverse(
            np.exp(-g*v/2)*rest + (g/2)*np.exp(-2*g*v)*shear2 +
            (g/4)*box.squared_field(v)))
        psi, _ = harmonic_clocks(box, rest, shear2, g)
        error = np.max(abs(np.exp(g*phi/4)-psi))
        if previous is not None:
            assert error < 0.32*previous
        previous = error
        print(f"interior {size:2d}^3  electric charge vs conformal solution {error:.3g}")


def check_boundary_readout():
    box = GroundedCube(25)
    rest = 2*np.prod(np.sin(np.pi*box.grid), axis=0)**2
    shear2 = (box.grid[0]-0.3)**2 * rest
    test = np.exp(-70*np.sum((box.grid-np.array([0.3,0.5,0.4])[:,None,None,None])**2, axis=0))
    g = 1.7
    psi, _ = harmonic_clocks(box, rest, shear2, g)
    potential = g*rest/(4*psi**2) + 7*g*g*shear2/(8*psi**8)
    w = fixed_point(np.ones_like(rest), lambda v: 1-box.inverse(potential*v))
    eps = 0.0005
    _, plus = harmonic_clocks(box, rest+eps*test, shear2, g)
    _, minus = harmonic_clocks(box, rest-eps*test, shear2, g)
    slope = (plus-minus)/(2*eps)
    predicted = box.h**3*np.sum(w/psi*test)
    bare = box.h**3*np.sum(test/psi**2)
    assert abs(slope-predicted) < 5e-10 and abs(slope-bare) > 1e-7
    wp, _ = harmonic_clocks(box, rest, shear2, g, 1+eps)
    wm, _ = harmonic_clocks(box, rest, shear2, g, 1-eps)
    assert np.max(abs((wp-wm)/(2*eps)-w)) < 6e-8
    print(f"boundary test  measured {slope:.10f}  dressed {predicted:.10f}  bare {bare:.10f}")

    centers = [[0.28,0.37,0.51], [0.71,0.42,0.51], [0.53,0.72,0.43]]
    densities = [50*np.exp(-180*np.sum((box.grid-np.array(center)[:,None,None,None])**2, axis=0))
                 for center in centers]
    wells = [box.inverse(source) for source in densities]
    previous = None
    for g in [1., 0.4, 0.16, 0.064, 0.0256]:
        connected = 0.
        for count in [1, 2, 3]:
            for sites in combinations(range(3), count):
                arr = sum(densities[i] for i in sites)
                _, energy = harmonic_clocks(box, arr, np.zeros_like(arr), g)
                connected += (-1)**(3-count)*energy
        leading = 4*(g/4)**2*box.h**3*sum(
            np.sum(densities[i]*wells[(i+1)%3]*wells[(i+2)%3]) for i in range(3))
        print(f"g={g:.2f}  connected three-source energy / leading term {connected/leading:.7f}")
        error = abs(connected/leading-1)
        if previous is not None:
            assert error < 0.48*previous
        previous = error
    assert previous < 0.005


def check_fixed_area_exterior():
    # Analytic check in isotropic and areal radius, plus a discrete
    # area/length conductance measurement between two spherical screens.
    r, a = sy.symbols("r a", positive=True)
    psi = 1+a/r
    lapse = (1-a/r)/psi
    area_radius = r*psi**2
    assert sy.simplify(lapse**2 - (1-4*a/area_radius)) == 0
    assert sy.simplify(sy.diff(area_radius,r)**2/lapse**2 - psi**4) == 0
    assert sy.simplify(sy.diff(r**2*psi**2*sy.diff(lapse,r),r)) == 0
    assert sy.simplify(sy.diff(r**2*psi**2*sy.diff(psi**-2,r),r)) != 0
    previous = None
    for cells in [24, 48, 96, 192]:
        radius = np.linspace(1, 8, cells+1)
        mid = (radius[1:] + radius[:-1])/2
        conductance = mid**2*(1+1/mid)**2/(radius[1]-radius[0])
        predicted = (radius-1)/(radius+1)
        bands = np.zeros((3,cells-1))
        bands[1] = conductance[:-1]+conductance[1:]
        bands[0,1:] = -conductance[1:-1]
        bands[2,:-1] = -conductance[1:-1]
        source = np.zeros(cells-1)
        source[-1] = conductance[-1]*predicted[-1]
        measured = solve_banded((1,1), bands, source)
        error = np.max(abs(measured-predicted[1:-1]))
        if previous is not None:
            assert error < previous*0.27
        previous = error
    print(f"fixed-area lapse  192-shell error {error:.3g}")


def check_shear_charge():
    # Solve the three charge equations independently in a five-dimensional
    # orthonormal symmetric-tracefree frame.
    basis = [np.diag([1.,-1,0])/np.sqrt(2), np.diag([1.,1,-2])/np.sqrt(6)]
    for i,j in combinations(range(3), 2):
        matrix = np.zeros((3,3))
        matrix[i,j] = matrix[j,i] = 1/np.sqrt(2)
        basis.append(matrix)
    rng = np.random.default_rng(147)
    for _ in range(20):
        n = rng.normal(size=3)
        n /= np.linalg.norm(n)
        current = rng.normal(size=3)
        div = np.stack([matrix @ n for matrix in basis], axis=1)
        fitted = np.linalg.lstsq(div, current, rcond=None)[0]
        expected = 2*np.linalg.norm(current)**2 - (n @ current)**2/2
        assert np.linalg.norm(div @ fitted-current) < 1e-13
        assert abs(fitted @ fitted-expected) < 2e-13
    # Eliminate the potential relative to one coordinate volume. The
    # curvature and lapse readouts must hold also at non-unit scale.
    g, psi, energy, stress, shear, lapse, scalar = sy.symbols(
        "g psi E S shear2 N Rbar", positive=True)
    source = g*psi**5*energy/4 + g**2*shear/(8*psi**7)
    lap_psi = scalar*psi/8-source
    lap_w = (scalar/8 + g*psi**4*(energy+2*stress)/4
             + 7*g**2*shear/(8*psi**8))*psi*lapse
    assert sy.simplify((scalar*psi-8*lap_psi)/psi**5
                       -g**2*shear/psi**12-2*g*energy) == 0
    assert sy.simplify((lap_w-lapse*lap_psi)/psi**5 -
                       lapse*(g*(energy+stress)/2+g**2*shear/psi**12)) == 0


def check_reference_units():
    rng = np.random.default_rng(149)
    edges = rng.uniform(0.1, 1, size=(8,8))
    edges = np.triu(edges, 1)
    edges += edges.T.copy()
    old = np.diag(edges.sum(axis=1) + rng.uniform(-0.15, 0.75, size=8)) - edges
    theta = rng.uniform(0.7, 1.4, size=8)
    volumes = rng.uniform(0.3, 1.2, size=8)
    test = rng.normal(size=8)
    bonds = theta[:,None]*edges*theta
    new = np.diag(bonds.sum(axis=1) + theta*(old @ theta))-bonds
    assert np.max(abs(new @ (test/theta)/(volumes*theta**6)
                      -(old @ test)/(volumes*theta**5))) < 1e-13

    # On the unit three-sphere an exact radial shell has area 4*pi*sin(r)^2.
    # Test both the constant mode and the first embedding-coordinate harmonic.
    previous = None
    for h in [0.4, 0.2, 0.1, 0.05]:
        p = 3*(h/2-np.sin(2*h)/4)/h**3
        values = 10/h**2*(1-np.array([p**(3/8),
                                      (np.sin(h)/h)**3*p**(-5/8)]))
        error = np.linalg.norm(values - [0.75, 3.75], ord=np.inf)
        if previous is not None:
            assert error < previous*0.26
        previous = error
    print(f"proper-neighbor eigenvalues at h=0.05  {values}  targets [0.75, 3.75]")


def check_finite_self_charge_register():
    # Two interior sites, unit edges to grounded end sites. In the locked
    # subspace link electric readings are the differences of the site readings.
    g = 1.2
    tau = 0.7
    density = np.array([0.30, 0.12])
    shear2 = np.array([0.09, 0.04])

    def residual(first, second, period=None):
        def stored(field):
            if period is None:
                return field**2
            return (period/np.pi*np.sin(np.pi*field/period))**2
        middle = stored(first-second)
        local = [first, second]
        storage = [stored(first)+middle, stored(second)+middle]
        divergence = [2*first-second, 2*second-first]
        return [divergence[i] - g*storage[i]/8
                - density[i]*np.exp(-g*local[i]/2)
                - g*shear2[i]*np.exp(-2*g*local[i])/2 for i in range(2)]

    truth = root(lambda s: residual(*s), [0.25,0.20])
    assert truth.success and np.linalg.norm(residual(*truth.x)) < 1e-10
    # Exact lowest qubit energy for each control word. Use sin(x)^2 for
    # 1-cos(2x), avoiding loss of precision at the minimum.
    for resolution in [40, 120, 360, 1080]:
        grid = np.arange(0, resolution//2+1)/resolution
        x, y = grid[:,None], grid[None,:]
        r1, r2 = residual(x, y, period=8*resolution)
        assert max(abs(r1).max(), abs(r2).max())*tau < np.pi
        energy = 2*(np.sin(tau*r1/4)**2 + np.sin(tau*r2/4)**2)
        idx = np.unravel_index(np.argmin(energy), energy.shape)
        selected = np.array([grid[idx[0]], grid[idx[1]]])
        assert np.linalg.norm(selected-truth.x, np.inf) < 1.5/resolution
        print(f"clock step 1/{resolution:4d}  phase-pin energy {energy[idx]:.3g}"
              f"  field error {np.linalg.norm(selected-truth.x, np.inf):.3g}")


def check_bent_slices():
    rng = np.random.default_rng(151)
    for _ in range(16):
        a = rng.normal(size=(3,3))
        rate = (a+a.T)/2
        # First derivatives of the induced metric vanish at zero slope.
        metric_second = -np.einsum("mi,nj->mnij", rate, rate) - np.einsum("ni,mj->mnij", rate, rate)
        scalar = np.einsum("ijij", metric_second) - np.einsum("iijj", metric_second)
        trace = np.trace(rate)
        shear = rate - np.eye(3)*trace/3
        assert abs(scalar + 2*trace**2/3 - np.sum(shear**2)) < 1e-13
        vectors = rng.normal(size=(5,3))
        third = np.einsum("mi,mj,mk->ijk", vectors, vectors, vectors)
        grad_trace = np.einsum("ijj->i", third)
        grad_shear = third - np.einsum("k,ij->kij", grad_trace, np.eye(3))/3
        assert np.linalg.norm(np.einsum("jij->i", grad_shear) - 2*grad_trace/3) < 1e-13
    print("flat spacetime bends: scalar and momentum trace calibrations passed")


if __name__ == "__main__":
    check_local_charge()
    check_boundary_readout()
    check_fixed_area_exterior()
    check_shear_charge()
    check_reference_units()
    check_finite_self_charge_register()
    check_bent_slices()
