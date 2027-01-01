"""Flagged spin-screen shape stiffness and the energy of vacuum-tangent waves."""

from itertools import product

import numpy as np
from scipy.linalg import eigh, null_space

from holomorphic_tensor_phase_audit import finite_operators
from tensor_squeezed_plane import disk_overlap, precision, shear, vacuum


def flagged_spin(area, z, capacity, states):
    v = vacuum(capacity, shear(z.real, z.imag), states)
    return np.r_[np.sqrt(1-area), np.sqrt(area)*v]


def area_shape_readout():
    area, second_area = .29, .53
    z, w = .25+.17j, -.14+.21j
    prob = disk_overlap(z, w)
    gaussian_amplitude = np.sqrt((1-area)*(1-second_area)) + np.sqrt(area*second_area*prob)
    energies = []
    for capacity in (4, 8, 16, 32):
        states, _ = finite_operators(2, 2, capacity, capacity)
        first = flagged_spin(area, z, capacity, states)
        second = flagged_spin(second_area, w, capacity, states)
        np.testing.assert_allclose(np.vdot(first[1:], first[1:]), area)
        # SWAP sends the coefficient matrix of a bipartite ket to its transpose.
        pair = np.outer(first, second)
        energy = np.vdot(pair, pair-pair.T).real
        np.testing.assert_allclose(energy, 1-abs(first@second)**2, atol=3e-14)
        energies.append(energy)
    limit = 1-gaussian_amplitude**2
    errors = np.abs(np.array(energies)-limit)
    assert np.all(errors[1:] < errors[:-1]) and errors[-1] < .003
    velocity = .23-.27j
    area_velocity = .24
    eps = 2.e-4
    g = precision(shear(z.real, z.imag))
    left, right = [z+sign*eps*velocity for sign in (-1, 1)]
    dg = (precision(shear(right.real,right.imag))-precision(shear(left.real,left.imag)))/(2*eps)
    shape_metric = np.trace(np.linalg.matrix_power(np.linalg.solve(g,dg),2))/8
    expected = area_velocity**2/(4*area*(1-area))+area*shape_metric
    def measured(step):
        b = area + step*area_velocity
        amplitude = np.sqrt((1-area)*(1-b))+np.sqrt(area*b*disk_overlap(z,z+step*velocity))
        return (1-amplitude**2)/step**2
    np.testing.assert_allclose((measured(eps)+measured(-eps))/2, expected, rtol=1e-6)
    for a in (.15, .29, .56, .81):
        # Only change the shape at fixed independently measured occupation.
        cost = 1-(1-a+a*np.sqrt(disk_overlap(z,z+eps*velocity)))**2
        np.testing.assert_allclose(cost/(a*eps**2), shape_metric, rtol=5e-5)
    print(f"Flagged SWAP link: measured stiffness {expected:.8f}; finite-R errors {errors}")


def positive_three_site_probe():
    # A positive three-spin interaction with a generic matrix on the part orthogonal
    # to symmetric triples. It mixes a one-site spin tangent with other excitations.
    bits = np.array(list(product(range(2),repeat=3)))
    symmetric = np.array([(bits.sum(axis=1)==n).astype(float) for n in range(4)]).T
    complement = null_space(symmetric.T)
    rng = np.random.default_rng(18977)
    couplings = rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))
    local = complement@(np.eye(4)+couplings.conj().T@couplings)@complement.T
    local /= np.linalg.norm(local,2)
    ring = 9
    full = np.zeros((2**ring,2**ring),dtype=complex)
    order = np.arange(2**ring).reshape([2]*ring)
    for start in range(ring):
        places = [(start+j)%ring for j in range(3)]
        labels = order.transpose(places+[x for x in range(ring) if x not in places]).reshape(8,-1)
        for row, col in product(range(8),repeat=2):
            full[labels[row],labels[col]] += local[row,col]
    energies, vectors = eigh(full)
    assert energies[0] > -2e-14
    one_site = np.array([2**(ring-1-x) for x in range(ring)])
    block = full[np.ix_(one_site,one_site)]
    coords = np.arange(ring)
    signed_positions = (coords+ring//2)%ring-ring//2
    constant = np.sum(np.abs(block[0,:])*signed_positions**2)
    momentum = 2*np.pi/ring
    for k in (0, momentum, -momentum, 2*momentum):
        psi = np.zeros(2**ring,dtype=complex)
        psi[one_site] = np.exp(1j*k*coords)/np.sqrt(ring)
        weights = abs(vectors.conj().T@psi)**2
        mean = weights@energies
        assert -1e-13 < mean <= constant*k**2+1e-12
        if k==momentum:
            width = weights@((energies-mean)**2)
            threshold = abs(k)
            above = weights[energies>=threshold].sum()
            assert width>.001 and 0 < above < mean/threshold+1e-12
            print(f"Mixing three-site interaction: k={k:.6f}, mean energy={mean:.7f}, "
                  f"variance={width:.7f}, spectral fraction above |k|={above:.7f}")


if __name__=="__main__":
    area_shape_readout()
    positive_three_site_probe()
