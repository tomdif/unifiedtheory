"""A four-site SU(2) link walker with an onsite conjugate-color singlet."""

import numpy as np
from scipy.linalg import expm, null_space
from scipy.optimize import brentq


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
BELL = np.eye(2).ravel()/np.sqrt(2)
TRIPLET = np.eye(4) - np.outer(BELL, BELL)
GAMMA = 2-2*np.cos(np.pi/9)


def su2(vec):
    theta = np.linalg.norm(vec)
    return np.cos(theta)*np.eye(2) - 1j*np.sinc(theta/np.pi)*np.einsum("i,ijk->jk",vec,PAULI)


def local_parent(links, delta, weak, root_pin=True):
    """Every assembled term uses only its own link, or a single vertex."""
    result = np.zeros((16, 16), dtype=complex)
    for source, (link, rate) in enumerate(zip(links, [delta, delta, delta, weak])):
        target = (source+1) % 4
        difference = np.zeros((4,16), dtype=complex)
        difference[:,4*source:4*source+4] = -np.kron(link, np.eye(2))
        difference[:,4*target:4*target+4] = np.eye(4)
        result += rate*(difference.conj().T @ difference)
    if root_pin:
        result[:4, :4] += delta*TRIPLET
    return result


def independent_prediction(links, delta, weak):
    flat = np.zeros((4,4))
    for i, rate in enumerate([delta,delta,delta,weak]):
        row = np.zeros(4)
        row[i],row[(i+1)%4] = 1,-1
        flat += rate*np.outer(row,row)
    nonzero = np.linalg.eigvalsh(flat)[1:]
    loop = np.linalg.multi_dot(list(reversed(links)))
    # More accurate than 1-ReTr(W)/2 at small holonomy angle.
    mismatch = np.linalg.norm(loop-np.eye(2))**2/4
    conductance = 1/(3/delta+1/weak)
    target = conductance*mismatch/2
    if target == 0:
        return 0., target
    def secular(energy):
        return energy*np.prod(1-energy/nonzero)-target
    return brentq(secular,0.,1.01*weak,xtol=2e-14), target


def check_random_links():
    rng = np.random.default_rng(740219)
    for a in (.48,.31,.19):
        delta = a**-4
        kappa = .22
        weak = 4*kappa*a/(1-12*kappa*a/delta)
        worst = 0.
        smallest_gap = np.inf
        for _ in range(20):
            links = [su2(rng.normal(0,1.7,3)) for i in range(4)]
            full = local_parent(links, delta, weak)
            eigen = np.linalg.eigvalsh(full)
            predicted, target = independent_prediction(links,delta,weak)
            np.testing.assert_allclose(eigen[0],predicted,atol=3e-12)
            assert eigen[1]-eigen[0] >= GAMMA*delta - weak - 1e-12
            worst = max(worst,abs(eigen[0]-target))
            smallest_gap = min(smallest_gap,(eigen[1]-eigen[0])/delta)
            gauges = [su2(rng.normal(0,.8,3)) for i in range(4)]
            transformed = [gauges[(i+1)%4]@u@gauges[i].conj().T for i,u in enumerate(links)]
            change = np.zeros_like(full)
            for i,gi in enumerate(gauges):
                change[4*i:4*i+4,4*i:4*i+4] = np.kron(gi,gauges[0].conj())
            np.testing.assert_allclose(local_parent(transformed,delta,weak),change@full@change.conj().T,
                                       rtol=1e-12,atol=4e-12)
        print(f"a={a:.2f}, worst all-angle error from requested Wilson cost {worst:.7g}, "
              f"minimum actual gap / Delta {smallest_gap:.6f}")


def check_flat_hessian():
    a,kappa = .38,.4
    delta = a**-4
    weak = 4*kappa*a/(1-12*kappa*a/delta)
    generators = np.array([[.3,.2,-.1],[-.4,.1,.8],[.6,-.1,.15],[.12,.2,.03]])
    target = kappa*a*np.linalg.norm(generators.sum(axis=0))**2
    def coeff(h):
        def energy(t):
            return np.linalg.eigvalsh(local_parent([su2(t*v) for v in generators],delta,weak))[0]
        return (energy(h)+energy(-h)-2*energy(0))/(2*h*h)
    measured = (4*coeff(.005)-coeff(.01))/3
    np.testing.assert_allclose(measured,target,rtol=5e-7)
    bare = np.linalg.eigvalsh(local_parent([np.eye(2)]*4, delta, weak, root_pin=False))
    pinned = np.linalg.eigvalsh(local_parent([np.eye(2)]*4,delta,0.))
    assert np.count_nonzero(np.abs(bare)<1e-10) == 4
    np.testing.assert_allclose(pinned[1]/delta,GAMMA,atol=1e-13)
    print(f"Noncommuting four-link quadratic coefficient {measured:.9f}, "
          f"exact {target:.9f}; three-edge pinned gap / Delta {pinned[1]/delta:.9f}")


def native_operator_read(links,delta,weak):
    link_dimension = 2
    site = 4*link_dimension
    hold = np.kron(BELL[:, None], np.eye(link_dimension))
    isometry = []
    parent = np.zeros((4*site,4*site),dtype=complex)
    weak_perturbation = None
    for source,link in enumerate(links):
        lifted = np.einsum("aibj,xy->axibyj",link.reshape(2,2,2,2),np.eye(2)).reshape(site,site)
        difference = np.zeros((site,4*site),dtype=complex)
        difference[:,source*site:(source+1)*site] = -lifted
        target = (source+1)%4
        difference[:,target*site:(target+1)*site] = np.eye(site)
        term = (weak if source==3 else delta)*(difference.conj().T@difference)
        parent += term
        if source==3:
            weak_perturbation = term
        isometry.append(hold/2)
        hold = lifted@hold
    parent[:site,:site] += delta*np.kron(TRIPLET,np.eye(link_dimension))
    isometry = np.vstack(isometry)
    complement = null_space(isometry.conj().T)
    loop = np.linalg.multi_dot(list(reversed(links)))
    color_trace = np.einsum("aiaj->ij",loop.reshape(2,2,2,2))/2
    wilson = weak/2*(np.eye(link_dimension)-(color_trace+color_trace.conj().T)/2)
    np.testing.assert_allclose(isometry.conj().T @ parent @ isometry,wilson,atol=3e-13)
    coupling = complement.conj().T@weak_perturbation@isometry
    high = complement.conj().T@parent@complement
    energies = np.linalg.eigvalsh(parent)
    for energy in energies[:link_dimension]:
        correction = coupling.conj().T@np.linalg.solve(high-energy*np.eye(len(high)),coupling)
        assert np.linalg.eigvalsh(2*weak*wilson/(GAMMA*delta-energy)-correction)[0] > 0
        assert np.min(np.abs(np.linalg.eigvalsh(wilson-correction)-energy)) < 1e-12
    assert energies[link_dimension]>=GAMMA*delta-1e-11
    return energies,wilson


def check_quantum_links():
    # Each edge acts on the same two-dimensional quantum register. Operator
    # ordering therefore matters even after tracing the walker's color.
    rng = np.random.default_rng(337)
    links = []
    for _ in range(4):
        coefficients = rng.normal(0,.5,(3,3))
        generator = sum(coefficients[i,j]*np.kron(PAULI[i],PAULI[j]) for i in range(3) for j in range(3))
        links.append(expm(-1j*generator))
    energies,wilson = native_operator_read(links,80.,.4)
    link_dimension = 2
    print("Shared noncommuting register, low levels", energies[:link_dimension],
          "compressed Wilson levels",np.linalg.eigvalsh(wilson),
          "first outside level",energies[link_dimension])


def check_quantum_marker():
    delta, weak = 50., .22
    swap = np.eye(4).reshape(2,2,2,2).swapaxes(0,1).reshape(4,4)
    local_rotations = [[.12,.02,-.04],[.3,-.12,.02],[-.22,.08,.17],[.25,-.1,.09]]
    links = [su2(np.array(v)) for v in local_rotations]
    loop = np.linalg.multi_dot(list(reversed(links)))
    elementary = [np.kron(u,np.eye(2)) for u in links]
    elementary[-1] = 1j*swap@elementary[-1]
    energies, measured = native_operator_read(elementary,delta,weak)
    vector = np.real(1j*np.einsum("iab,ba->i",PAULI,loop)/2)
    target = weak*np.eye(2)/2 - weak*np.einsum("i,iab->ab",vector,PAULI)/4
    np.testing.assert_allclose(measured,target,atol=1e-13)
    print("Axis-free marker, flux vector",vector,"compressed / physical level splitting",
          np.diff(np.linalg.eigvalsh(measured))[0],energies[1]-energies[0])


def check_oriented_base_reading():
    delta, weak = 12., .17
    n = np.array([0., 0., 1.])
    m = np.array([0., 1., 0.])
    target_direction = np.array([.3, -.4, .75])
    def ground(direction, probe, t):
        compare = su2(np.pi*direction/2)
        return np.linalg.eigvalsh(local_parent([su2(t*probe),np.eye(2),np.eye(2),compare.conj().T],
                                             delta,weak))[0]
    step = 3e-4
    calibration = -(ground(n,n,step)-ground(n,n,-step))/(2*step)
    flat = ground(n,n,0.)
    for weight in (.2,.58,.86):
        comparators = [weight*n+sign*np.sqrt(1-weight**2)*m for sign in (1,-1)]
        average = lambda t: sum(ground(v,target_direction,t) for v in comparators)/2
        slope = (average(step)-average(-step))/(2*step)
        np.testing.assert_allclose(average(0.),flat,atol=1e-13)
        np.testing.assert_allclose(-slope/calibration,weight*(n@target_direction),rtol=3e-7)
        print(f"Paired local rod bias {weight:g}, common flat cost {flat:.8f}, "
              f"normalized slope {-slope/calibration:.8f}")


if __name__ == "__main__":
    check_flat_hessian()
    check_random_links()
    check_quantum_links()
    check_oriented_base_reading()
    check_quantum_marker()
