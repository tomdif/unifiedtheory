"""Check a causal gamma detector on the actual exchange-dimer spin matrices."""

from math import gamma, pi, sqrt

import numpy as np
from scipy.integrate import quad

from tensor_null_clock_exchange_corner import spin_operators
from tensor_null_clock_exchange_tower import reference_cell


def transfer(frequency, tau, shape):
    return (1+1j*tau*frequency)**(-shape)


def check_causal_response(tau, shape):
    def kernel(t):
        return t**(shape-1)*np.exp(-t/tau)/(gamma(shape)*tau**shape)

    for frequency in (0., .5, 2.):
        real, _ = quad(lambda t: kernel(t)*np.cos(frequency*t), 0, np.inf)
        imag, _ = quad(lambda t: -kernel(t)*np.sin(frequency*t), 0, np.inf)
        np.testing.assert_allclose(real+1j*imag, transfer(frequency,tau,shape), atol=1e-9)


def parseval_bound(labels, norm_x, strength, tau, shape):
    """Upper bound on the squared operator norm into L²(dt/4π) over one period."""
    labels = np.asarray(labels, dtype=float)
    weights = abs(transfer(labels,tau,shape))**2+abs(transfer(labels/2,tau,shape))**2/4
    # Each signed frequency has at most two contributors. A fixed local
    # spectral shift has orthogonal source and target blocks and norm ≤ ||x||.
    return 4*strength*norm_x**2*np.sum(labels*weights)


def check_spin_spectrum(cell, labels, strength, tau, shape):
    energy_local, x_local, vacuum_local, _ = cell
    local_gap = energy_local[:,None]-energy_local[None,:]
    actual = {g for g in np.unique(local_gap) if np.linalg.norm(x_local*(local_gap==g))>1e-12}
    assert actual == {-1., -.5, 0., .5, 1.}
    energy = np.zeros(16**len(labels))
    x = np.zeros((energy.size,energy.size), dtype=complex)
    vacuum = np.array([1.])
    for i,n in enumerate(labels):
        left, right = np.eye(16**i), np.eye(16**(len(labels)-1-i))
        energy += n*np.repeat(np.tile(energy_local,len(left)),len(right))
        x += sqrt(strength/n)*np.kron(np.kron(left,x_local),right)
        vacuum = np.kron(vacuum,vacuum_local)
    gaps = energy[:,None]-energy[None,:]
    detector = 1j*gaps*transfer(gaps,tau,shape)*x
    np.testing.assert_allclose(detector,detector.conj().T, atol=1e-14)
    period_average = (detector @ detector)*(gaps==0)
    # Construct the exact positive Parseval sum independently of the product above.
    terms = []
    for frequency in sorted({n*r for r in (-1.,-.5,.5,1.) for n in labels}):
        component = (gaps==frequency)*detector
        terms.append(component.conj().T @ component)
    np.testing.assert_allclose(sum(terms), period_average, atol=3e-14)
    v = strength*sum(n*abs(transfer(n,tau,shape))**2 for n in labels)
    np.testing.assert_allclose(period_average @ vacuum, v*vacuum, atol=2e-14)
    eigenvalues = np.linalg.eigvalsh(period_average)
    bound = parseval_bound(labels,np.linalg.norm(x_local,2),strength,tau,shape)
    assert eigenvalues[0] > -1e-12 and eigenvalues[-1] <= bound
    print(f"cells {labels}, p={shape:.2f}: vacuum {v:.7f}, "
          f"period norm {eigenvalues[-1]:.7f}, Parseval bound {bound:.7f}")


def check_cutoff_rate(strength, tau, shape):
    cutoff = 2**18
    n = np.arange(1,2*cutoff+1, dtype=float)
    v = strength*np.cumsum(n*abs(transfer(n,tau,shape))**2)
    power = 2-2*shape
    dyadic = v[-1]-v[cutoff-1]
    limit = (2**power-1)/power if power else np.log(2)
    ratio = dyadic/(strength*tau**(-2*shape)*cutoff**power*limit)
    assert abs(ratio-1)<3e-6
    print(f"p={shape:.2f}: v_M at {cutoff} and {2*cutoff} "
          f"= {v[cutoff-1]:.7f}, {v[-1]:.7f}; shell/asymptotic {ratio:.8f}")
    if shape>1:
        norm_x = np.sqrt(3)
        finite_tail = parseval_bound(n[cutoff:],norm_x,strength,tau,shape)
        # ∑_{n>N} n^(1−2p) ≤ ∫_N^∞ x^(1−2p) dx.
        infinite_tail_bound = (4*strength*norm_x**2*(1+2**(2*shape-2))
                               *tau**(-2*shape)*cutoff**power/(-power))
        assert finite_tail <= infinite_tail_bound
        print(f"p={shape:.2f}: period-average bound beyond {cutoff} = {infinite_tail_bound:.8f}")


def check_common_dark(tau, shape):
    axes = spin_operators(.5)
    spins = [[np.kron(np.kron(np.eye(2**j),op),np.eye(2**(3-j))) for op in axes]
             for j in range(4)]
    h = .75*np.eye(16)+.5*sum(spins[j][a] @ spins[j+1][a] for j in (0,2) for a in range(3))
    up, mid, down = np.eye(4)[0], (np.eye(4)[1]+np.eye(4)[2])/sqrt(2), np.eye(4)[3]
    dark = (np.kron(up,down)-np.kron(mid,mid)+np.kron(down,up))/sqrt(3)
    for a in range(3):
        np.testing.assert_allclose(sum(site[a] for site in spins) @ dark,0,atol=1e-14)
    np.testing.assert_allclose(h @ dark,dark,atol=1e-14)
    energies, basis = np.linalg.eigh(h)
    energies = np.rint(2*energies)/2
    gaps = energies[:,None]-energies[None,:]
    polarizations = [np.diag([1,-1,0])/sqrt(2), np.diag([1,1,-2])/sqrt(6)]
    for a,b in ((0,1),(1,2),(0,2)):
        matrix = np.zeros((3,3))
        matrix[a,b] = matrix[b,a] = 1/sqrt(2)
        polarizations.append(matrix)
    residual = 0.
    for e in polarizations:
        x = 4*sum(e[i,j]*(spins[0][i] @ spins[2][j]) for i in range(3) for j in range(3))
        detector = 1j*gaps*transfer(gaps,tau,shape)*(basis.conj().T @ x @ basis)
        for t in (0.,.27,3.9):
            residual = max(residual,np.linalg.norm((np.exp(1j*gaps*t)*detector) @
                                                   (basis.conj().T @ dark)))
    assert residual<2e-14
    print(f"common triplet-triplet singlet: largest derivative residual {residual:.2e}")


def check_energy_uncertainty(cell, strength, tau, shape):
    """Test the in-phase vacuum transition against the actual detector current."""
    energies, x, vacuum, _ = cell
    u = x @ vacuum
    create = np.outer(u, vacuum.conj())
    labels = np.array([7, 11])
    gains = transfer(labels, tau, shape)
    d = np.sqrt(strength*labels)*abs(gains)
    gaps = labels[:, None, None]*(energies[:, None]-energies)
    derivatives = (1j*gaps*transfer(gaps, tau, shape)*x
                   * np.sqrt(strength/labels)[:, None, None])
    # Coherence in each cell and entanglement between the two cells.
    psi = (sqrt(.995)*np.outer(vacuum, vacuum)+sqrt(.002)*np.outer(u, vacuum)
           +sqrt(.001)*np.outer(vacuum, u)+1j*sqrt(.002)*np.outer(u, u))
    excitation = 1-np.array([np.linalg.norm(vacuum.conj()@psi)**2,
                              np.linalg.norm(psi@vacuum.conj())**2])
    local_norms = np.array([np.linalg.norm(op, 2) for op in derivatives])
    # Pure-vacuum trace distance is at most 2 sqrt(e_n). Distinct cells commute.
    comm_lower = 2*(d@d)-4*np.sum(d*local_norms*np.sqrt(excitation))
    assert comm_lower > 0

    def moments(t):
        current = derivatives*np.exp(1j*gaps*t)
        phase = np.exp(1j*labels*t)*gains/abs(gains)
        tag = phase[:, None, None]*create
        tag = tag+tag.conj().swapaxes(-1, -2)
        local_comm = [-2*np.vdot(op@vacuum, y@vacuum).imag for op, y in zip(current, tag)]
        np.testing.assert_allclose(local_comm, 2*d, atol=1e-13)
        dpsi = current[0]@psi+psi@current[1].T
        ypsi = d[0]*(tag[0]@psi)+d[1]*(psi@tag[1].T)
        comm = -2*np.vdot(dpsi, ypsi).imag
        assert comm >= comm_lower-1e-13
        return np.array([np.vdot(dpsi, dpsi).real, np.vdot(ypsi, ypsi).real, comm])

    full = np.mean([moments(4*pi*j/128) for j in range(128)], axis=0)
    # The tag has signed frequencies ±7 and ±11. Each local Schmidt vector
    # lies in span{vacuum,u}, so Parseval attains the upper bound in this test.
    np.testing.assert_allclose(full[1], d@d, atol=1e-13)
    start, stop = .37, 2.11
    nodes, weights = np.polynomial.legendre.leggauss(64)
    sample = (start+stop+(stop-start)*nodes)/2
    current_sq, tag_sq, comm = (stop-start)/2*(weights@np.array([moments(t) for t in sample]))
    lower = comm**2/(4*tag_sq)
    assert current_sq >= lower-1e-13 and lower > 0
    assert tag_sq <= 4*pi*(d@d)+1e-13
    print(f"entangled two-cell tag: full-period mean norm² {full[1]:.8f}, "
          f"interior current integral {current_sq:.8f} ≥ commutator bound {lower:.8f}")
    # With the first M cells dark and the remaining cells in vacuum,
    # E=M(M+1)/2 and the interval-mean derivative norm² is Σ_{n>M} d_n².
    # The summand decreases at large n, so integration at M and M+1
    # encloses the infinite sum. Both bounds have limiting power E^(1-p).
    def integral_tail(m):
        return strength*(1+(tau*m)**2)**(1-shape)/(2*tau**2*(shape-1))
    m = 2**15
    energy_ratio = (2*m)*(2*m+1)/(m*(m+1))
    slopes = np.log([integral_tail(2*m+1)/integral_tail(m),
                     integral_tail(2*m)/integral_tail(m+1)])/np.log(energy_ratio)
    assert max(abs(slopes-(1-shape))) < 2e-5
    print(f"dark-head mean-energy slope for the first-shear square: "
          f"[{slopes[0]:.8f}, {slopes[1]:.8f}], limit {1-shape:g}")


if __name__ == "__main__":
    gamma_strength, detector_time = .7, .6
    sample_cell = reference_cell()
    for order in (.75, 1., 1.25):
        check_causal_response(detector_time, order)
        for active in ([1],[1,2]):
            check_spin_spectrum(sample_cell,active,gamma_strength,detector_time,order)
        check_cutoff_rate(gamma_strength,detector_time,order)
    check_common_dark(detector_time,1.25)
    check_energy_uncertainty(sample_cell,gamma_strength,detector_time,1.25)
