"""Compare the spin-vacuum strain susceptibility with the full many-spin Hamiltonian."""
import numpy as np
from scipy import sparse
from scipy.linalg import eigh
from scipy.sparse.linalg import eigsh


def chain(sites, gain):
    dimension = 2**sites
    labels = np.arange(dimension)
    blank = np.zeros(dimension)
    blank[0] = 1
    counts = [(labels >> site) & 1 for site in range(sites)]
    free = np.diag(np.sum(counts, axis=0)).astype(float)
    flip = []
    for i in range(sites):
        j = (i+1) % sites
        unequal = counts[i] ^ counts[j]
        swapped = labels ^ (unequal << i) ^ (unequal << j)
        free[labels, labels] += gain
        free[labels, swapped] -= gain
        flip.append(np.eye(dimension)[labels ^ (1 << i)])
    return free, np.array(flip), 1-np.array(counts), blank


def check():
    sites, gain = 6, .4
    free, flip, vacant, blank = chain(sites, gain)
    eigenvalues, states = eigh(free)
    assert abs(eigenvalues[0]) < 1e-14 and min(eigenvalues[1:]) > .99
    for momentum in range(sites//2+1):
        k = 2*np.pi*momentum/sites
        shape = np.cos(k*np.arange(sites))
        shape /= np.linalg.norm(shape)
        first = -np.einsum("x,xij->ij", shape, flip)
        second = np.diag(shape**2 @ vacant)
        weights = abs(states[:, 1:].T @ first @ blank)**2
        delta = 1+gain*4*np.sin(k/2)**2
        assert abs(sum(weights)-1) < 1e-13
        assert sum(weights[abs(eigenvalues[1:]-delta)>1e-10]) < 1e-24
        for omega in (.2+.01j, .82+.04j, 1.45+.03j):
            measured = 2*(blank @ second @ blank) + weights @ (
                1/(omega-eigenvalues[1:])-1/(omega+eigenvalues[1:]))
            expected = 2-2*delta/(delta**2-omega**2)
            assert abs(measured-expected) < 1e-12
        amplitude = .003
        trial = free+amplitude*first+amplitude**2*second
        energy = eigh(trial, eigvals_only=True, subset_by_index=(0, 0))[0]
        assert abs(energy/amplitude**2-(delta-1)/delta) < 2e-6
        print(f"Mode {momentum}: vacuum stiffness {energy/amplitude**2:.8f}, "
              f"predicted {(delta-1)/delta:.8f}, internal gap {delta:.3f}")

    mass = .7
    for k in (.3, .03, .003):
        laplace = 4*np.sin(k/2)**2
        delta = 1+gain*laplace
        # Kinetic masses are M and 1/Delta for strain and the spin quadrature.
        force = np.array([[2/mass, -np.sqrt(2*delta/mass)],
                          [-np.sqrt(2*delta/mass), delta**2]])
        energies, modes = np.linalg.eigh(force)
        z = energies[0]
        residue = abs(modes[0, 0])**2/mass
        assert abs((2-mass*z)*(delta**2-z)-2*delta) < 3e-14
        assert abs(residue-1/(mass+2*delta/(delta**2-z)**2)) < 1e-13
    assert abs(z/laplace-2*gain/(mass+2)) < 3e-6 and abs(residue-1/(mass+2)) < 3e-6
    print(f"Mobile strain speed squared {z/laplace:.8f}, pole residue {residue:.8f}")

    background = .6
    tilted = free-background*sum(flip)+background**2*np.diag(vacant.sum(axis=0))
    values, tilted_states = eigh(tilted)
    assert abs(values[0]) < 1e-13
    k = 2*np.pi/sites
    mode = np.cos(k*np.arange(sites))*np.sqrt(2/sites)
    force = -np.einsum("x,xij->ij", mode, flip)+2*background*np.diag(mode @ vacant)
    weights = abs(tilted_states[:, 1:].T @ force @ tilted_states[:, 0])**2
    d_b = 1+background**2
    delta = d_b+4*gain*np.sin(k/2)**2
    assert abs(sum(weights)-1) < 1e-13 and sum(weights[abs(values[1:]-delta)>1e-10]) < 1e-24
    contact = 2*(tilted_states[:, 0]**2 @ (mode**2 @ vacant))
    assert abs(contact-2/d_b) < 1e-12
    print(f"Tilted vacuum contact {contact:.8f}, one-flip gap {delta:.8f}")


def collective_pin_check():
    mass, pin = .7, .6
    potential = np.array([[(2+pin)/mass, -np.sqrt(2/mass)], [-np.sqrt(2/mass), 1.]])
    poles, basis = np.linalg.eigh(potential)
    target = np.array([np.sqrt(poles[0]), basis[0, 0]**2/mass])
    records = []
    rng = np.random.default_rng(161)
    for copies, cutoff in [(8, 20), (32, 24), (96, 28), (96, 34)]:
        labels = np.arange(copies+1)
        occupied = sparse.diags(labels)
        transfer = np.sqrt(np.arange(1, copies+1)*(1-labels[:-1]/copies))
        flip = sparse.diags([transfer, transfer], [-1, 1])
        modes = np.arange(cutoff)
        links = np.sqrt(modes[1:]/2)
        position = sparse.diags([links, links], [-1, 1])
        next_links = np.sqrt((modes[:-2]+1)*(modes[:-2]+2))/2
        squared = sparse.diags([next_links, modes+.5, next_links], [-2, 0, 2])
        momentum_sq = 2*sparse.diags(modes+.5)-squared
        spins = sparse.eye(copies+1)
        system = (sparse.kron(momentum_sq/(2*mass)+pin*squared/2, spins)
                  + sparse.kron(sparse.eye(cutoff), occupied) - sparse.kron(position, flip)
                  + sparse.kron(squared, spins-occupied/copies)).tocsr()
        values, states = eigsh(system, k=2, which="SA", tol=5e-11,
                               v0=rng.normal(size=system.shape[0]))
        gap = values[1]-values[0]
        amplitude = states[:, 1] @ (sparse.kron(position, spins) @ states[:, 0])
        records.append(np.array([gap, 2*gap*amplitude**2]))
    assert max(abs(records[-1]-records[-2])) < 2e-7
    assert max(abs(records[-1]-target)) < .015
    assert max(abs(records[-1]-target)) < max(abs(records[1]-target)) < max(abs(records[0]-target))
    print("Pinned finite-copy strain gap and residue", np.array(records[:3]), "limit", target)


if __name__ == "__main__":
    check()
    collective_pin_check()
