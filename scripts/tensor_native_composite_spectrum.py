"""Threshold vacuum and propagation of arbitrary local composite spin insertions.

For the native positive nearest-neighbor Hamiltonian (7) in MICROSCOPIC_SPIN_TWO_SEED.md,
at mu=0 every frustration-free state obeys b_xa Omega = b_ya Omega. Two lowering
operators on the same site have zero product. Hence every b_xa b_yb Omega is zero
also on distinct sites. In finite volume only the vacuum and five spatially
uniform one-quintet states survive. In infinite volume the local occupation is
constant while the total expected number on any finite region is at most one.
This leaves just the product vacuum among frustration-free states.

For mu>=0, in the sector with q active particles the hopping is the Dirichlet
compression of the sum of q single-particle graph Laplacians, with collisions
excluded. Identical colors amount to a symmetry restriction. Insertions on
separated support regions cannot share an immobile excited-site defect.
Assume the support projections on one coordinate are disjoint, at distance d.
Conjugate the q-particle Hamiltonian by exp(s sum_i f(x_i)), for f the capped
distance of this coordinate from the source region. Only the two walks along
that axis per particle change f, by at most one. The Hermitian part after
conjugation is bounded below by q*mu - 2*q*hop*(cosh(s)-1), using the
row-sum norm bound for the difference from the unconjugated Hamiltonian.
The source receives weight one and the sink exp(s*q*d). Optimizing s gives
an inter-support semigroup norm of at most exp(-q*tau*(mu+I(d/tau))), with
I(v)=v*asinh(v/(2*hop))-2*hop*(sqrt(1+(v/(2*hop))**2)-1). Sectorwise
Cauchy-Schwarz then bounds the connected two-point function by the q=1
bound times the two centered state norms, with no support-volume constant.
At fixed d/tau>0 it decays exponentially, including at threshold, even for
growing polynomially normalized local block detectors. This result applies
to the native hopping Hamiltonian in its product vacuum. Coupling in
dynamical matter changes the sector decomposition and the vacuum.
"""

from itertools import product

import numpy as np
from scipy.linalg import expm
from scipy.special import ive


def check_threshold_kernel():
    sites, dimension = 3, 6  # One blank and the five exact spin-2 channels.
    eye = np.eye(dimension)
    basis = list(product(range(dimension), repeat=sites))
    h = np.zeros((len(basis), len(basis)))
    for flavor in range(1, dimension):
        lower = np.zeros((dimension, dimension))
        lower[0, flavor] = 1
        local = [
            np.kron(np.kron(lower, eye), eye),
            np.kron(np.kron(eye, lower), eye),
            np.kron(np.kron(eye, eye), lower),
        ]
        for left in range(sites):
            jump = local[left] - local[(left + 1) % sites]
            h += jump.T @ jump
    eig, modes = np.linalg.eigh(h)
    predicted = np.zeros((len(basis), dimension))
    predicted[0, 0] = 1
    for i, labels in enumerate(basis):
        occupied = [label for label in labels if label]
        if len(occupied) == 1:
            predicted[i, occupied[0]] = 1 / np.sqrt(sites)
    np.testing.assert_allclose(modes[:, eig < 1e-10] @ modes[:, eig < 1e-10].T,
                               predicted @ predicted.T, atol=5e-14)
    # Pick two distinct colors so positions label the two particles uniquely.
    coordinates = [(a, b) for a in range(sites) for b in range(sites)]
    off_diagonal = [k for k, (a, b) in enumerate(coordinates) if a != b]
    indices = []
    for k in off_diagonal:
        a, b = coordinates[k]
        labels = [0] * sites
        labels[a], labels[b] = 1, 2
        indices.append(basis.index(tuple(labels)))
    one = 3 * np.eye(sites) - np.ones((sites, sites))
    two = np.kron(one, np.eye(sites)) + np.kron(np.eye(sites), one)
    killed = two[np.ix_(off_diagonal, off_diagonal)]
    np.testing.assert_array_equal(h[np.ix_(indices, indices)], killed)
    for tau in (.01, .37, 2.):
        free_kernel = expm(-tau * two)[np.ix_(off_diagonal, off_diagonal)]
        killed_kernel = expm(-tau * killed)
        assert killed_kernel.min() > -1e-14
        assert np.min(free_kernel - killed_kernel) >= -1e-14
    # Test the norm bound directly on a larger ring with nontrivial disjoint
    # sets of two-particle states at each end.
    sites = 9
    eye = np.eye(sites)
    one = 2 * eye - np.roll(eye, 1, axis=0) - np.roll(eye, -1, axis=0)
    pairs = [(a, b) for a in range(sites) for b in range(sites) if a != b]
    allowed = [a * sites + b for a, b in pairs]
    two = np.kron(one, eye) + np.kron(eye, one)
    killed = two[np.ix_(allowed, allowed)]
    source = [k for k, pair in enumerate(pairs) if set(pair) <= {0, 1, 2}]
    sink = [k for k, pair in enumerate(pairs) if set(pair) <= {5, 6}]
    distance = 3
    f = np.array([min(3, min((a-b) % sites for b in [0, 1, 2]),
                       min((b-a) % sites for b in [0, 1, 2])) for a in range(sites)])
    assert list(f) == [0, 0, 0, 1, 2, 3, 3, 2, 1]
    levels = np.array([f[a] + f[b] for a, b in pairs])
    tau = 1.3
    s = np.arcsinh(distance / (2 * tau))
    twist = np.exp(s * (levels[:, None] - levels[None, :]))
    tilted = killed * twist
    assert np.linalg.eigvalsh((tilted + tilted.T) / 2)[0] >= -4 * (np.cosh(s)-1) - 1e-13
    transmission = np.linalg.norm(expm(-tau * killed)[np.ix_(sink, source)], ord=2)
    bound = np.exp(-2 * (s * distance - 2 * tau * (np.cosh(s)-1)))
    assert 0 < transmission <= bound
    print("216-state threshold kernel = vacuum + five uniform quintets")
    print("Distinct-color two-quintet block equals the killed walk")
    print(f"Two-particle transfer operator norm {transmission:.7f} <= {bound:.7f}")


def check_ballistic_decay():
    hop, velocity = 0.8, 1.
    s = np.arcsinh(velocity / (2 * hop))
    rate = velocity * s - 2 * hop * (np.cosh(s) - 1)
    assert rate > 0
    print(f"Euclidean ray x=tau, hopping {hop}: rate bound {rate:.7f}")
    for tau in (16, 32, 64, 128, 256):
        # Infinite cubic lattice: one-coordinate displacement and two
        # coincident-coordinate heat kernels. Argument 2*hop*tau > 0.
        log_kernel = np.log(ive(tau, 2 * hop * tau)) + 2 * np.log(ive(0, 2 * hop * tau))
        assert log_kernel <= -rate * tau
    print(f"At tau=256, -log(K)/tau = {-log_kernel/tau:.7f}")


if __name__ == "__main__":
    check_threshold_kernel()
    check_ballistic_decay()
