"""Vacuum energy and probe propagation for the finite labelled matching model."""

import itertools
from functools import lru_cache

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq, root
from scipy.special import gammaln, logsumexp


def check_local_walk():
    # A free tag may open a tip, extend it, close at a B tag, and undo each move.
    adjacency = ((1,), (0, 2), (1,))
    cutoff, fugacity, closing_weight = 6, 0.007, 1.7
    states = [("free", ())]
    weights = [1.]
    edges = []

    def append(parent, kind, path, ratio):
        child = len(states)
        states.append((kind, path))
        weights.append(weights[parent] * ratio)
        edges.append((parent, child, ratio))
        return child

    def grow(parent, path):
        if path[-1] == 2:
            append(parent, "closed", path, closing_weight / (6 * fugacity))
        if len(path) <= cutoff:
            for end in adjacency[path[-1]]:
                extension = path + (end,)
                grow(append(parent, "open", extension, 1/6), extension)

    grow(append(0, "open", (0,), fugacity), (0,))
    incidence = np.zeros((len(edges), len(states)))
    for row, (left, right, ratio) in enumerate(edges):
        incidence[row, left] = -np.sqrt(ratio)
        incidence[row, right] = 1
    fast = incidence.T @ incidence
    ground = np.sqrt(np.array(weights) / sum(weights))
    levels, vectors = eigh(fast)
    assert abs(ground @ vectors[:, 0]) > 1 - 1e-11 and levels[1] > 0
    is_closed = np.array([kind == "closed" for kind, _ in states])
    count = 1. - is_closed.astype(float)
    compressed = (count * ground) @ ground
    slow = eigh(2e7 * fast + np.diag(count), eigvals_only=True)[0]
    assert abs(slow - compressed) < 4e-6
    walk = np.zeros((3, 3))
    for i, neighbors in enumerate(adjacency):
        walk[i, list(neighbors)] = 1/6
    green = sum(np.linalg.matrix_power(walk, n) for n in range(cutoff+1))/6
    assert abs(np.sum(np.array(weights)[is_closed]) - closing_weight*green[0, 2]) < 1e-14
    print(f"local path Hamiltonian, {len(states)} states: slow energy error {abs(slow-compressed):.2g}")


def two_group_energy(first, second, activity, colors):
    # The two directed families of dimers are independent for two groups.
    pairs = np.arange(min(first, second)+1)
    logs = (gammaln(first+1)-gammaln(first-pairs+1)
            +gammaln(second+1)-gammaln(second-pairs+1)
            -gammaln(pairs+1)+pairs*np.log(activity/colors))
    mean = np.exp(logs-logsumexp(logs)) @ pairs
    return (first+second-2*mean)/colors


def free_density(masses, kernel):
    def residual(free):
        return free*(1+kernel @ free)-masses
    result = root(residual, masses)
    assert result.success and np.all(result.x > 0)
    assert np.linalg.norm(residual(result.x)) < 1e-9
    return result.x


def all_matchings(weights):
    """List each matching once, with A labels before B labels."""
    rows, cols = weights.shape
    configurations = []

    def extend(row, used, pairs, weight):
        if row == rows:
            partner = {}
            for a, b in pairs:
                partner[a] = b
                partner[b] = a
            configurations.append((partner, weight, rows+cols-len(partner)))
            return
        extend(row+1, used, pairs, weight)
        for col, entry in enumerate(weights[row]):
            if entry > 0 and col not in used:
                extend(row+1, used | {col}, pairs+[(row, -1-col)], weight*entry)
    extend(0, set(), [], 1.)
    return configurations


def check_alternating_path():
    weights = np.array([[.23, .41], [.37, 0.], [.62, .18]])
    old, new = all_matchings(weights[:-1]), all_matchings(weights)
    start = len(weights)-1
    def free_count(configs):
        return sum(weight*count for _, weight, count in configs)/sum(w for _, w, _ in configs)
    gap = free_count(new)-free_count(old)
    numerator = normalization = 0.
    lengths = set()
    for (left, wl, _), (right, wr, _) in itertools.product(new, old):
        site, length = start, 0
        while site in (left, right)[length % 2]:
            site = (left, right)[length % 2][site]
            length += 1
        lengths.add(length)
        numerator += wl*wr*(-1)**length
        normalization += wl*wr
    assert lengths == set(range(5))
    assert abs(numerator/normalization-gap) < 2e-15
    print(f"exact single-tag frequency from two independent matchings: {gap:.9f}, path lengths 0–4")


def check_pointer_vacuum():
    # Padded, reversible lookup on a short alternating line. A consulted record
    # stays fixed while the pointer is away; unconsulted bits may still flip.
    count, steps = 3, 4
    odds = np.array([.53, 1.21, .78])
    configs = list(itertools.product((0, 1), repeat=count))
    states = [(bits, t) for bits in configs for t in range(steps+1)]
    ids = {state: i for i, state in enumerate(states)}
    def history(bits, t):
        consulted = []
        sign = 1
        for pos in range(min(t, count)):
            consulted.append(pos)
            if not bits[pos]:
                break
            sign *= -1
        return consulted, sign
    rows = []
    def move(source, target, ratio):
        row = np.zeros(len(states))
        row[ids[source]], row[ids[target]] = -np.sqrt(ratio), 1.
        rows.append(row)
    for bits, t in states:
        if t < steps:
            move((bits, t), (bits, t+1), float(steps) if t+1 == steps else 1.)
        consulted, _ = history(bits, t)
        for pos in range(count):
            if pos not in consulted and not bits[pos]:
                changed = bits[:pos]+(1,)+bits[pos+1:]
                move((bits, t), (changed, t), odds[pos])
    incidence = np.stack(rows)
    levels, vectors = eigh(incidence.T @ incidence)
    assert levels[1] > 1e-4
    probabilities = vectors[:, 0]**2
    target_weights = np.array([np.prod(np.where(bits, odds, 1.)) for bits in configs])
    target = np.average([history(bits, steps)[1] for bits in configs], weights=target_weights)
    observed = sum(2*prob*history(bits, t)[1] for prob, (bits, t) in zip(probabilities, states)
                   if t == steps)
    assert abs(observed-target) < 2e-13
    print(f"padded local sign readout: stationary parity error {abs(observed-target):.2g}")


def check_energy_and_clocks():
    masses = np.array([1., 0.5])
    activity = 0.42
    kernel = np.array([[0., activity], [activity, 0.]])
    expected = sum(free_density(masses, kernel))
    errors = []
    for colors in (32, 128, 512, 2048):
        actual = two_group_energy(colors, colors//2, activity, colors)
        errors.append(abs(actual-expected))
    assert all(later < 0.27*earlier for earlier, later in zip(errors, errors[1:]))
    print(f"two-body energy from exact finite matchings: error {errors[-1]:.2g} at 2048 colors")

    masses = np.array([1.1, 0.8, 0.4])
    kernel = np.array([[0., .23, .15], [.23, 0., .37], [.15, .37, 0.]])
    free = free_density(masses, kernel)
    psi = 1+kernel @ free
    lapse = np.linalg.solve(np.diag(psi)+kernel @ np.diag(free), np.ones(3))
    for i in range(3):
        step = 2e-5*np.eye(3)[i]
        derivative = sum(free_density(masses+step, kernel)-free_density(masses-step, kernel))/(4e-5)
        assert abs(derivative-lapse[i]) < 5e-9

    transitions = kernel*free[None, :]/psi[:, None]
    signed = np.zeros(3)
    for _ in range(64):
        signed = 1/psi-transitions @ signed
    assert np.max(np.abs(signed-lapse)) < 2e-14
    assert np.max(np.abs(2/psi-1-lapse)) > .05
    print(f"three-body clock: signed path agrees to {max(abs(signed-lapse)):.1g}, "
          f"single local parity differs by {max(abs(2/psi-1-lapse)):.3f}")


def monitor_expectation(host, odds):
    # Three distinct A markers compete for the host's B tags.
    normalization = readout = 0.
    for bound in itertools.product((0, 1), repeat=3):
        number = sum(bound)
        distinct = np.prod([1-i/host for i in range(number)])
        weight = distinct*np.prod(np.where(bound, odds, 1.))
        normalization += weight
        readout += weight*(1-bound[0])*(1-bound[1])*(1-2*bound[2])
    return readout/normalization


def check_probe():
    odds = np.array([.16, .19, .175])
    predicted = (1-odds[2])/np.prod(1+odds)
    errors = [abs(monitor_expectation(n, odds)-predicted) for n in (20, 100, 1000)]
    assert errors[-1] < errors[0]/45 and errors[-1] < 8e-5
    print(f"endpoint availability and signed link: error {errors[-1]:.2g} at 1000 host tags")

    # Independent measurements from the frozen lattice Dirac band and an orbit length.
    sx = np.array([[0., 1.], [1., 0.]])
    sy = np.array([[0., -1j], [1j, 0.]])
    sz = np.diag([1., -1.])
    alpha = [np.kron(sx, pauli) for pauli in (sx, sy, sz)]
    beta = np.kron(sz, np.eye(2))
    mass, speed = .7, 1.3
    k = np.array([.13, -.22, .09])
    for u in (.01, .12, .38):
        f = 1/(1+u)
        clock_gap = 1-2*u*f
        parity = 2*f-1
        link = f*f*parity
        hamiltonian = mass*parity*beta + speed*link*sum(a*s for a, s in zip(alpha, np.sin(k)))
        band = eigh(hamiltonian, eigvals_only=True)
        level = np.sqrt((mass*clock_gap)**2+(speed*link)**2*sum(np.sin(k)**2))
        assert np.max(np.abs(band-level*np.array([-1., -1., 1., 1.]))) < 2e-14
        radius = clock_gap/link  # circumferential radius for coordinate radius one
        assert abs(clock_gap**2-(1-4*u/radius)) < 1e-14
    photon_orbit = brentq(lambda u: 3*u/(1+u)+u/(1-u)-1, .01, .9)
    optical_impact = (1+photon_orbit)**3/(2*photon_orbit*(1-photon_orbit))
    assert abs(optical_impact-3*np.sqrt(3)) < 2e-13
    print(f"continuum single-centre optical symbol: critical impact / geometric mass {optical_impact:.8f}")


def check_joint_probe():
    # Separate endpoint monitors and signed clock monitors for two sites.
    # Their fast ground states have the exact closed-pair weights of one bath.
    u = [.11, .23]
    free = np.diag([1., 0.])
    sign = np.diag([1., -1.])
    def embed(matrix, pos):
        return np.kron(np.eye(2**pos), np.kron(matrix, np.eye(2**(3-pos))))
    fast = np.zeros((16, 16))
    for i, odds in enumerate(u*2):
        row = np.array([-np.sqrt(odds), 1.])
        fast += embed(np.outer(row, row), i)
    z = [embed(sign, i+2) for i in range(2)]
    link = embed(free, 0) @ embed(free, 1) @ ((z[0]+z[1])/2)
    site = [np.diag([1., 0.]), np.diag([0., 1.])]
    bond = np.array([[0., -1j], [1j, 0.]])
    beta = np.diag([1., -1.])
    alpha = np.array([[0., 1.], [1., 0.]])
    slow = sum(np.kron(z[i], np.kron(site[i], beta)) for i in range(2))
    slow = slow + np.kron(link, np.kron(bond, alpha))
    f = 1/(1+np.array(u))
    rate = 2*f-1
    expected = (sum(rate[i]*np.kron(site[i], beta) for i in range(2))
                +np.prod(f)*np.mean(rate)*np.kron(bond, alpha))
    spectrum = eigh(expected, eigvals_only=True)
    errors = []
    for strength in (500., 2000., 8000.):
        measured = eigh(strength*np.kron(fast, np.eye(4))+slow,
                        subset_by_index=[0, 3], eigvals_only=True)
        errors.append(np.max(abs(measured-spectrum)))
    assert errors[-1] < 2e-4 and errors[-1] < .07*errors[0]
    print(f"joint clock and hopping Hamiltonian: four-level band error {errors[-1]:.2g}")


def check_binary_evolution():
    # Compare the measured, stationary two-centre metric with the vacuum ADM
    # evolution at a reflection point. All first spatial derivatives vanish there.
    separation, pole = 3., .19
    centres = np.array([[-separation/2, 0., 0.], [separation/2, 0., 0.]])
    x = pole/separation
    inner = 1/(1+2*x)
    def fields(point):
        u = pole*np.sum(1/np.linalg.norm(point-centres, axis=1))
        psi = 1+u
        return np.array([psi**4, (1-inner*u)/psi])
    origin = fields(np.zeros(3))
    psi = origin[0]**.25
    hess_psi = 2*pole*np.diag([2., -1., -1.])/(separation/2)**3
    expected = 6*x*inner*hess_psi/psi**2
    errors = []
    for step in (.04, .02, .01, .005):
        second = np.array([(fields(axis*step)-2*origin+fields(-axis*step))/step**2
                           for axis in np.eye(3)])
        # q_ij = h delta_ij, first derivatives zero: Ric_ij = -(h_ij+delta_ij Delta h)/(2h).
        ricci = -np.diag(second[:, 0]+sum(second[:, 0]))/(2*origin[0])
        evolution = origin[1]*ricci-np.diag(second[:, 1])
        errors.append(np.linalg.norm(evolution-expected))
    assert np.linalg.norm(expected) > .02 and errors[-1] < .017*errors[0]
    assert errors[-1] < 2e-5
    print(f"binary midpoint: nonzero ADM evolution norm {np.linalg.norm(expected):.6f}, "
          f"finite-difference error {errors[-1]:.2g}")


def check_walk_force():
    # Recompute the ground energy after a single conductance change.
    k = 2*np.eye(8)-np.diag(np.ones(7), 1)-np.diag(np.ones(7), -1)
    sites, masses, coupling = [0, 4, 7], np.array([.9, .8, 1.2]), .6
    edge = np.eye(8)[2]-np.eye(8)[3]
    def setup(strain):
        green = np.linalg.inv(k+strain*np.outer(edge, edge))
        kernel = coupling*green[np.ix_(sites, sites)]
        np.fill_diagonal(kernel, 0.)
        return green, kernel, free_density(masses, kernel)
    green, kernel, p = setup(0.)
    rate = np.linalg.solve(np.diag(1+kernel @ p)+kernel @ np.diag(p), np.ones(3))
    flux = edge @ green[:, sites]
    pairs = np.outer(rate*p*flux, p*flux)
    predicted = coupling*(pairs.sum()-np.trace(pairs))
    step = 1e-4
    numerical = (setup(step)[2].sum()-setup(-step)[2].sum())/(2*step)
    assert abs(predicted-numerical) < 5e-10 and abs(numerical) > 1e-3

    # Compact TT test from four derivatives of a polynomial bump. Compute the
    # geometric force with Ricci and the covariant Hessian of the measured lapse.
    scale = .68
    source_xyz = np.array([[-1.1, .15, .12], [1.17, .23, -.14], [.14, 1.31, .32]])
    mass = np.array([.52, .43, .36])
    alpha = 2*np.pi
    count = len(mass)
    shifts = source_xyz[:, None]-source_xyz[None, :]
    distances = np.linalg.norm(shifts, axis=2)
    np.fill_diagonal(distances, np.inf)
    kernel = .5/distances
    p = free_density(mass, kernel)
    rate = np.linalg.solve(np.diag(1+kernel @ p)+kernel @ np.diag(p), np.ones(count))
    eye = np.eye(3)
    seed = np.array([[.8, .3, -.1], [.3, -.65, .4], [-.1, .4, -.15]])
    def integrate(order):
        nodes, weights = np.polynomial.legendre.leggauss(order)
        grid = np.meshgrid(nodes, nodes, nodes, indexing="ij")
        points = scale*np.stack(grid, axis=-1).reshape(-1, 3)
        weights3d = scale**3*np.einsum("i,j,k->ijk", weights, weights, weights).ravel()
        bump = np.polynomial.Polynomial([1., 0., -1.])**6
        derivatives = [[bump.deriv(n)(points[:, i]/scale)/scale**n for n in range(5)]
                       for i in range(3)]
        @lru_cache(None)
        def fourth(indices):
            return np.prod([derivatives[i][indices.count(i)] for i in range(3)], axis=0)
        def projector_terms(i, j):
            flip = [(-1., (i, j))]
            return flip+([(1., (k, k)) for k in range(3)] if i == j else [])
        def composed(i, j, k, l):
            return sum(a*b*fourth(tuple(sorted(s+t)))
                       for a, s in projector_terms(i, j) for b, t in projector_terms(k, l))
        test = np.zeros((len(points), 3, 3))
        for i, j, a, b in itertools.product(range(3), repeat=4):
            test[:, i, j] += seed[a, b]*(composed(i, a, j, b)-.5*composed(i, j, a, b))
        assert np.max(np.abs(np.trace(test, axis1=1, axis2=2))) < 2e-10
        pos = points[:, None]-source_xyz[None, :]
        radius = np.linalg.norm(pos, axis=2)
        pole = p[None, :]/(2*radius)
        grad = -pole[:, :, None]*pos/radius[:, :, None]**2
        hessian = (pole/radius**2)[:, :, None, None]*(
            3*pos[:, :, :, None]*pos[:, :, None, :]/radius[:, :, None, None]**2-eye)
        psi, w = 1+pole.sum(axis=1), 1-pole @ rate
        psi_grad, w_grad = grad.sum(axis=1), -np.einsum("s,nsi->ni", rate, grad)
        psi_hess, w_hess = hessian.sum(axis=1), -np.einsum("s,nsij->nij", rate, hessian)
        P, W = psi[:, None, None], w[:, None, None]
        def outer(v, u):
            return v[:, :, None]*u[:, None, :]
        gg = outer(psi_grad, psi_grad)
        ricci = -2*psi_hess/P+6*gg/P**2
        lapse_gradient = w_grad/psi[:, None]-w[:, None]*psi_grad/psi[:, None]**2
        mixed = outer(w_grad, psi_grad)+outer(psi_grad, w_grad)
        lapse_hessian = w_hess/P-(W*psi_hess+mixed)/P**2+2*W*gg/P**3
        cov_hessian = lapse_hessian-2*(outer(psi_grad, lapse_gradient)
                                         +outer(lapse_gradient, psi_grad))/P
        # Pure trace terms are annihilated by the TT test.
        geometry = P**2*((W/P)*ricci-cov_hessian)/(16*np.pi)
        pairs = sum(-rate[a]*outer(grad[:, a], grad[:, b])/alpha
                    for a in range(count) for b in range(count) if a != b)
        def pair_with_test(tensor):
            return weights3d @ np.einsum("nij,nij->n", test, tensor)
        return pair_with_test(geometry), pair_with_test(pairs)
    coarse, fine = integrate(18), integrate(28)
    assert abs(fine[0]) > 1e-5
    assert max(abs(np.array(coarse)-fine)) < 3e-7
    assert abs(fine[0]-fine[1]) < 2e-10
    print(f"changed-link energy derivative error {abs(predicted-numerical):.2g}; "
          f"three-body TT force {fine[0]:.7f}, microscopic/geometric difference {abs(fine[0]-fine[1]):.2g}")


def check_released_bond():
    # The force operator differentiates the large fast term. Resolving its
    # order-one expectation requires the dressed physical ground vector.
    grid = np.linspace(-np.pi, np.pi, 192, endpoint=False)
    momentum = np.fft.fftfreq(len(grid), 1/len(grid))
    amplitude = np.exp(8*(np.cos(grid)-1))
    amplitude /= np.linalg.norm(amplitude)
    activity = .76+.23*np.sin(grid)
    slope = .23*np.cos(grid)
    target = sum(amplitude**2*slope/(1+activity)**2)
    roots = np.sqrt(activity)
    native = np.array([[activity, -roots], [-roots, np.ones_like(grid)]]).transpose(2, 0, 1)
    errors = []
    def p(state, power):
        return np.fft.ifft((momentum**power)[:, None]*np.fft.fft(state, axis=0), axis=0)
    for eps in (.08, .02, .005, .00125):
        clamped = native/eps+np.diag([1., 0.])
        _, vectors = np.linalg.eigh(clamped)
        ground = vectors[:, :, 0]*np.sign(vectors[:, 0, 0])[:, None]
        state = amplitude[:, None]*ground
        h_state = p(state, 2)/4+np.einsum("nij,nj->ni", clamped, state)
        force = -2*np.vdot(h_state, p(state, 1)).imag
        errors.append(abs(force-target))
    assert target > .06 and errors[-1] < 3e-5 and errors[-1] < .02*errors[0]
    print(f"released bond: momentum commutator {force:.8f}, fast-limit error {errors[-1]:.2g}")


if __name__ == "__main__":
    check_local_walk()
    check_alternating_path()
    check_pointer_vacuum()
    check_energy_and_clocks()
    check_probe()
    check_joint_probe()
    check_binary_evolution()
    check_walk_force()
    check_released_bond()
