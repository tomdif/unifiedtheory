"""Mixed normal-generator test on a native eight-spin bond and two 3D scalar stars."""

from itertools import combinations_with_replacement, product

import numpy as np
from scipy import sparse

from microscopic_spin_two_audit import exact_cell


def scalar_stars(profile):
    centers = [(0, 0, 0), (1, 0, 0)]
    axes = np.eye(3, dtype=int)
    sites = sorted({tuple(np.array(x) + sign * axis)
                    for x in centers for axis in axes for sign in (-1, 1)} | set(centers))
    # One quadratic insertion on a displaced real vacuum needs at most two quanta.
    states = [()] + [(i,) for i in range(len(sites))]
    states += list(combinations_with_replacement(range(len(sites)), 2))
    index = {state: i for i, state in enumerate(states)}
    identity = sparse.eye(len(states), format="csr")
    vacuum = np.eye(1, len(states))[0]
    position, momentum = {}, {}
    for i, x in enumerate(sites):
        raises = sparse.lil_matrix(identity.shape)
        for s in states[:1 + len(sites)]:
            raises[index[tuple(sorted((*s, i)))], index[s]] = np.sqrt(1 + s.count(i))
        raises = raises.tocsr()
        position[x] = profile(*x) * identity + (raises + raises.T) / np.sqrt(2)
        momentum[x] = 1j * (raises - raises.T) / np.sqrt(2)
    stars = []
    for x in centers:
        gradients = [(position[tuple(x + axis)] - position[tuple(x - axis)]) / 2
                     for axis in axes]
        stars.append((position[x], momentum[x], gradients))
    return vacuum, stars


def mixed_bond():
    cell, _ = exact_cell()
    identity = np.eye(16)
    pair_id = np.eye(256)
    omega = cell["omega"]
    pair_vacuum = np.kron(omega, omega)
    singlet = np.array([0, 1, -1, 0]) / np.sqrt(2)
    scalar_creation = np.outer(np.kron(singlet, singlet), omega.conj())
    star = [scalar_creation + scalar_creation.conj().T] + cell["x"]
    tensors = [np.eye(3) / np.sqrt(3)] + cell["basis"]
    number = cell["projectors"][1]
    spin_h = .2 * number + 1.2 * (identity - cell["projectors"][0] - number)
    bond = np.kron(number, identity) + np.kron(identity, number)
    for b in cell["annih"]:
        bond -= np.kron(b, b.conj().T) + np.kron(b.conj().T, b)
    hop, coupling = .7, .13
    probe = (np.kron(omega, cell["states"][:, 0])
             - np.kron(cell["states"][:, 0], omega)) / np.sqrt(2)
    comm = cell["x"][0] @ cell["x"][1] - cell["x"][1] @ cell["x"][0]
    assert np.linalg.norm(comm) > 1 and np.linalg.norm(comm @ omega) < 1e-12
    max_error, max_self = 0., 0.
    for uniform in (True, False):
        def profile(x, y, z):
            return .7*x - .3*y + .2*z + (0 if uniform else .3*x*x + .15*x*y)
        vacuum, stars = scalar_stars(profile)
        spin_ops = [hop * bond]
        scalar_columns = [vacuum]
        centers = [-1]
        gravity = [True]
        stress = []
        for i, (q, p, gradients) in enumerate(stars):
            def onsite(op):
                return np.kron(op, identity) if i == 0 else np.kron(identity, op)
            base = (p @ (p @ vacuum) + .11*q @ (q @ vacuum)
                    + .4*sum(d @ (d @ vacuum) for d in gradients)) / 2
            spin_ops.extend([onsite(spin_h), pair_id])
            scalar_columns.extend([vacuum, base])
            centers.extend([i, i])
            gravity.extend([True, False])
            for alpha, (tensor, xop) in enumerate(zip(tensors, star)):
                column = sum(tensor[a,b] * gradients[a] @ (gradients[b] @ vacuum)
                             for a in range(3) for b in range(3)) / 2
                spin_ops.append(coupling * onsite(xop))
                scalar_columns.append(column)
                centers.append(i)
                gravity.append(False)
                if alpha == 1:
                    stress.append(np.vdot(vacuum, column).real)
        field = np.array(scalar_columns)
        left = np.array([s @ probe for s in spin_ops])
        right = np.array([s @ pair_vacuum for s in spin_ops])
        products = (left.conj() @ right.T) * (field.conj() @ field.T)
        sector = np.array(gravity)
        mixed = sector[:, None] != sector[None, :]
        matter = ~sector[:, None] & ~sector[None, :]
        geometric = sector[:, None] & sector[None, :]
        n, m = np.array([.8, 1.4]), np.array([-.2, .9])
        wedge = n[0]*m[1] - n[1]*m[0]
        for fraction in (0., .25, .5, .9, 1.):
            def descriptors(lapse):
                return np.array([fraction*lapse[0]+(1-fraction)*lapse[1] if s < 0 else lapse[s]
                                 for s in centers])
            coefficients = np.outer(descriptors(n), descriptors(m))
            bracket = (coefficients - coefficients.T) * products
            predicted = np.sqrt(2)*coupling*hop*wedge*((1-fraction)*stress[0]+fraction*stress[1])
            max_error = max(max_error, abs(bracket[mixed].sum()-predicted))
            max_self = max(max_self, abs(bracket[matter].sum()), abs(bracket[geometric].sum()))
            assert abs(predicted) > .015
    assert max_error < 1e-12 and max_self < 1e-12
    print(f"eight-spin mixed error {max_error:.3g}, matter/gravity self leakage {max_self:.3g}")
    # Implement the dressed lapse densities with the original hard-core transitions.
    mu = .2
    k = mu*np.eye(2) + hop*np.array([[1.,-1.],[-1.,1.]])
    values, modes = np.linalg.eigh(k)
    root = (modes*np.sqrt(values)) @ modes.T
    readout = (modes*np.sqrt(mu/values)) @ modes.T
    stationary = [np.zeros_like(pair_id, dtype=complex) for _ in range(2)]
    for annihilator in cell["annih"]:
        pair = [np.kron(annihilator, identity), np.kron(identity, annihilator)]
        for s in range(2):
            dressed = root[s,0]*pair[0] + root[s,1]*pair[1]
            stationary[s] += dressed.conj().T @ dressed
    np.testing.assert_allclose(sum(stationary),
                               mu*(np.kron(number,identity)+np.kron(identity,number))+hop*bond,
                               atol=2e-13)
    local = [np.kron(cell["x"][0],identity), np.kron(identity,cell["x"][0])]
    dressed = [sum(readout[r,s]*local[r] for r in range(2)) for s in range(2)]
    def source_on(lapse, matter_lapse, initial):
        operator = sum(lapse[s]*stationary[s] for s in range(2))
        port = sum(matter_lapse[s]*stress[s]*dressed[s] for s in range(2))
        return operator @ (port @ initial) - port @ (operator @ initial)
    response = source_on(n,m,pair_vacuum)-source_on(m,n,pair_vacuum)
    assert np.linalg.norm(response) < 1e-13
    # Distinct occupied polarizations probe the departure from the bosonic commutator.
    occupied = np.kron(cell["states"][:,1],omega)
    response_excited = source_on(n,m,occupied)-source_on(m,n,occupied)
    assert np.linalg.norm(response_excited) > 1e-4
    print(f"eight-spin dressed mixed norm on vacuum {np.linalg.norm(response):.3g},"
          f" on occupied polarization {np.linalg.norm(response_excited):.8f}")


def improvements_and_refinement():
    sites = 17
    eye = np.eye(sites)
    difference = np.roll(eye, -1, axis=0) - eye
    lap = difference.T @ difference
    x = 2*np.pi*np.arange(sites)/sites
    lapse = 1 + .23*np.cos(x) + .17*np.sin(2*x)
    m = np.diag(lapse)
    edge_lapse = (lapse + np.roll(lapse, -1))/2
    initial = difference.T @ np.diag(edge_lapse) @ difference
    improvement = np.diag(lap @ lapse)
    np.testing.assert_allclose((lap @ m - initial - improvement) @ np.ones(sites), 0, atol=1e-14)
    best = initial + improvement/2
    np.testing.assert_allclose(best, (lap @ m + m @ lap)/2, atol=1e-14)
    floor = np.linalg.norm(lap @ m - m @ lap, 2)/2
    assert floor > .1
    np.testing.assert_allclose(np.linalg.norm(lap @ m - best, 2), floor)
    # Centered scalar differences on an odd line span 1⊥. Positive squares span all profiles.
    probes = np.array([(eye[i]-eye[j])**2 for i in range(sites) for j in range(i)])
    assert np.linalg.matrix_rank(probes) == sites
    print(f"sharp Hermitian-lapse defect {floor:.8f}")
    mu = .6
    k = mu*eye + lap
    eig, modes = np.linalg.eigh(k)
    root = (modes*np.sqrt(eig)) @ modes.T
    readout = (modes*np.sqrt(mu/eig)) @ modes.T
    assert np.min(readout) > 0
    np.testing.assert_allclose(readout.sum(axis=1), 1, atol=1e-13)
    n = np.diag(1 + .34*np.sin(x) - .25*np.cos(3*x))
    first, second = root @ n @ root, root @ m @ root
    cured = first @ readout @ m - second @ readout @ n
    assert np.linalg.norm(cured,2) < 1e-13
    print(f"dressed all-profile mixed defect {np.linalg.norm(cured,2):.3g}")
    for length in (16, 32, 64, 128):
        a = 2*np.pi/length
        measured = 4*np.sin(a/2)**2 / a**2
        assert abs(measured-1) <= a**2/12
        print(f"axis sites {length:3}, mixed/port ratio with t=1/a² {measured:.8f}")


def collective_defect():
    # Symmetric hard-core copies, two sites and two populated polarizations.
    states = [state for state in product(range(4),repeat=4) if sum(state)<=3]
    index = {s:i for i,s in enumerate(states)}
    inputs = [i for i,s in enumerate(states) if sum(s)<=2]
    k = np.array([[1.4,-.8],[-.8,1.4]])
    ev, modes = np.linalg.eigh(k)
    a = (modes*np.sqrt(ev)) @ modes.T
    w = (modes*np.sqrt(.6/ev)) @ modes.T
    n,m = np.array([.65,1.3]),np.array([.8,-.2])
    o = np.array([[.7,.4],[-.3,.55]])
    scaled = []
    for copies in (4,8,16,32,64):
        normal = np.zeros((2,len(states),len(states)))
        port = np.zeros_like(normal)
        for flavor in range(2):
            b = np.zeros_like(normal)
            for site in range(2):
                slot = 2*site + flavor
                for j,s in enumerate(states):
                    if s[slot]:
                        final = list(s)
                        final[slot] -= 1
                        local = sum(s[2*site:2*site+2])
                        b[site,index[tuple(final)],j] = np.sqrt(s[slot]*(copies-local+1)/copies)
            for site in range(2):
                exchange = a[site,0]*b[0]+a[site,1]*b[1]
                normal[site] += exchange.T @ exchange
                frame = w[site,0]*b[0]+w[site,1]*b[1]
                port[site] += o[site,flavor]*(frame+frame.T)
        def ordered(first,second):
            h = np.tensordot(first,normal,axes=1)
            x = np.tensordot(second,port,axes=1)
            return h@x-x@h
        result = ordered(n,m)-ordered(m,n)
        norm = np.linalg.norm(result[:,inputs],2)
        scaled.append(copies*norm)
        assert np.linalg.norm(result[:,index[(0,0,0,0)]])<1e-13
        print(f"collective R={copies:2}, occupied-sector mixed norm {norm:.8f}, R norm {copies*norm:.8f}")
    assert max(scaled) < 1.5*min(scaled) and min(scaled)>0


if __name__ == "__main__":
    mixed_bond()
    improvements_and_refinement()
    collective_defect()
