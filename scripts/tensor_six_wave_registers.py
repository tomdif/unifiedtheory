"""Six independent graviton sources on the signed-interval metric registers."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np
import sympy as sp
from scipy import linalg
from scipy.sparse import coo_matrix

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from tensor_interval_curvature import INVERSE, PAIRS, PROBES, SLOTS


METRIC_SLOTS = list(combinations_with_replacement(range(4), 2))


@lru_cache(None)
def interval_weights(first, second):
    """Derivative of the register interval at a flat metric, in mesh units."""
    displacement = np.subtract(second, first)
    midpoint = np.add(first, second) / 2
    nodes = np.array(list(product(range(-1, 3), repeat=4))) + np.floor(midpoint).astype(int)
    zeroth, first_weights, second_weights = [], [], []
    for axis in range(4):
        offsets = np.arange(-1, 3) + np.floor(midpoint[axis]) - midpoint[axis]
        moments = np.vander(offsets, 4, increasing=True).T
        jets = np.linalg.solve(moments, np.diag([1., 1., 2., 0.])[:, :3])
        indices = nodes[:, axis] - nodes[0, axis]
        first_weights.append(jets[indices, 1] * displacement[axis])
        second_weights.append(jets[indices, 2] * displacement[axis]**2)
        zeroth.append(jets[indices, 0])
    # Use products without division, including when a midpoint is a grid site.
    weights = np.prod(zeroth, axis=0)
    for i in range(4):
        weights += second_weights[i] * np.prod([zeroth[j] for j in range(4) if j != i], axis=0) / 24
        for j in range(i):
            others = [zeroth[k] for k in range(4) if k not in (i, j)]
            weights += first_weights[i] * first_weights[j] * np.prod(others, axis=0) / 12
    metric_factors = np.array([displacement[i]*displacement[j]*(1 if i == j else 2)
                               for i, j in METRIC_SLOTS])
    return nodes, weights[:, None] * metric_factors


def register_stencil():
    """Differentiate all twenty measured Gram defects, with shared site values."""
    indices = {}
    rows, columns, entries = [], [], []
    origin = (0, 0, 0, 0)
    for row, probe in enumerate(PROBES):
        for orientation in (-1, 1):
            u, v, w = [tuple(orientation * probe[i]) for i in (0, 1, 4)]
            terms = [(origin, u, 1), (origin, v, 1), (origin, w, -1),
                     (u, v, -1), (u, w, 1), (v, w, 1)]
            for first, second, sign in terms:
                nodes, weights = interval_weights(first, second)
                for n, slot in zip(*np.nonzero(weights)):
                    node = tuple(nodes[n])
                    index = indices.setdefault(node, len(indices))
                    rows.append(row)
                    columns.append(len(METRIC_SLOTS)*index + slot)
                    entries.append(-1.5*sign*weights[n, slot])
    stencil = coo_matrix((entries, (rows, columns)), shape=(20, len(indices)*10)).tocsr()
    return np.array(list(indices)), stencil


def chiral_parts(curvature):
    # Dual spatial bivectors are (23,31,12), while PAIRS stores (13).
    indices = [PAIRS.index(pair) for pair in [(2, 3), (1, 3), (1, 2)]]
    signs = np.array([1, -1, 1])
    electric = (curvature[:3, :3] - curvature[np.ix_(indices, indices)]*np.outer(signs, signs))/2
    cross = curvature[indices, :3]*signs[:, None]
    magnetic = (cross + cross.T)/2
    return [block - np.trace(block)*np.eye(3)/3 for block in (electric+1j*magnetic, electric-1j*magnetic)]


def waves():
    rotation = np.array([[1, 8, 4], [8, 1, -4], [-4, 4, -7]]) / 9
    assert np.allclose(rotation.T @ rotation, np.eye(3)) and np.linalg.det(rotation) > 0
    result = []
    for sign, frame in [(1, np.eye(3)), (-1, rotation)]:
        for angle in np.arange(3)*2*np.pi/3:
            direction = frame @ [np.cos(angle), np.sin(angle), 0]
            polar = frame @ [0., 0., 1.]
            transverse = (polar + 1j*sign*np.cross(direction, polar))/np.sqrt(2)
            result.append((sign*np.r_[-1, direction], np.r_[0, transverse]))
    assert np.linalg.norm(sum(k for k, _ in result)) < 1e-14
    return result


def measured_curvature(k, pol, mesh, nodes, stencil, register_step):
    phase = np.exp(1j*mesh*(nodes @ k))
    values = phase[:, None] * [pol[i]*pol[j] for i, j in METRIC_SLOTS]
    if register_step:
        # Real and imaginary parts are separate real preparations of unit source directions.
        values = register_step*(np.rint(values.real/register_step) + 1j*np.rint(values.imag/register_step))
    sections = (stencil @ values.ravel()) / mesh**2
    recovered = INVERSE @ np.r_[sections, 0.]
    matrix = np.zeros((6, 6), dtype=complex)
    for (i, j), value in zip(SLOTS, recovered):
        matrix[i, j] = matrix[j, i] = value
    return matrix


def triple(blocks, legs):
    return sum(np.trace(blocks[i] @ blocks[j] @ blocks[k]) for i, j, k in permutations(legs))


def mixed_response(pairs):
    plus, minus = zip(*pairs)
    total = 0j
    for legs in combinations(range(6), 3):
        remaining = sorted(set(range(6)).difference(legs))
        total += triple(plus, legs)*triple(minus, remaining)
    return total


def null_polarization(parameter):
    return sp.Matrix([1-parameter**2, sp.I*(1+parameter**2), 2*parameter])


def physical_wave(m):
    pol = np.array(m, dtype=complex).ravel()
    pol /= np.linalg.norm(pol)
    direction = np.cross(pol.real, pol.imag)
    direction /= np.linalg.norm(direction)
    return np.r_[-1., direction], np.r_[0., pol]


def quadratic_density_response(background, hard):
    """Coefficients of t² in four real densities at Q + t H; H may have finite-mesh errors."""
    q, h = background, hard
    tr = np.trace
    i0, i1, i2 = tr(q @ q), 2*tr(q @ h), tr(h @ h)
    j0, j1, j2 = tr(q @ q @ q), 3*tr(q @ q @ h), 3*tr(q @ h @ h)
    return np.real([3*i0**2*i2 + 3*i0*i1**2, 2*j0*j2 + j1**2,
                    i0**2*i2.conjugate() + 2*i0*i1*i1.conjugate()
                    + (2*i0*i2+i1**2)*i0.conjugate(),
                    2*j0.conjugate()*j2 + abs(j1)**2])


def check_background_preparation(nodes, stencil, h):
    # Five complex coefficients are ten real polarization amplitudes.
    slots = [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]
    polarizations = [null_polarization(t) for t in (0, 1, -1, 2, -2)]
    columns = [[(m*m.T)[i, j] for i, j in slots] for m in polarizations]
    assert sp.Matrix(columns).det() == 18432
    def components(curv):
        block = chiral_parts(curv)[1]
        entries = np.array([block[i, j] for i, j in slots])
        return np.r_[entries.real, entries.imag]
    continuum, finite, finite_blocks = [], [], []
    for m in polarizations:
        k, pol = physical_wave(m)
        bivector = np.array([k[i]*pol[j] - k[j]*pol[i] for i, j in PAIRS])
        exact = np.outer(bivector, bivector)/2
        measured = measured_curvature(k, pol, h, nodes, stencil, h**5)
        for matrix, table in [(exact, continuum), (measured, finite)]:
            table.extend([components(matrix.real), components(matrix.imag)])
        finite_blocks.extend(chiral_parts(part)[1] for part in (measured.real, measured.imag))
    continuum, finite = np.array(continuum).T, np.array(finite).T
    assert np.linalg.matrix_rank(finite) == 10
    transfer = linalg.solve(continuum.T, finite.T).T
    error = linalg.norm(transfer - np.eye(10), 2)
    assert error < .01
    print(f"Five waves at h={h:.5f} prepare ten real Weyl components: exact determinant 18432, "
          f"rounded reconstruction operator error {error:.6g}.")
    k, pol = physical_wave(sp.Matrix([1, sp.I, 0]))
    hard = measured_curvature(k, pol, h, nodes, stencil, h**5)
    polarizations = [2*chiral_parts(part)[1] for part in (hard.real, hard.imag)]
    target = np.array([-2., 1., 0., 0., 0.])
    responses = []
    for desired in (np.r_[target, np.zeros(5)], np.r_[np.zeros(5), target]):
        amplitudes = linalg.solve(continuum, desired)
        q = np.tensordot(amplitudes, finite_blocks, axes=1)
        responses.extend([quadratic_density_response(q, hard_pol) for hard_pol in polarizations])
    result = np.mean(responses, axis=0)
    print("  two backgrounds, two hard polarizations, responses", result)
    return np.max(abs(result - [0., 0., 0., 81/4]))


def check_curved_probes(nodes, stencil):
    """Four actual spatial directions suffice at this algebraically general Weyl tensor."""
    background = sp.diag(-1, 0, 1)
    ratios = []
    probes = []
    for parameter in map(sp.sympify, (0, 1, 2, 1+sp.I)):
        m = null_polarization(parameter)
        increment = m*m.T
        assert sp.simplify((m.T*m)[0]) == 0
        u = sp.trace(background*increment)
        v = sp.trace(background**2*increment)
        ratios.append(sp.simplify(3*v/(2*u)))
        probes.append(physical_wave(m))
    exact_rows = sp.Matrix([[1, 2*sp.re(z), -2*sp.im(z), sp.expand_complex(z*sp.conjugate(z))]
                            for z in ratios])
    assert exact_rows.det() == sp.Rational(124416, 833)
    assert sp.Matrix([[1, z, z**2] for z in ratios[:3]]).det() != 0
    print(f"Four null directions: mixed Hessian determinant {exact_rows.det()}.")
    background = np.array(background, dtype=float)
    for mesh in (1/8, 1/16, 1/32):
        rows = []
        for k, pol in probes:
            curv = measured_curvature(k, pol, mesh, nodes, stencil, mesh**5)
            _, block = chiral_parts(curv)
            z = 3*np.trace(background @ background @ block)/(2*np.trace(background @ block))
            rows.append([1., 2*z.real, -2*z.imag, abs(z)**2])
        determinant = np.linalg.det(rows)
        print(f"  rounded h={mesh:.5f}, measured direction determinant {determinant:.9f}")
        assert abs(determinant/float(exact_rows.det()) - 1) < .1

    # The second null-wave response of an arbitrary real invariant is its
    # invariant Hessian. Test an off-diagonal complex background as well.
    w = sp.symbols("w")
    q = sp.Matrix([[1+sp.I, 2, 0], [2, -1, sp.I], [0, sp.I, -sp.I]])
    m = sp.Matrix([1, sp.I, 0])
    for degree in (2, 3):
        jet = sp.trace((q+w*m*m.T)**degree)
        expect = sp.trace(q**degree) + w*degree*(m.T*q**(degree-1)*m)[0]
        assert sp.expand(jet - expect) == 0

    # Equal-magnitude Weyl tensors at two exterior points on one Kerr metric.
    spin = sp.Rational(12, 13)
    horizon = 1 + sp.sqrt(1-spin**2)
    equator, pole = 2*spin, sp.sqrt(3)*spin
    assert min(equator, pole) > horizon
    assert sp.simplify(sp.expand_complex((equator/(pole-sp.I*spin))**3)) == sp.I
    i, j, u, v, c, d = sp.symbols("I J u v c d", real=True)
    w, wc = sp.symbols("w wc")
    mixed = []
    for phase in (1, sp.I):
        ia = phase**2*i + 2*w*phase*u
        ja = phase**3*j + 3*w*phase**2*v
        ib = ia.xreplace({sp.I: -sp.I, w: wc})
        jb = ja.xreplace({sp.I: -sp.I, w: wc})
        density = (ia**3+ib**3+ja**2+jb**2)/2 + c*(ia**2*ib+ib**2*ia)/2 + d*ja*jb
        mixed.append(sp.expand(density).coeff(w, 1).coeff(wc, 1))
    assert sp.simplify(sum(mixed)/2 - 9*d*v**2) == 0


def check_ground_response():
    """Connected static shear response in the specified two-site ground state."""
    capacity = 2
    constraint = thin_carrier_constraint()
    fast, slow, states = finite_parent(capacity, constraint)
    hamiltonian = capacity**2 * fast + slow
    labels, lowering = finite_operators(12, 6, capacity, 2*capacity)
    assert labels == states
    shear_lower = (lowering[0] - lowering[2] - lowering[6] + lowering[8])/2
    shear = ((shear_lower + shear_lower.T)/np.sqrt(2)).toarray()
    energy, basis = linalg.eigh(hamiltonian)
    gaps = energy[1:] - energy[0]
    force = basis.T @ shear @ basis
    vacuum = np.zeros(len(states))
    vacuum[0] = 1.
    vectors = [vacuum]
    shifts = [0.]
    for order in range(1, 11):
        perturbed = force @ vectors[-1]
        shifts.append(perturbed[0])
        for j in range(1, order):
            perturbed -= shifts[j]*vectors[order-j]
        vectors.append(np.r_[0., -perturbed[1:]/gaps])
    assert max(abs(x) for x in shifts[1::2]) < 1e-12
    assert np.isclose(-2*shifts[2], .36638316)
    assert abs(shifts[6]) > 1e-6
    print(f"Two-site ground state: gap {gaps[0]:.9g}, c2={shifts[2]:.11g}, "
          f"c4={shifts[4]:.11g}, c6={shifts[6]:.11g}.")
    # Measure the same coefficient from the independently diagonalized real-source Hamiltonian.
    for t in (.10, .075):
        direct = linalg.eigvalsh(hamiltonian + t*shear, subset_by_index=[0, 0])[0]
        before_six = energy[0] + shifts[2]*t**2 + shifts[4]*t**4
        measured = (direct-before_six)/t**6
        corrected = measured - shifts[8]*t**2 - shifts[10]*t**4
        print(f"  source {t}, directly extracted c6={measured:.10g}, "
              f"after eighth/tenth-order subtraction {corrected:.10g}.")
        assert abs(corrected/shifts[6] - 1) < 2e-4


def main():
    nodes, stencil = register_stencil()
    sources = waves()
    continuum = []
    for k, pol in sources:
        bivector = np.array([k[i]*pol[j]-k[j]*pol[i] for i, j in PAIRS])
        continuum.append(np.outer(bivector, bivector)/2)
    exact = mixed_response([chiral_parts(curv) for curv in continuum])
    assert np.isclose(abs(exact), 36*(3/4)**6)
    print(f"Six-wave mixed derivative magnitude {abs(exact):.10f}, {len(nodes)} shared sites.")
    for rounded in (False, True):
        errors = []
        for h in (1/4, 1/8, 1/16, 1/32):
            delta = h**5 if rounded else 0.
            matrices = [measured_curvature(k, pol, h, nodes, stencil, delta) for k, pol in sources]
            amplitude = mixed_response([chiral_parts(curv) for curv in matrices])
            error = abs(amplitude/exact - 1)
            curvature_error = max(np.max(abs(a-b)) for a, b in zip(matrices, continuum))
            print(f"  rounded={rounded}, h={h:.5f}, relative vertex error {error:.7g}, "
                  f"maximum curvature component error {curvature_error:.6g}")
            errors.append(error)
        assert errors[-1] < .003 and errors[-1] < errors[0]/30
    # Pure helicity selection: exchanging one polarization gives four legs of one chirality.
    flipped = [chiral_parts(c.conj() if i == 0 else c) for i, c in enumerate(continuum)]
    assert abs(mixed_response(flipped)) < 1e-12
    coarse_error, fine_error = [check_background_preparation(nodes, stencil, h) for h in (1/32, 1/64)]
    assert fine_error < .05 and fine_error < coarse_error/3
    check_curved_probes(nodes, stencil)
    check_ground_response()


if __name__ == "__main__":
    main()
