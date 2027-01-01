"""Finite-range certificates and regional readings for mixed spin occupations."""

from collections import defaultdict
from functools import cache
from itertools import product

import numpy as np
import sympy as sy

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


ORIGIN = (0, 0, 0)
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


def inverse(shift):
    return tuple(-x for x in shift)


@cache
def walk(steps, position):
    """Integer coefficient of (6 + sum of the six axial shifts)**steps."""
    if sum(position) > steps:
        return 0
    if steps == 0:
        return int(position == ORIGIN)
    total = 6*walk(steps-1, position)
    for axis, step in product(range(3), [-1, 1]):
        neighbor = list(position)
        neighbor[axis] += step
        total += walk(steps-1, tuple(sorted(map(abs, neighbor))))
    return total


def soft_witness(symbols, degree=24):
    _, _, _, gradients, scalar = symbols
    raw_metric = sy.diag(1, 1, 1, 2, 2, 2)
    lap = {ORIGIN: 6, **{axis: -1 for axis in AXES}, **{inverse(axis): -1 for axis in AXES}}
    vector = [[defaultdict(int) for _ in AXES] for _ in range(6)]
    twice_differentiated = [defaultdict(int) for _ in range(6)]
    scalar_row = [defaultdict(int) for _ in range(6)]
    for component, axis, shift, coefficient in gradients:
        g = coefficient*int(raw_metric[component, component])
        vector[component][axis][inverse(shift)] += g
        twice_differentiated[component][difference(inverse(shift), AXES[axis])] += g
        twice_differentiated[component][inverse(shift)] -= g
    for _, component, shift, coefficient in scalar:
        scalar_row[component][shift] += coefficient

    @cache
    def coefficient(shift):
        position = tuple(sorted(map(abs, shift)))
        return sum((s+1)*12**(degree-1-s)*walk(s, position) for s in range(degree))

    def pairing(left, right, factor=None):
        if factor is None:
            factor = {ORIGIN: 1}
        return sum(a*b*c*coefficient(tuple(vj-uj+wj for vj, uj, wj in zip(v, u, w)))
                   for u, a in left.items() for v, b in right.items() for w, c in factor.items())

    diagonal = pairing(lap, lap)
    block = sy.zeros(6)
    for i in range(6):
        for j in range(i+1):
            normal = sum(pairing(g, h, lap) for g, h in zip(vector[i], vector[j]))
            value = (4*diagonal*raw_metric[i, j] - 2*normal
                     + pairing(twice_differentiated[i], twice_differentiated[j])
                     - 2*pairing(scalar_row[i], scalar_row[j]))
            block[i, j] = block[j, i] = value / sy.Integer(4*144*12**(degree-1))

    # In raw symmetric matrix coordinates the unit flavor has xy=1/2, yz=-1/2.
    dual = sy.Matrix([0, 0, 0, 1, -1, 0])
    certificate = block-dual*dual.T/2-raw_metric/250
    assert all(certificate[:i, :i].det() > 0 for i in range(1, 7))
    inverse_weight = np.diag(1/np.sqrt(np.array(raw_metric.diagonal(), dtype=float).ravel()))
    margin = inverse_weight @ np.array(block-dual*dual.T/2, dtype=float) @ inverse_weight
    print(f"finite soft witness: 6 positive rational principal minors, margin {np.linalg.eigvalsh(margin)[0]:.9f}")
    return inverse_weight @ np.array(block, dtype=float) @ inverse_weight


def check_symbol(symbols, expected):
    evaluate = symbol_functions(symbols)
    # This grid integrates the compact trigonometric polynomial exactly.
    # Use the closed Fourier contractions from the native G and scalar rows.
    size = 32
    k = (np.arange(size)+0.37)*2*np.pi/size
    wave = np.stack(np.meshgrid(k, k, k, indexing="ij"), axis=-1).reshape(-1, 3)
    v = np.sin(wave/2)
    ell = 4*np.sum(v*v, axis=1)
    n = v/np.linalg.norm(v, axis=1)[:, None]
    screen = np.eye(3)-n[:, :, None]*n[:, None, :]
    pairs = [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0)]
    phase = np.stack([np.exp(0.5j*(wave[:, i]+wave[:, j])) for i, j in pairs], axis=1)
    basis = np.zeros((6, 3, 3))
    for f, (i, j) in enumerate(pairs):
        basis[f, i, j] = basis[f, j, i] = 1 if i == j else 1/np.sqrt(2)
    cutoff = 1-(1+24*ell/12)*(1-ell/12)**24
    numerical = np.zeros((6, 6), dtype=complex)
    for j, test in enumerate(basis):
        field = screen @ test @ screen-screen*np.trace(screen @ test, axis1=1, axis2=2)[:, None, None]/2
        columns = np.einsum("kxy,ixy->ki", field, basis)*phase*phase[:, j].conj()[:, None]
        if j == 0:
            # The complex staggering convention is fixed directly by C.
            index = 1111
            assert np.linalg.norm(evaluate(wave[index])[2] @ columns[index]) < 1e-12
        numerical[:, j] = np.mean(cutoff[:, None]*columns, axis=0)
    assert np.max(np.abs(numerical-expected)) < 2e-13


def check_six_readings():
    period = 192
    anchor = (40, 40, 40)
    offsets = [(0, 0, 64), (32, 0, 0), (0, 32, 0), (0, 0, 32),
               (32, 32, 0), (32, 0, 32), (0, 32, 32)]
    patterns = []
    for kind in range(7):
        defects = set()
        for tile in range(8):
            base = (period*tile+anchor[0], anchor[1], anchor[2])
            chosen = offsets[kind if tile < 2 else tile-2]
            defects.add(base)
            defects.add(tuple(x+y for x, y in zip(base, chosen)))
        shape = [8*period, period, period]
        for a in defects:
            for b in defects-{a}:
                lengths = [abs(x-y) for x, y in zip(a, b)]
                assert sum(min(s, n-s) for s, n in zip(lengths, shape)) > 27
        counts = [sum(tuple((x+y) % n for x, y, n in zip(site, shift, shape)) in defects
                      for site in defects) for shift in offsets[1:]]
        assert len(defects) == 16
        patterns.append(np.array(counts)/8)
    matrix = np.stack(patterns[1:])-patterns[0]
    assert np.array_equal(matrix, np.eye(6)/4)
    print(f"six regional bond differences: determinant {np.linalg.det(matrix):.8f}, same 16 defects")


def check_conditional_energy(symbols):
    evaluate = symbol_functions(symbols)
    flavor = np.r_[np.ones(3)/np.sqrt(3), np.zeros(3)]
    nu, kappa = 0.34, 45/4
    d, e = 1-nu, 1-2*nu
    comm = d*np.eye(6) - nu*np.outer(flavor, flavor)
    root = np.sqrt(d)*np.eye(6) + (np.sqrt(e)-np.sqrt(d))*np.outer(flavor, flavor)
    for wave in [[0.6, -0.9, 1.1], [1.3, 0.75, 0.12], [-1.4, 2.2, 2.7]]:
        constraint = evaluate(wave)[2]
        ell = 4*np.sum(np.sin(np.array(wave)/2)**2)
        _, _, vh = np.linalg.svd(constraint, full_matrices=True)
        overlap = np.linalg.norm(vh[4:] @ flavor)**2
        free_trace = d*(1+e/(e+nu*overlap))
        invariant = (1+ell)*np.trace(comm)/4-(np.sqrt(ell)-1)**2*free_trace/4
        stiffness = root @ constraint.conj().T @ constraint @ root

        def sqrtm(matrix):
            values, vectors = np.linalg.eigh(matrix)
            return (vectors*np.sqrt(values)) @ vectors.conj().T

        previous_gap = np.inf
        for penalty in [20., 200., 2000., 10000.]:
            poles = np.linalg.svd(sqrtm(comm+penalty*stiffness) @ sqrtm(ell*comm+penalty*stiffness),
                                  compute_uv=False)
            energy = (sum(poles)-penalty*np.trace(stiffness).real)/2
            gap = invariant-energy
            assert 0 < gap < previous_gap
            previous_gap = gap
        assert abs(energy-invariant) < 1e-4

    for lower, upper_fraction in [(0.1, 0.25), (0.36, 0.17), (0.47, 0.29)]:
        populations = np.array([lower, 1-lower])
        probabilities = np.array([1-upper_fraction, upper_fraction])
        mean = probabilities @ populations
        variance = probabilities @ (populations-mean)**2
        guard = kappa*(lower*(1-lower)+probabilities @ populations**3)
        uniform_guard = kappa*(mean*(1-mean)+mean**3)
        assert abs(guard-uniform_guard-kappa*mean*variance) < 2e-15

    for size in [24, 48, 72]:
        axis = 2*np.pi*(np.arange(size)+0.37)/size
        k = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1)
        v = np.sin(k/2)
        ell = 4*np.sum(v**2, axis=-1)
        n2 = 4*v**2/ell[..., None]
        # A staggered trace is diagonal. Contract the screen projector
        # using its trace and the squared norm of the projected matrix.
        phases = np.exp(1j*k)/np.sqrt(3)
        normal_component = np.sum(n2*phases, axis=-1)
        projected = 1/3 + abs(normal_component)**2 - abs(np.sum(phases, axis=-1)-normal_component)**2/2
        assert np.min(projected) > -1e-14
        e = 1/32
        nu, d = (1-e)/2, (1+e)/2
        weight = (np.sqrt(ell)-1)**2/4
        soft = d*(1+e/(e+nu*projected))
        estimate = 7/4*(6-7*nu)-np.mean(weight*soft)+kappa*(nu*d+nu**3)
        saturated = 35/8-np.mean(weight)/2+3*kappa/8
        assert saturated-estimate > 0.022
        print(f"vacuum energy per site L={size}: trace trial {estimate:.8f}, saturated {saturated:.8f}")


def check_trace_variation(symbols):
    w, gradient, scalar_row, _, _ = symbols
    f = [v-1 for v in w]
    f_bar = [1/v-1 for v in w]
    ell = sum(a*b for a, b in zip(f, f_bar))
    squares = sum(v*v for v in f)
    squares_bar = sum(v*v for v in f_bar)
    twice_numerator = (-4*ell*(sum(f)*sum(f_bar)-ell)
                       + (squares-ell*sum(w))*(sum(f_bar)**2-squares_bar))
    conjugates = {v: 1/v for v in w}

    def adjoint(matrix):
        return matrix.xreplace(conjugates).T

    metric = sy.diag(1, 1, 1, 2, 2, 2)
    trace_tensor = sy.Matrix([1, 1, 1, 0, 0, 0])
    off_tensor = sy.Matrix([0, 0, 0, 1, 1, 1])
    gradient_adjoint = adjoint(gradient)*metric
    forward = sy.Matrix(f)
    gram = 2*(ell*sy.eye(3)+forward*adjoint(forward))
    assert (gradient_adjoint*gradient-gram).applyfunc(sy.expand).is_zero_matrix
    assert sy.expand((scalar_row*metric.inv()*adjoint(scalar_row))[0]-2*ell**2) == 0
    normal_trace = gradient_adjoint*trace_tensor
    normal_off = gradient_adjoint*off_tensor
    inverse_gram_scaled = ell*sy.eye(3)-forward*adjoint(forward)/2
    native_scaled = (-adjoint(normal_trace)*inverse_gram_scaled*normal_off
                     -adjoint(scalar_row*trace_tensor)*(scalar_row*off_tensor))[0]
    assert sy.expand(native_scaled-twice_numerator) == 0
    check = sy.lambdify(w, twice_numerator/(2*ell**2), "numpy")
    evaluate = symbol_functions(symbols)
    trace = np.r_[np.ones(3), np.zeros(3)]
    off = np.r_[np.zeros(3), np.sqrt(2)*np.ones(3)]
    for point in [[-1.7, 0.1, 1.4], [1.3, -0.7, 0.2], [0.4, 1.1, 2.7]]:
        _, _, vh = np.linalg.svd(evaluate(point)[2], full_matrices=True)
        native = np.vdot(vh[4:] @ trace, vh[4:] @ off)
        assert abs(native-check(*np.exp(1j*np.array(point)))) < 2e-13

    tangent = sy.symbols("x y z", real=True)

    @cache
    def cleared(t, power):
        return sy.Poly(((1+sy.I*t)**(2+power)*(1-sy.I*t)**(2-power)).expand(), *tangent)

    transformed = sy.Poly(0, *tangent)
    for term in sy.Add.make_args(twice_numerator.expand()):
        exponents = [int(term.as_powers_dict().get(v, 0)) for v in w]
        assert max(map(abs, exponents)) <= 2
        monomial = sy.prod(v**p for v, p in zip(w, exponents))
        transformed -= (term/monomial)*sy.prod(cleared(t, p) for t, p in zip(tangent, exponents))
    real_part = sy.Poly.from_dict({m: sy.re(c) for m, c in transformed.terms()}, tangent)
    x, y, z = tangent
    sizes = []
    for first, second in product([1, -1], repeat=2):
        ordered = real_part.as_expr().subs({x: first*x, y: second*(x+y), z: x+y+z}, simultaneous=True)
        coefficients = sy.Poly(ordered, *tangent).coeffs()
        assert min(coefficients) > 0
        sizes.append(len(coefficients))
    assert sizes == [86, 95, 95, 95]
    print(f"trace/off-diagonal Fourier sign: positive integer coefficients in the four sectors {sizes}")


def check_polarization_speeds(symbols):
    evaluate = symbol_functions(symbols)
    # This unit tensor is an example with a nonzero continuum TT projection
    # along the first axis. No assumption about the global optimizer enters.
    flavor = np.r_[np.ones(3)/np.sqrt(12), np.full(3, 0.5)]
    nu = 29/60
    d, e = 1-nu, 1-2*nu
    root = np.sqrt(d)*np.eye(6)+(np.sqrt(e)-np.sqrt(d))*np.outer(flavor, flavor)
    for k in [[0.03, 0., 0.], [0.71, -0.23, 0.38], [1.5, 0.24, -1.35]]:
        constraint = evaluate(k)[2]
        _, _, basis = np.linalg.svd(constraint, full_matrices=True)
        overlap = np.linalg.norm(basis[4:] @ flavor)**2
        _, _, soft = np.linalg.svd(constraint @ root, full_matrices=True)
        speeds = np.linalg.eigvalsh(soft[4:] @ (root @ root) @ soft[4:].conj().T)
        assert np.allclose(speeds, [d*e/(e+nu*overlap), d], rtol=0, atol=1e-13)
        if k[1] == k[2] == 0:
            assert np.allclose(speeds, [62/555, 31/60], rtol=0, atol=1e-13)
    print("two polarization frequencies agree with independent normal-space diagonalization")


def check_screen_calibration():
    # A basis for real traceless symmetric matrices in physical coordinates.
    basis = [sy.diag(1, -1, 0), sy.diag(0, 1, -1)]
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        tensor = sy.zeros(3)
        tensor[i, j] = tensor[j, i] = 1
        basis.append(tensor)
    conditions = sy.zeros(0, 25)
    ranks = []
    for normal in [*AXES, (1, 1, 0), (1, 0, 1)]:
        transverse_test = sy.Matrix.hstack(*(b*sy.Matrix(normal) for b in basis))
        for screen_vector in transverse_test.nullspace():
            # vec(A) is flattened by rows. Each condition is D_n A v = 0.
            conditions = conditions.col_join(sy.kronecker_product(transverse_test, screen_vector.T))
        ranks.append(conditions.rank())
    assert ranks == [6, 12, 18, 23, 24]
    assert conditions.nullspace() == [sy.eye(5).reshape(25, 1)]
    print(f"five transverse screens: exact calibration ranks {ranks}, only scalar normalization survives")


if __name__ == "__main__":
    symbol_data, _ = stencil_symbols()
    diagonal_block = soft_witness(symbol_data)
    check_symbol(symbol_data, diagonal_block)
    check_six_readings()
    check_conditional_energy(symbol_data)
    check_trace_variation(symbol_data)
    check_polarization_speeds(symbol_data)
    check_screen_calibration()
