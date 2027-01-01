"""Test a face-normal boost and its length-glued Lorentzian hinge phases."""

from itertools import combinations, permutations, product

import numpy as np
from scipy import linalg
from scipy.integrate import quad
from scipy.optimize import brentq
import mpmath as mp
import sympy as sym


GAMMA = .274066858232829996


def corner_test():
    for twice_j in (1, 2, 5, 20, 100):
        j = twice_j/2
        rho = GAMMA*(j+1)
        m = np.arange(-j, j+1)
        raising = np.diag(np.sqrt((j-m[:-1])*(j+m[:-1]+1)), -1)
        angular = [(raising+raising.T)/2, (raising-raising.T)/(2j), np.diag(m)]
        norm = np.sqrt(j*(j+1))
        normal_charge = sum((rho/(j+1))*a @ a for a in angular)/norm
        assert linalg.norm(normal_charge - GAMMA*norm*np.eye(twice_j+1), 2) < 2e-13
        variance = (1+GAMMA**2)*(2*j+1)/(2*j+3)
        # Off-diagonal boost into spin j+1 on the highest-weight input.
        ell = j+1
        alpha_squared = ((ell**2-j**2)*(ell**2+rho**2))/(ell**2*(4*ell**2-1))
        assert np.isclose(alpha_squared*(ell**2-j**2), variance)
    spins = np.arange(1, 301)/2
    length = np.sqrt(spins*(spins+1))
    prob = (2*spins+1)*np.exp(-2*np.pi*GAMMA*length)
    assert abs(sum(prob)-1) < 1e-13
    print(f'All-spin aligned fixed-normal charge / intrinsic charge = {prob@spins/(prob@length):.10f}')


# A spacelike central edge joined to the eight faces of an octahedron.
POINTS = np.vstack([[-.75, 0, 0, 0], [.75, 0, 0, 0],
                    *[s*axis for axis in np.eye(4)[1:] for s in (1, -1)]])
FLAT = np.zeros((4, 4))
FLAT[0, 0] = 1.
FLAT[1:, 1:] = np.full((3, 3), -.52) + 1.52*np.eye(3)
FACES = list(product((2, 3), (4, 5), (6, 7)))
SIMPLICES = [(0, 1, *face) for face in FACES]
EDGES = set(edge for simplex in SIMPLICES for edge in combinations(simplex, 2))
BASE = {edge: (POINTS[edge[1]]-POINTS[edge[0]]) @ FLAT @ (POINTS[edge[1]]-POINTS[edge[0]])
        for edge in EDGES}


def simplex_metric(simplex, lengths):
    root, *rest = simplex
    basis = (POINTS[rest]-POINTS[root]).T
    radii = [lengths[tuple(sorted((root, v)))] for v in rest]
    gram = (np.add.outer(radii, radii) -
            [[0 if i == j else lengths[tuple(sorted((i, j)))] for j in rest] for i in rest])/2
    assert np.sum(np.linalg.eigvalsh(gram) < 0) == 1
    inv = np.linalg.inv(basis)
    return inv.T @ gram @ inv


def wedge(simplex, metric, tri):
    tangent = (POINTS[list(tri[1:])]-POINTS[tri[0]]).T
    rest = [k for k in simplex if k not in tri]
    legs = (POINTS[rest]-POINTS[tri[0]]).T
    gram = tangent.T @ metric @ tangent
    assert np.linalg.eigvalsh(gram)[0] > 0
    coupling = tangent.T @ metric @ legs
    normal = legs.T @ metric @ legs - coupling.T @ np.linalg.solve(gram, coupling)
    assert min(np.diag(normal)) > 0 and np.linalg.det(normal) < 0
    cosine = normal[0, 1]/np.sqrt(np.prod(np.diag(normal)))
    angle = -np.sign(cosine)*np.arccosh(abs(cosine))
    return np.sqrt(np.linalg.det(gram))/2, angle


def spacetime(central, perturbation):
    lengths = BASE.copy()
    lengths[(0, 1)] = central
    lengths[(2, 4)] += perturbation
    return [simplex_metric(simplex, lengths) for simplex in SIMPLICES]


def deficits(metrics):
    return np.array([sum(wedge(simplex, metric, (0, 1, v))[1]
                         for simplex, metric in zip(SIMPLICES, metrics) if v in simplex)
                     for v in range(2, 8)])


def action(metrics):
    # On this causal branch all facet normals are timelike. Boundary exterior
    # constants multiply fixed boundary areas, and the imaginary offsets do
    # not vary. This is the varying real part including the boundary angles.
    return sum(np.prod(wedge(simplex, metric, tri)) for simplex, metric in zip(SIMPLICES, metrics)
               for tri in combinations(simplex, 3))


def edge_residual(central, perturbation):
    radius2 = BASE[0, 2]
    derivative = (2*radius2-central)/(4*np.sqrt(4*central*radius2-central**2))
    return derivative*sum(deficits(spacetime(central, perturbation)))


def transports(metrics, v):
    incident = [i for i, simplex in enumerate(SIMPLICES) if v in simplex]
    i, j, k, last = incident
    cycle = (i, j, last, k, i)
    holonomy = np.eye(4)
    for left, right in zip(cycle, cycle[1:]):
        shared = sorted(set(SIMPLICES[left]).intersection(SIMPLICES[right]))
        assert len(shared) == 4
        tangent = (POINTS[shared[1:]] - POINTS[shared[0]]).T
        covector = linalg.null_space(tangent.T)[:, 0]
        frames = []
        for index in (left, right):
            normal = np.linalg.solve(metrics[index], covector)
            assert normal @ covector < 0
            normal /= np.sqrt(-normal @ covector)
            frames.append(np.column_stack([tangent, normal]))
        turn = frames[1] @ np.linalg.inv(frames[0])
        assert np.max(abs(turn.T @ metrics[right] @ turn-metrics[left])) < 1e-11
        holonomy = turn @ holonomy
    return holonomy


def check_curved_star():
    center = BASE[0, 1]
    assert np.max(abs(deficits(spacetime(center, 0.)))) < 1e-12
    perturbation = .025
    root = brentq(lambda c: edge_residual(c, perturbation), center-.01, center, xtol=2e-14)
    metrics = spacetime(root, perturbation)
    angles = deficits(metrics)
    assert abs(edge_residual(root, perturbation)) < 1e-12
    assert np.min(abs(angles)) > .01
    for v, angle in zip(range(2, 8), angles):
        holonomy = transports(metrics, v)
        assert abs(np.trace(holonomy) - 2 - 2*np.cosh(angle)) < 3e-13
    for c in (root-.005, root, root+.005):
        step = .00001
        derivative = (action(spacetime(c+step, perturbation))-action(spacetime(c-step, perturbation)))/(2*step)
        assert abs(derivative - edge_residual(c, perturbation)) < 5e-9
    print(f'Lorentzian stationary central squared length {root:.12f}, signed deficits {angles}.')
    return root


def face_tables(central, perturbation):
    """Areas and total angles for all faces at many central squared lengths."""
    metrics = np.array([spacetime(c, perturbation) for c in central])
    tables = {}
    for index, simplex in enumerate(SIMPLICES):
        metric = metrics[:, index]
        for tri in combinations(simplex, 3):
            others = [k for k in simplex if k not in tri]
            basis = (POINTS[[*tri[1:], *others]] - POINTS[tri[0]]).T
            gram = basis.T @ metric @ basis
            tangential = gram[:, :2, :2]
            coupling = gram[:, :2, 2:]
            normal = gram[:, 2:, 2:] - coupling.transpose(0, 2, 1) @ np.linalg.solve(tangential, coupling)
            cosine = normal[:, 0, 1]/np.sqrt(normal[:, 0, 0]*normal[:, 1, 1])
            angle = -np.sign(cosine)*np.arccosh(abs(cosine))
            area = np.sqrt(np.linalg.det(tangential))/2
            if tri in tables:
                previous_area, previous_angle = tables[tri]
                np.testing.assert_allclose(previous_area, area, atol=2e-14)
                previous_angle += angle
            else:
                tables[tri] = (area, angle)
    return tables


def encoded_face_overlap(target, angle, subdivisions):
    """Return the encoded overlap divided by the exact mean-charge phase."""
    n = np.floor(np.hypot(1., target/GAMMA)-1)
    low = GAMMA*np.sqrt(n*(n+2))
    width = GAMMA*(2*n+3)/(np.sqrt(n*(n+2)) + np.sqrt((n+1)*(n+3)))
    p = (target-low)/width
    assert np.min(p) >= -1e-8 and np.max(p) <= 1+1e-8
    p = np.clip(p, 0, 1)
    state = np.sqrt(np.stack([1-p, p], axis=-1))
    reflection = 2*state[..., :, None]*state[..., None, :] - np.eye(2)
    centered = width[:, None]*np.stack([-p, 1-p], axis=-1)
    quarter = np.eye(2)*np.exp(1j*angle[:, None, None]*centered[:, None, :]/(4*subdivisions))
    step = quarter @ reflection @ (quarter @ quarter) @ reflection @ quarter
    gate = np.linalg.matrix_power(step, subdivisions)
    return np.einsum('ni,nij,nj->n', state, gate, state)


def check_length_interference(root):
    # Inner product from the same input and output length wave packet, with
    # all singlet ancillas prepared and read in their initial state.
    nodes, weights = np.polynomial.legendre.leggauss(180)
    nodes *= 5
    weights *= np.exp(-nodes**2/2)
    weights /= sum(weights)
    centers = [root, root+.006]
    for area_unit in (1e-6, 1e-8):
        values = []
        for center in centers:
            lengths = center + area_unit**.6*nodes
            tables = face_tables(lengths, .025)
            bare = sum(area*angle for area, angle in tables.values())
            assert abs(bare[0] - action(spacetime(lengths[0], .025))) < 2e-13
            encoded = np.ones(len(nodes), dtype=complex)
            for area, angle in tables.values():
                encoded *= encoded_face_overlap(area/area_unit, angle, 8)
            assert np.max(abs(encoded-1)) < .001
            integrand = np.exp(1j*(bare-bare[len(nodes)//2])/area_unit)*encoded
            values.append(abs(weights @ integrand))
        print(f'  area unit {area_unit:.0e}: coherent returns at saddle/off saddle {values}')
        assert values[0] > .995
        if area_unit == 1e-8:
            assert values[1] < .001


def check_face_unitary():
    # A singlet pair has twice the one-puncture charge. Reflect around the
    # unique real two-level encoding with the desired mean charge.
    for j in (0., .5, 3., 50.):
        b = 2*GAMMA*np.sqrt(np.array([j, j+.5])*np.array([j+1, j+1.5]))
        for prob in (.01, .3, .5, .91):
            state = np.sqrt([1-prob, prob])
            reflection = 2*np.outer(state, state) - np.eye(2)
            mean = (1-prob)*b[0]+prob*b[1]
            for delta in (.6, -.3, .15):
                quarter = np.diag(np.exp(1j*delta*b/4))
                gate = quarter @ reflection @ (quarter @ quarter) @ reflection @ quarter
                assert np.max(abs(gate.conj().T @ gate - np.eye(2))) < 3e-14
                error = np.linalg.norm(gate @ state - np.exp(1j*mean*delta)*state)
                width = abs(delta)*(b[1]-b[0])/2
                bound = width**3*np.exp(width)/3
                assert error < bound + 1e-14
    # A fixed number of echoes per hinge; curvature squared is extensive in 4D.
    prob = .3
    state = np.sqrt([1-prob, prob])
    ref = 2*np.outer(state, state) - np.eye(2)
    gap = GAMMA*np.sqrt(3)
    for n in (2, 4, 8, 16):
        delta = n**-2
        q = np.diag([1., np.exp(1j*delta*gap/4)])
        target = np.exp(1j*prob*delta*gap)
        echoed = q @ ref @ (q @ q) @ ref @ q
        error = n**4*np.linalg.norm(echoed @ state - target*state)
        raw = abs(state @ (q @ q @ q @ q) @ state)**(n**4)
        print(f'  {n**4:5d} hinges, echoed norm error bound {error:.6g}, plain overlap {raw:.9f}')
        assert error < .004/n**2


def check_phase_derivatives():
    p, z = sym.symbols('p z')
    polynomial = (1-p)*(1-2*p+2*p*z)**2 + p*z**2*(2*(1-p)+(2*p-1)*z)**2
    terms = sym.Poly(polynomial, z).terms()
    for k, target in enumerate([1, 0, 0, sym.I*p*(p-1)*(2*p-1)/8]):
        derivative = sum(v*(sym.I*(sym.Rational(index[0],4)-p))**k for index,v in terms)
        assert sym.simplify(derivative-target) == 0
    def residual(prob, y):
        phase = mp.exp(mp.j*y/4)
        return ((1-prob)*(1-2*prob+2*prob*phase)**2
                + prob*phase**2*(2*(1-prob)+(2*prob-1)*phase)**2)*mp.exp(-mp.j*prob*y)
    with mp.workdps(40):
        for n in (4, 8, 16, 32):
            h = mp.mpf(1)/n
            area_unit = h**3
            label = int(mp.sqrt(1+(n/GAMMA)**2)-1)
            errors = []
            # Both sides of a charge boundary and the interior of one bin.
            for lower, prob in ((label-1, 1), (label, 0), (label, mp.mpf('.3'))):
                gap = GAMMA*(mp.sqrt((lower+1)*(lower+3))-mp.sqrt(lower*(lower+2)))
                y = h**2*gap
                derivative = mp.diff(lambda t: residual(t, y), prob)*h**2/(area_unit*gap)
                derivative += mp.diff(lambda t: residual(prob, t), y)*2*h**2*gap
                errors.append(abs(mp.im(derivative/residual(prob,y)))*area_unit/h**4)
            error = float(max(errors))
            assert error < .05*float(h)**4
            print(f'  h=1/{n}, area unit h^3: normalized phase derivative error {error:.5g}.')


def check_smooth_charge_encoding():
    # Convolve the affine interpolation probabilities with an even bump.
    # Derivatives of order >= 2 of a smoothed ramp are bump derivatives.
    x = sym.symbols('x')
    bump = sym.exp(-1/(1-x**2))
    derivatives = [sym.lambdify(x, sym.diff(bump, x, k), 'numpy') for k in range(5)]
    integral = quad(derivatives[0], -1, 1, epsabs=1e-14)[0]
    width = GAMMA/4
    def ramp_jet(s):
        if abs(s) >= width:
            return np.array([max(s, 0.), float(s>0), 0., 0., 0., 0., 0.])
        u = s/width
        cumulative = quad(derivatives[0], -1, u)[0]/integral
        moment = quad(lambda t: t*derivatives[0](t), -1, u)[0]/integral
        return np.array([s*cumulative-width*moment, cumulative,
                         *[fn(u)/(integral*width**(k+1)) for k, fn in enumerate(derivatives)]])
    levels = GAMMA*np.sqrt(np.arange(101)*np.arange(2,103))
    for label in (3, 15, 97):
        for fraction in (-.53, 0., .73):
            target = levels[label]+fraction*width
            support = levels[label-1:label+2]
            jets = []
            for n in range(label-1, label+2):
                before, center, after = [ramp_jet(target-levels[k]) for k in (n-1, n, n+1)]
                jets.append((before-center)/(levels[n]-levels[n-1]) -
                            (center-after)/(levels[n+1]-levels[n]))
            jets = np.stack(jets)
            probabilities = jets[:, 0]
            assert min(probabilities) > -1e-13 and abs(sum(probabilities)-1) < 1e-13
            assert abs(probabilities @ support-target) < 1e-13
            # Differentiate partition of unity and exact mean through sixth order.
            for k in range(1, 7):
                scale = max(1., max(abs(jets[:,k])))
                assert abs(sum(jets[:,k])) < 5e-14*scale
                assert abs(jets[:,k] @ (support-target)-int(k==1)) < 5e-14*scale
            state = np.sqrt(np.maximum(probabilities,0))
            reflection = 2*np.outer(state,state)-np.eye(3)
            angles = .71*(support-target)
            unit = np.diag(np.exp(.25j*angles))
            overlap = state @ unit @ reflection @ unit @ unit @ reflection @ unit @ state
            moments = [probabilities @ np.exp(.25j*k*angles) for k in (1,2,3,4)]
            a,b,c,d = moments
            assert abs(overlap-(4*a*a*b-4*a*c+d)) < 3e-14
    print('  smooth three-charge encoding: partition, mean, six derivatives and unitary overlap pass.')


def anchored_stars():
    # The minimal vertex of each representative triangle is the origin.
    axes = np.eye(4, dtype=int)
    for offset in product((-1, 0), repeat=4):
        for perm in permutations(range(4)):
            vertices = offset + np.vstack([np.zeros(4, dtype=int), np.cumsum(axes[list(perm)], axis=0)])
            origin = np.flatnonzero(np.all(vertices == 0, axis=1))
            if not len(origin):
                continue
            start = origin[0]
            for i, j in combinations(range(start+1, 5), 2):
                others = [k for k in range(5) if k not in (start, i, j)]
                yield vertices[[i, j, *others]]


def cubic_mesh_test():
    pairs = list(combinations(range(4), 2))
    direction = np.array([1, 2, 3, 4])
    skew = np.array([[1,.03,0,.01], [0,1,-.02,0], [0,0,1,.01], [0,0,0,1.]])
    lorentz = np.eye(4) - 1.01*np.outer(direction,direction)/(direction@direction)
    for metric in (skew.T @ skew, lorentz, skew.T @ lorentz @ skew):
        weight = np.zeros((6, 6))
        count = 0
        for vertices in anchored_stars():
            count += 1
            gram = vertices @ metric @ vertices.T
            tangential = gram[:2, :2]
            project = np.vstack([-np.linalg.solve(tangential, gram[:2, 2:]), np.eye(2)])
            normal = project.T @ gram @ project
            assert min(np.diag(normal)) > 0 and np.linalg.det(tangential) > 0
            shadow = np.zeros((4, 4, 6, 6))
            for i, j in pairs:
                p, q = vertices[[i, j]]
                biv = np.array([p[k]*q[l]-p[l]*q[k] for k, l in pairs])
                shadow[i,j] = shadow[j,i] = np.outer(biv, biv)/6
            ds = np.einsum('im,ijab,jn->mnab', project, shadow, project)
            rate = ds[0,1] - normal[0,1]*(ds[0,0]/normal[0,0]+ds[1,1]/normal[1,1])/2
            weight += np.linalg.det(tangential)*rate / abs(round(np.linalg.det(vertices)))
        assert count == 240
        inv = np.linalg.inv(metric)
        expected = 2*np.linalg.det(metric)*np.array([[inv[i,k]*inv[j,l]-inv[i,l]*inv[j,k]
                                                      for k,l in pairs] for i,j in pairs])
        error = np.max(abs(weight - expected))
        assert error < 5e-11
        print(f'  det(g)={np.linalg.det(metric):.5g}, full curvature coefficient error {error:.3g}.')


def exact_lorentzian_coefficient():
    direction = sym.Matrix([1, 2, 3, 4])
    metric = sym.eye(4)-sym.Rational(101, 3000)*direction*direction.T
    pairs = list(combinations(range(4), 2))
    sectional_weights = {}
    for points in anchored_stars():
        x = sym.Matrix(points.tolist())
        gram = x*metric*x.T
        tang = gram[:2, :2]
        project = (-tang.inv()*gram[:2, 2:]).col_join(sym.eye(2))
        normal = project.T*gram*project
        prefactor = tang.det()/(6*abs(x.det()))
        for i, j in pairs:
            bivector = tuple(x[i,k]*x[j,l]-x[i,l]*x[j,k] for k,l in pairs)
            mixed = project[i,0]*project[j,1] + project[j,0]*project[i,1]
            diagonal = sum(project[i,k]*project[j,k]/normal[k,k] for k in (0, 1))
            weight = prefactor*(mixed-normal[0,1]*diagonal)
            sectional_weights[bivector] = sectional_weights.get(bivector, 0)+weight
    actual = sum((v*sym.Matrix(b)*sym.Matrix(b).T for b,v in sectional_weights.items()), sym.zeros(6))
    inv = metric.inv()
    expected = 2*metric.det()*sym.Matrix([[inv[i,k]*inv[j,l]-inv[i,l]*inv[j,k] for k,l in pairs]
                                           for i,j in pairs])
    assert metric.det() == -sym.Rational(1, 100) and actual == expected
    print('  rational Lorentzian metric: exact equality of all 21 bivector coefficients.')


def smooth_regge_density(base, size, vertices):
    """Mean hinge action density on a nonconstant Lorentzian conformal metric."""
    h = 2*np.pi/size
    times = h*np.arange(size)[:, None, None, None]
    inverse00 = np.linalg.inv(base)[0, 0]
    def interval(p, q):
        d = q-p
        flat = np.einsum('...i,ij,...j->...', d, base, d)
        mid = times + h*(p[..., 0]+q[..., 0])/2
        f, df = .08*np.sin(mid), .08*np.cos(mid)
        # Signed midpoint interval through fourth order. The connection
        # contraction simplifies to exp(2f) f'^2 (d.g.d)^2 g0^00.
        correction = (-2*f+4*df**2)*d[..., 0]**2*flat/24 - df**2*flat**2*inverse00/12
        return np.exp(2*f)*(flat+h*h*correction)
    radii = interval(np.zeros(4), vertices[:, :, None, :])
    mutual = interval(vertices[:, :, None, :], vertices[:, None, :, :])
    grams = (radii + radii.swapaxes(-1,-2) - mutual)/2
    flat = vertices @ base @ vertices.swapaxes(-1,-2)
    def wedge_data(gram):
        tang = gram[..., :2, :2]
        cross = gram[..., :2, 2:]
        det = tang[...,0,0]*tang[...,1,1]-tang[...,0,1]**2
        adj = np.stack([tang[...,1,1], -tang[...,0,1], -tang[...,0,1], tang[...,0,0]], axis=-1)
        projected = (adj.reshape(tang.shape) @ cross)/det[...,None,None]
        normal = gram[..., 2:, 2:] - cross.swapaxes(-1,-2) @ projected
        c = normal[..., 0, 1]/np.sqrt(normal[..., 0, 0]*normal[..., 1, 1])
        return c, np.sqrt(det)/2
    c0, _ = wedge_data(flat)
    c, area = wedge_data(grams)
    sign = np.sign(c0.real)
    # The flat wedges sum to zero around every interior hinge separately.
    angle_diff = -sign*(np.arccosh(sign*c)-np.arccosh(sign*c0))
    return np.mean(np.sum(area*angle_diff, axis=1))/h**2


def check_smooth_variation():
    axis = np.array([-2, -1, 1, 2])
    base = np.eye(4) - 1.04*np.outer(axis, axis)/(axis@axis)
    inv = np.linalg.inv(base)
    times = 2*np.pi*np.arange(2048)/2048
    average = np.mean(np.exp(.16*np.sin(times))*(.08*np.cos(times))**2)
    scale = 3*np.sqrt(-np.linalg.det(base))*average
    target = scale*inv[0,0]
    tensor = scale*(inv*inv[0,0]/2 - np.outer(inv[0], inv[0]))
    vertices = np.array(list(anchored_stars()))
    errors = []
    for n in (32, 64, 128):
        actual = smooth_regge_density(base, n, vertices)
        variations = np.zeros((4,4))
        step = 1e-16
        for i in range(4):
            for j in range(i, 4):
                shift = base.astype(complex)
                shift[i, j] += 1j*step
                if i != j:
                    shift[j, i] += 1j*step
                directional = smooth_regge_density(shift, n, vertices).imag/step
                variations[i,j] = variations[j,i] = directional/(1 if i == j else 2)
        error = linalg.norm(variations - tensor)/linalg.norm(tensor)
        errors.append(error)
        print(f'  period/{n}, hinge density {actual:.9g} (target {target:.9g}), '
              f'ten-component variation relative error {error:.6g}.')
    assert errors[-1] < .02 and errors[-1] < errors[0]/10


def check_matter_graph():
    # Three independent scalar readings change a squared edge by the sum of
    # squared internal displacements; only simplex volume is evaluated.
    basis = np.array([[1,.2,-.1,.4], [.1,1,.3,0], [0,.1,1,.2], [.2,0,.1,1]])
    gram = basis.T @ np.diag([-1.,1,1,1]) @ basis
    fields = np.array([[.2,.6,.3], [-.5,.1,.4], [.3,-.4,.2], [.7,.2,-.3]])
    graph = fields @ fields.T
    terms = [(p, (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2)))
             for p in permutations(range(4))]
    def volume(g):
        determinant = sum(sign*np.prod(g[range(4), p]) for p, sign in terms)
        return np.sqrt(-determinant)/24
    def clock(g, epsilon):
        return -(volume(g+epsilon*graph)-volume(g))/epsilon
    inverse = np.linalg.inv(gram)
    norm = np.trace(inverse @ graph)
    target = -volume(gram)*norm/2
    stress = volume(gram)*(inverse @ graph @ inverse - inverse*norm/2)/2
    for epsilon in (.001, .0001):
        actual_stress = np.empty_like(gram)
        for i in range(4):
            for j in range(i,4):
                g = gram.astype(complex)
                g[i,j] += 1e-14j
                if i != j:
                    g[j,i] += 1e-14j
                deriv = clock(g, epsilon).imag/1e-14
                actual_stress[i,j] = actual_stress[j,i] = deriv/(1 if i == j else 2)
        err = linalg.norm(actual_stress-stress)/linalg.norm(stress)
        assert abs(clock(gram, epsilon)-target) < .1*epsilon
        assert err < 2*epsilon
    print(f'  graph volume, three matter fields and all ten stress components: relative error {err:.5g}.')


def main():
    corner_test()
    root = check_curved_star()
    check_length_interference(root)
    check_face_unitary()
    check_phase_derivatives()
    check_smooth_charge_encoding()
    cubic_mesh_test()
    exact_lorentzian_coefficient()
    check_smooth_variation()
    check_matter_graph()


if __name__ == '__main__':
    main()
