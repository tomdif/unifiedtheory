"""Direct dihedral check of the five radial equations on a Euclidean 4-simplex star."""

from itertools import combinations
from fractions import Fraction

import mpmath as mp


VERTICES = range(5)
HINGES = tuple(combinations(VERTICES, 2))


def gradient(radii, cosmological):
    """Differentiate area deficits and volume at fixed boundary squared lengths."""
    deficits = {hinge: 2 * mp.pi for hinge in HINGES}
    grad_volume = [mp.mpf(0) for _ in VERTICES]
    for omitted in VERTICES:
        included = [i for i in VERTICES if i != omitted]
        gram = mp.matrix(4)
        for a, i in enumerate(included):
            for b, j in enumerate(included):
                gram[a, b] = (radii[i] + radii[j] - int(i != j)) / 2
        inverse = gram**-1
        volume = mp.sqrt(mp.det(gram)) / 24
        for a, i in enumerate(included):
            grad_volume[i] += volume * sum(inverse[a, b] for b in range(4)) / 2
        for a, b in combinations(range(4), 2):
            c, d = (index for index in range(4) if index not in (a, b))
            cosine = -inverse[c, d] / mp.sqrt(inverse[c, c] * inverse[d, d])
            deficits[included[a], included[b]] -= mp.acos(cosine)
    result = [-cosmological * entry for entry in grad_volume]
    for i, j in HINGES:
        x, y = radii[i], radii[j]
        width = mp.sqrt(2 * (x + y) - 1 - (x - y)**2)
        result[i] += deficits[i, j] * (1 - x + y) / (4 * width)
        result[j] += deficits[i, j] * (1 - y + x) / (4 * width)
    return result


def symmetric_solution(s):
    w = 4 * s - 1
    v = 8 * s - 3
    delta = 2 * mp.pi - 3 * mp.acos((2 * s - 1) / (6 * s - 2))
    cosmological = 24 * delta * mp.sqrt(v / w)
    alpha = (2 * s - 1) / v
    angular = -3 * (5 * s - 2) / (2 * (3 * s - 1) * w * mp.sqrt(v))
    gauge = angular + delta / mp.sqrt(w) * (4 - alpha - (5 + 3 / w) / 4)
    return delta, cosmological, gauge


def direct_hessian(s, cosmological):
    # High precision central differences of all five independent edge equations.
    step = mp.mpf('1e-23')
    jac = mp.matrix(5)
    for j in VERTICES:
        plus = [s + (step if i == j else 0) for i in VERTICES]
        minus = [s - (step if i == j else 0) for i in VERTICES]
        a, b = gradient(plus, cosmological), gradient(minus, cosmological)
        for i in VERTICES:
            jac[i, j] = (a[i] - b[i]) / (2 * step)
    return jac


def spherical_deficits(parameters):
    """Four independent interior coordinates in the positive orthant of S^4."""
    ray = mp.matrix([mp.exp(x) for x in parameters] + [1])
    y = ray / mp.norm(ray)
    deficits = {hinge: 2 * mp.pi for hinge in HINGES}
    for omitted in VERTICES:
        included = [i for i in VERTICES if i != omitted]
        simplex = mp.eye(5)
        for a, i in enumerate(included, 1):
            simplex[0, a] = simplex[a, 0] = y[i]
        dual = simplex**-1
        for i, j in combinations(included, 2):
            k, ell = (1 + included.index(n) for n in included if n not in (i, j))
            cos_theta = -dual[k, ell] / mp.sqrt(dual[k, k] * dual[ell, ell])
            deficits[i, j] -= mp.acos(cos_theta)
    return mp.matrix(list(deficits.values())), mp.matrix([mp.acos(value) for value in y])


def check_spherical_motion():
    point = mp.matrix(['0.3', '-0.25', '0.45', '-0.1'])
    deficits, _ = spherical_deficits(point)
    assert mp.norm(deficits) < mp.mpf('1e-85')
    step = mp.mpf('1e-20')
    edges = mp.matrix(5, 4)
    for j in range(4):
        tangent = mp.eye(4)[:, j] * step
        dp, ep = spherical_deficits(point + tangent)
        dm, em = spherical_deficits(point - tangent)
        assert mp.norm(dp-dm) / (2 * step) < mp.mpf('1e-63')
        edges[:, j] = (ep-em) / (2 * step)
    assert mp.det(edges.T * edges) > mp.mpf('1e-6')
    print('spherical orbit Gram determinant', mp.nstr(mp.det(edges.T * edges), 12))


def flat_radii(barycentric):
    return [(1 - 2 * value + mp.fdot(barycentric, barycentric)) / 2
            for value in barycentric]


def correction(barycentric):
    numerator = mp.fprod(barycentric) * sum(1 / value for value in barycentric)**2
    return numerator / ((1 - mp.fdot(barycentric, barycentric)) * 288 * mp.sqrt(5))


def check_nonsymmetric_refinement():
    barycentric = [mp.mpf(x) / 20 for x in (2, 3, 4, 5, 6)]
    radii = flat_radii(barycentric)
    tangent = [1, -1, 0, 0, 0]
    ds = [mp.fdot(barycentric, tangent) - value for value in tangent]
    counterforce = mp.diff(lambda h: correction([b + h*u for b, u in zip(barycentric, tangent)]), 0)

    def transverse(t, coupling):
        return sum(gradient([r+t for r in radii], coupling))

    expected_stiffness = mp.sqrt(5) * (1 - mp.fdot(barycentric, barycentric)) / (20 * mp.fprod(barycentric))
    assert abs(mp.diff(lambda t: transverse(t, 0), 0) - expected_stiffness) < mp.mpf('1e-80')
    expected_vt = mp.sqrt(5) / 120 * sum(1/b for b in barycentric)
    assert abs(transverse(0, -1) - expected_vt) < mp.mpf('1e-80')
    previous = None
    for coupling in map(mp.mpf, ('1e-3', '1e-4', '1e-5')):
        t = mp.findroot(lambda trial: transverse(trial, coupling), 0)
        force = mp.fdot(ds, gradient([r+t for r in radii], coupling))
        residual = abs(force / coupling**2 + counterforce)
        assert abs(counterforce) > mp.mpf('1e-6')
        if previous is not None:
            assert mp.mpf('0.095') < residual / previous < mp.mpf('0.105')
        previous = residual
        print('coupling', mp.nstr(coupling), 'corrected tangential derivative / coupling^2',
              mp.nstr(residual, 10))


MOVE_EDGES = tuple(combinations(range(6), 2))


def move_squared(a, b, c):
    return mp.matrix([a if j < 3 else b if i >= 3 else c for i, j in MOVE_EDGES])


def flip_action_gradient(squared, reverse=False):
    lengths = dict(zip(MOVE_EDGES, squared))
    center = (3, 4, 5) if reverse else (0, 1, 2)
    surround = tuple(i for i in range(6) if i not in center)
    angles = {}
    for omitted in surround:
        vertices = [i for i in range(6) if i != omitted]
        edge = lambda i, j: lengths[tuple(sorted((i, j)))] if i != j else 0
        base, *rest = vertices
        gram = mp.matrix([[(edge(base, i) + edge(base, j) - edge(i, j)) / 2
                           for j in rest] for i in rest])
        deriv = mp.matrix([[-1] * 4] + mp.eye(4).tolist())
        dual = deriv * gram**-1 * deriv.T
        for i, j in combinations(range(5), 2):
            face = tuple(v for k, v in enumerate(vertices) if k not in (i, j))
            if face not in angles:
                angles[face] = 2 * mp.pi if face == center else mp.pi
            angles[face] -= mp.acos(-dual[i, j] / mp.sqrt(dual[i, i] * dual[j, j]))

    action, force = mp.mpf(0), dict.fromkeys(MOVE_EDGES, mp.mpf(0))
    for triangle, angle in angles.items():
        edges = list(combinations(triangle, 2))
        x, y, z = (lengths[e] for e in edges)
        area = mp.sqrt(2 * (x*y+y*z+z*x) - (x*x+y*y+z*z)) / 4
        action += area * angle
        for e in edges:
            force[e] += angle * (x+y+z - 2 * lengths[e]) / (16 * area)
    return action, mp.matrix([force[e] for e in MOVE_EDGES]), angles[center]


def check_flip_force():
    eta = move_squared(-1, -1, 1)
    shape = move_squared(1, -1, 0)
    step = mp.mpf('1e-20')
    for a, b in ((mp.mpf(1), mp.mpf(2)), (mp.mpf(1), mp.mpf(1))):
        squared = move_squared(a, b, (a+b) / 3)
        def force(data):
            return flip_action_gradient(data)[1] - flip_action_gradient(data, True)[1]
        assert mp.norm(force(squared)) < mp.mpf('1e-84')
        measured = mp.matrix(15)
        for i in range(15):
            dq = step * mp.eye(15)[:, i]
            measured[:, i] = (force(squared+dq) - force(squared-dq)) / (2 * step)
        assert mp.mnorm(measured - (1/a - 1/b) * eta * eta.T / 2) < mp.mpf('1e-35')
    for tau in map(mp.mpf, ('1e-4', '-1e-6', '1e-8')):
        squared = move_squared(1, 1, mp.mpf(2)/3+tau)
        sa, pa, deficit = flip_action_gradient(squared)
        sb, pb, other = flip_action_gradient(squared, True)
        assert abs(sa-sb) + abs(deficit-other) < mp.mpf('1e-86')
        normalized = mp.fdot(pa-pb, shape) / deficit**2
        assert abs(normalized + mp.mpf(1)/6) < 8 * abs(tau)
        assert mp.norm(pa-pb - shape * mp.fdot(pa-pb, shape)/6) < mp.mpf('1e-84')
        print('symmetric flip deficit', mp.nstr(deficit, 8),
              'boundary shape force / deficit^2', mp.nstr(normalized, 12))

    cycle = [(1, 2), (2, 3), (3, 1)]
    area_only = sum(Fraction(a*b*(a-b), 12) for a, b in cycle)
    assert area_only == Fraction(-1, 6)
    print('area-only cycle inconsistency', area_only)
    for a0, b0 in cycle:
        a, b = mp.mpf(a0), mp.mpf(b0)
        ratio = a*b / (3*mp.sqrt(3)*(a*a+a*b+b*b))
        def corrected_difference(c):
            data = move_squared(a, b, c)
            sa, _, da = flip_action_gradient(data)
            sb, _, db = flip_action_gradient(data, True)
            return sa - sb + ratio * mp.sqrt(3) * (a*da**2 - b*db**2) / 4
        assert abs(mp.diff(corrected_difference, (a+b)/3, 2)) < mp.mpf('1e-84')


def run():
    mp.mp.dps = 90
    flat = mp.mpf(2) / 5
    ident, ones = mp.eye(5), mp.ones(5) / 5
    for shift in ('0', '-1e-3', '1e-3', '-1e-7', '1e-7'):
        s = flat + mp.mpf(shift)
        delta, cosmological, gauge = symmetric_solution(s)
        assert max(map(abs, gradient([s] * 5, cosmological))) < mp.mpf('1e-80')
        jac = direct_hessian(s, cosmological)
        radial = sum(jac[0, j] for j in VERTICES)
        assert mp.mnorm(jac - gauge * (ident - ones) - radial * ones) < mp.mpf('1e-36')
        if s == flat:
            assert abs(radial - 25 * mp.sqrt(5)) < mp.mpf('1e-36')
            print('flat radial eigenvalue', mp.nstr(radial, 13))
            continue
        ratio = gauge / (radial * delta**2)
        assert gauge > 0 and radial > 0
        if abs(s-flat) < mp.mpf('1e-6'):
            assert abs(300 * ratio - 1) < mp.mpf('2e-5')
        print('offset', shift, 'deficit', mp.nstr(delta, 9),
              'lambda_g / (lambda_r delta^2)', mp.nstr(ratio, 12))
    check_spherical_motion()
    check_nonsymmetric_refinement()
    check_flip_force()


if __name__ == '__main__':
    run()
