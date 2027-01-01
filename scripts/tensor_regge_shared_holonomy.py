"""Ordinary hinge transports of the common nine-simplex Regge star."""
from itertools import combinations, product

import numpy as np
from scipy.optimize import root

from tensor_regge_radon_star import BOUNDARY, STAR, O, ReggeCell


GRID = list(product(range(3), repeat=2))
CELLS = [tuple(v for v in range(6) if v not in (i, j + 3)) for i, j in GRID]
LINKS = [
    ((i, j), ((i + di) % 3, (j + dj) % 3))
    for i, j in GRID for di, dj in ((1, 0), (0, 1))
]
INCIDENCE = np.zeros((len(LINKS), len(GRID)))
for row, (source, target) in enumerate(LINKS):
    INCIDENCE[row, GRID.index(source)] = -1
    INCIDENCE[row, GRID.index(target)] = 1
CYCLES = np.eye(len(LINKS)) - INCIDENCE @ np.linalg.pinv(INCIDENCE)


def distances(points, u, height):
    edge = np.array([np.sum((points[i]-points[j])**2) + (u if i < 3 <= j else 0.)
                     for i, j in BOUNDARY])
    radii = np.sum(points**2, axis=1) + np.repeat(height, 3)
    return np.r_[edge, radii]


def face_frame(shared):
    axes, triangular = np.linalg.qr(shared.T, mode="complete")
    axes[:, :3] *= np.sign(np.diag(triangular[:3]))
    axes[:, 3] *= np.linalg.det(axes)
    return axes


def angles_and_transports(points, regge, u, estimate):
    def residual(height):
        grad = regge.values(distances(points, u, height))[1][15:]
        return grad.reshape(2, 3).sum(axis=1)

    fitted = root(residual, estimate, tol=1e-10)
    s = distances(points, u, fitted.x)
    _, grad, angles = regge.values(s)
    assert np.max(np.abs(grad[15:])) < 8e-11
    bdy = np.zeros((6, 6))
    for (i, j), length in zip(BOUNDARY, s):
        bdy[i, j] = bdy[j, i] = length
    coords = {}
    for at, cell in zip(GRID, CELLS):
        verts = list(cell)
        rr = s[15:][verts]
        gram = (rr[:, None] + rr[None, :] - bdy[np.ix_(verts, verts)]) / 2
        local = np.linalg.cholesky(gram)
        local[:, -1] *= np.sign(np.linalg.det(points[verts]))
        # Express every local frame in the original flat Cartesian frame at u=0.
        flat = np.linalg.cholesky(points[verts] @ points[verts].T)
        flat[:, -1] *= np.sign(np.linalg.det(points[verts]))
        coords[at] = dict(zip(verts, local @ np.linalg.solve(flat, points[verts])))
    transports = {}
    for a, b in LINKS:
        shared = sorted(coords[a].keys() & coords[b].keys())
        src = face_frame(np.array([coords[a][i] for i in shared]))
        dst = face_frame(np.array([coords[b][i] for i in shared]))
        transports[a, b] = dst @ src.T
    return angles, transports, fitted.x


def check(a, b):
    angles = np.arange(3)*2*np.pi/3
    tri = np.column_stack([np.cos(angles), np.sin(angles)])
    points = np.zeros((6, 4))
    points[:3, :2] = np.sqrt(a)*tri
    points[3:, 2:] = np.sqrt(b)*tri
    regge = ReggeCell(STAR)
    den = a*a+a*b+b*b
    h = min(a, b)*3e-5
    expected_height = np.array([a*a, b*b])/den
    samples = [angles_and_transports(points, regge, sign*h, sign*h*expected_height)
               for sign in [-1, 1]]
    (theta0, link0, h0), (theta1, link1, h1) = samples
    np.testing.assert_allclose((h1-h0)/(2*h), expected_height, rtol=5e-7)
    for n, hinge in enumerate(regge.hinges):
        if O in hinge:
            count_a = sum(i < 3 for i in hinge)
            expected = [3*np.sqrt(3)*a, -6*np.sqrt(a*b), 3*np.sqrt(3)*b][count_a]/den
            np.testing.assert_allclose((theta1[n]-theta0[n])/(2*h), expected, rtol=5e-7)
    tri_sum = np.zeros((4, 4))
    for axis in (0, 1):
        for line in range(3):
            vertices = [(j, line) if axis == 0 else (line, j) for j in range(3)]
            edges = list(zip(vertices, vertices[1:] + vertices[:1]))
            hol = []
            for link in (link0, link1):
                matrix = np.eye(4)
                for edge in edges:
                    matrix = link[edge] @ matrix
                hol.append(matrix)
            slope = (hol[1]-hol[0])/(2*h)
            tri_sum += slope.T @ slope/3
    deriv = np.array([(link1[edge]-link0[edge])/(2*h) for edge in LINKS])
    cycle_strain = (CYCLES @ deriv.reshape(len(LINKS), -1)).reshape(-1, 4, 4)
    shared = np.einsum('eji,ejk->ik', cycle_strain, cycle_strain)
    diag = 27*np.repeat(np.array([a*a, b*b]), 2)/den**2
    extra = 27*a*b/den**2
    np.testing.assert_allclose(tri_sum, np.diag(diag), atol=2e-8, rtol=6e-7)
    np.testing.assert_allclose(shared, np.diag(diag+extra), atol=2e-8, rtol=6e-7)
    # Full minimum on a single pinned graph at the two finite, nonzero curvatures.
    # Use a common pin for the four distinct Cartesian input directions.
    static = np.zeros((4, 4))
    for link in (link0, link1):
        diff = np.zeros((4*len(LINKS), 4*len(GRID)))
        for i, (start, end) in enumerate(LINKS):
            ia, ib = GRID.index(start), GRID.index(end)
            diff[4*i:4*i+4, 4*ia:4*ia+4] = -link[start, end]
            diff[4*i:4*i+4, 4*ib:4*ib+4] = np.eye(4)
        rest = np.linalg.lstsq(diff[:, 4:], -diff[:, :4], rcond=None)[0]
        result = diff[:, :4]+diff[:, 4:] @ rest
        static += result.T @ result/(2*h*h)
    np.testing.assert_allclose(static, shared, rtol=1e-6, atol=8e-8)
    print(f'a={a:g} b={b:g}: triangular ratio {tri_sum[0,0]/tri_sum[2,2]:.9g}, '
          f'shared ratio {shared[0,0]/shared[2,2]:.9g}, '
          f'square excess {np.trace(shared-tri_sum)/4:.9g}')


def check_selector_position():
    """Certify the position Hessian of the 4:1 selector for every radius ratio."""
    from sympy import Matrix, Rational, diag, ones, QQ, symbols, trace, zeros
    from sympy.polys.fields import field
    from tensor_regge_stationary_insertion import Jet, jets

    field_r, r = field("r", QQ)
    symbol_r = symbols("r")
    convert = field_r.from_expr
    tri = Matrix([[1, 0], [0, 1], [-1, -1]])
    points = diag(tri, tri)
    block = Matrix([[1, Rational(-1, 2)], [Rational(-1, 2), 1]])
    metric = diag(block, symbol_r*block)
    axis_motion = -ones(4, 1)*Matrix.eye(4).row(0)
    den = 1+symbol_r+symbol_r**2
    radial = Matrix([1, 1, symbol_r**2, symbol_r**2])/den
    cross = Matrix(4, 4, lambda i, j: int((i < 2) != (j < 2)))
    dg = (radial*ones(1, 4)+ones(4, 1)*radial.T-cross)/2
    numerator, denominator = {}, {}
    for cell in CELLS:
        base = points.extract(cell, range(4))
        g0 = base @ metric @ base.T
        g1 = axis_motion @ metric @ base.T+base @ metric @ axis_motion.T
        g2 = axis_motion @ metric @ axis_motion.T
        g = jets([g0, g1, g2], convert)
        q0 = g0.inv()
        q1 = -q0 @ g1 @ q0
        q2 = -q0 @ (g1 @ q1+g2 @ q0)
        series = [q0, q1, q2]
        q = jets(series, convert)
        dq = jets([-sum((series[i] @ dg @ series[n-i] for i in range(n+1)), zeros(4))
                   for n in range(3)], convert)
        vol = 3*symbol_r*abs(base.det())/4
        volume = Jet(convert(vol), convert(vol*trace(base.inv() @ axis_motion)))
        for i, j in combinations(range(4), 2):
            u, v = (k for k in range(4) if k not in (i, j))
            hinge = (cell[u], cell[v])
            area_squared4 = g[u][u]*g[v][v]-g[u][v]*g[u][v]
            cof = -dq[i][j] + q[i][j]*(dq[i][i]/q[i][i]+dq[j][j]/q[j][j])/2
            numerator[hinge] = numerator.get(hinge, Jet(0))+volume*cof
            if hinge in denominator:
                assert denominator[hinge] == area_squared4
            denominator[hinge] = area_squared4
    result = Jet(0)
    for (i, j), slope in numerator.items():
        weight = 4 if (i < 3) == (j < 3) else 1
        result += weight*slope*slope/denominator[i,j]
    assert result.const == 324/(1+r+r**2) and result.linear == 0
    assert 2*result.quadratic == 324*(2*r*r+r+12)/(r*(1+r+r*r)**2)
    print('Certified squared-deficit position Hessian for every positive radius ratio.')


def check_tilted_obstruction():
    """Exact mixed shape response on isoclinic, equally sized tilted triangles."""
    from sympy import Matrix, Rational, diag, ones, trace, zeros
    from tensor_regge_stationary_insertion import Jet
    from functools import cache

    frac = Rational
    tri = Matrix([[1, 0], [0, 1], [-1, -1]])
    points = diag(tri, tri)
    block = Matrix([[1, frac(-1, 2)], [frac(-1, 2), 1]])
    c = frac(3, 5)
    metric = block.row_join(c*block).col_join((c*block).row_join(block))
    # q-space uses the four rays and the negative sum for the apex gradient.
    lift = Matrix.eye(4).col_join(-ones(1, 4))
    ray = Matrix.eye(4).col_join(zeros(1, 4))
    ones4 = ones(1, 4)
    selectors = [Matrix([1, 1, 0, 0]), Matrix([0, 0, 1, 1])]
    radial = ones(4, 1)/3
    cross = Matrix(4, 4, lambda i, j: int((i < 2) != (j < 2)))
    dg = (radial*ones4+ones4.T*radial.T-cross)/2
    dh = [(v*ones4+ones4.T*v.T)/2 for v in selectors]

    @cache
    def setup(i, j):
        left, right, anchor = [k for k in range(5) if k not in (i, j)]
        edge = ray.row(left)-ray.row(anchor)
        other = ray.row(right)-ray.row(anchor)
        def gram_entries(matrix):
            return (edge.dot(matrix @ edge.T), other.dot(matrix @ other.T),
                    edge.dot(matrix @ other.T))
        return [gram_entries(mat) for mat in (dg, *dh)], gram_entries

    def direction(second_sign):
        motion = -(ones(4, 1) @ (Matrix.eye(4).row(0)+second_sign*Matrix.eye(4).row(2)))
        output = Jet(0)
        height_residual = [0, 0]
        slopes, grams, gains, height_slopes = {}, {}, {}, {}
        for cell in CELLS:
            base = points.extract(cell, range(4))
            series = [base @ metric @ base.T,
                      motion @ metric @ base.T+base @ metric @ motion.T,
                      motion @ metric @ motion.T]
            q0 = series[0].inv()
            q1 = -q0 @ series[1] @ q0
            qs = [q0, q1, -q0 @ (series[1] @ q1+series[2] @ q0)]
            q = [lift @ mat @ lift.T for mat in qs]
            dq = [-lift @ sum((qs[i] @ dg @ qs[n-i] for i in range(n+1)),
                              zeros(4)) @ lift.T for n in range(3)]
            height_dq = [-lift @ q0 @ h @ q0 @ lift.T for h in dh]
            vol = frac(3, 4)*(1-c*c)*abs(base.det())
            volume = Jet(vol, vol*trace(base.inv() @ motion))
            def entry(mats, i, j):
                return Jet(*(mat[i, j] for mat in mats))
            for i, j in combinations(range(5), 2):
                deriv, contract = setup(i, j)
                g11, g22, g12 = [Jet(*entries) for entries in zip(*map(contract, series))]
                darea = [(g22*p+g11*qv-2*g12*h12) for p, qv, h12 in deriv]
                det_face = g11*g22-g12*g12
                cofactor = -entry(dq,i,j)+entry(q,i,j)*(
                    entry(dq,i,i)/entry(q,i,i)+entry(dq,j,j)/entry(q,j,j))/2
                if j < 4:
                    retained = [n for n in range(4) if n not in (i, j)]
                    hinge = tuple(cell[n] for n in retained)
                    slopes[hinge] = slopes.get(hinge, Jet(0))+volume*cofactor
                    grams[hinge] = det_face
                    gains[hinge] = (Jet(4) if (hinge[0] < 3) == (hinge[1] < 3)
                                    else g11*g22/det_face)
                    if hinge not in height_slopes:
                        height_slopes[hinge] = [0, 0]
                    for n, hdq in enumerate(height_dq):
                        height_slopes[hinge][n] += vol*(-hdq[i,j]+q[0][i,j]*(
                            hdq[i,i]/q[0][i,i]+hdq[j,j]/q[0][j,j])/2)
                value = volume*cofactor/(4*det_face)
                output += darea[0]*value
                for n in range(2):
                    height_residual[n] += (darea[1+n]*value).const
        assert height_residual == [0, 0]
        selector = Jet(0)
        selector_residual = [0, 0]
        for hinge, numerator in slopes.items():
            scale = gains[hinge]/grams[hinge]
            if (hinge[0] < 3) == (hinge[1] < 3):
                assert numerator.const**2/grams[hinge].const == 3/(1-c*c)**2
            selector += scale*numerator*numerator
            for n in range(2):
                selector_residual[n] += scale.const*numerator.const*height_slopes[hinge][n]
        assert selector_residual == [0, 0]
        return 2*output.quadratic, 2*selector.quadratic

    # Polarize the Hessian on A0+B0 and A0-B0. Exterior angle*d²A
    # is independent of the insertion on the flat orbit and drops out.
    sym, v_sym = direction(1)
    anti, v_anti = direction(-1)
    mixed = (sym-anti)/4
    assert mixed == -frac(135, 16)
    assert sym == -frac(225,16)*2*(1+c) and anti == -frac(225,16)*2*(1-c)
    assert v_sym > 0 and v_anti > 0
    print('Normalized Wilson curvatures in orthonormal symmetric/antisymmetric axes:',
          v_sym/(2*(1+c)), v_anti/(2*(1-c)))
    print('Tilted unit triangles at cos(phi)=3/5: Regge mixed contraction', mixed,
          '(triangular-loop prediction 0)')


def check_coherent_return(a, b, cosine, phase):
    angles = np.arange(3)*2*np.pi/3
    tri = np.stack([np.cos(angles), np.sin(angles)], axis=1)
    other = np.stack([np.cos(angles+phase), np.sin(angles+phase)], axis=1)
    points = np.zeros((6, 4))
    points[:3, :2] = np.sqrt(a)*tri
    points[3:, :2] = np.sqrt(b)*cosine*other
    points[3:, 2:] = np.sqrt(b*(1-cosine**2))*other
    regge = ReggeCell(STAR)
    chain = np.array([[int(i < 3 <= j) for i, j in BOUNDARY]+[0]*6,
                      [0]*15+[1]*3+[0]*3, [0]*18+[1]*3])

    def curvature(position):
        base = distances(points-position, 0., [0., 0.])
        columns = np.array([regge.values(base+1e-19j*d)[1].imag/1e-19 for d in chain])
        hessian = chain @ columns.T
        return hessian[0,0]-hessian[0,1:] @ np.linalg.solve(hessian[1:,1:], hessian[1:,0])

    heights = np.array([a*a, b*b])/(a*a+a*b+b*b)
    base = distances(points, 0., [0., 0.])
    deficits = np.array([regge.values(base+1e-19j*d)[2].imag/1e-19 for d in chain]).T
    rows = []
    for i, hinge in enumerate(regge.hinges):
        if O in hinge:
            v, w, _ = hinge
            cos_angle = points[v] @ points[w]/np.linalg.norm(points[v])/np.linalg.norm(points[w])
            gain = 4. if (v < 3) == (w < 3) else 1/(1-cos_angle**2)
            rows.append(np.sqrt(gain)*deficits[i])
    selector = np.array(rows)
    np.testing.assert_allclose(np.linalg.lstsq(selector[:,1:], -selector[:,0], rcond=None)[0],
                               heights, atol=1e-11)

    step = 3e-4
    unit = step*np.eye(4)
    at_zero = curvature(np.zeros(4))
    target = np.zeros((4, 4))
    for i in range(4):
        for j in range(i+1):
            v, w = unit[i], unit[j]
            if i == j:
                value = (curvature(v)+curvature(-v)-2*at_zero)/step**2
            else:
                value = (curvature(v+w)+curvature(-v-w)-curvature(v-w)-curvature(-v+w))/(4*step**2)
            target[i,j] = target[j,i] = value

    h = 1e-5
    links = [angles_and_transports(points, regge, s*h, s*h*heights)[1] for s in (-1, 1)]
    groups = []
    for path in [[(0,0),(1,0),(2,0),(0,0)], [(0,0),(0,1),(0,2),(0,0)]]:
        holonomies = []
        for connection in links:
            matrix = np.eye(4)
            for edge in zip(path, path[1:]):
                matrix = connection[edge] @ matrix
            holonomies.append(matrix)
        groups.append(holonomies)
    returns = [groups[1][i].T @ groups[0][i] for i in (0, 1)]
    odd = (returns[1]-returns[0])/(2*h)
    np.testing.assert_allclose(-3*odd.T @ odd, target, atol=2e-6, rtol=7e-6)
    same = [groups[1][i] @ groups[0][i] for i in (0, 1)]
    even = (same[1]-same[0])/(2*h)
    assert np.linalg.norm(3*even.T @ even+target) > 0.1
    print(f'Coherent six-link return a={a:g}, b={b:g}, cos={cosine:g}, phase={phase:g}: '
          f'max discrepancy {np.abs(3*odd.T @ odd+target).max():.3g}')


if __name__ == '__main__':
    for shape in [(1., 1.), (1., 2.), (2., 1.), (.7, 4.3), (3., 5.)]:
        check(*shape)
    check_selector_position()
    check_tilted_obstruction()
    for params in [(1., 1., .6, 0.), (1., 2., .3, 0.), (.7, 4.3, .3, .45),
                   (2., 1., .6, np.pi/6)]:
        check_coherent_return(*params)
