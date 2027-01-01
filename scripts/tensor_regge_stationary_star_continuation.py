"""Test curved nine-simplex Regge saddles with all six radial lengths free."""

from collections import Counter
from itertools import combinations

import numpy as np
from scipy.optimize import root


A, B, O = (0, 1, 2), (3, 4, 5), 6
PAIR = tuple(combinations(range(5), 2))
EDGE = tuple(combinations(range(6), 2))
RAY = tuple((i, O) for i in range(6))
CROSS = np.array([int(i < 3 <= j) for i, j in EDGE])
SECTION = np.repeat(np.eye(2), 3, axis=0)
FLAT = np.array([3 if j < 3 else 6 if i >= 3 else 3 for i, j in EDGE], float)


class Ball:
    def __init__(self, cells, edges):
        self.cells = np.array(cells)
        self.edges = np.array(edges)
        facets = Counter(face for cell in cells for face in combinations(cell, 4))
        boundary = {t for face, count in facets.items() if count == 1
                    for t in combinations(face, 3)}
        inc = [tuple(t for k, t in enumerate(cell) if k not in (i, j))
               for cell in cells for i, j in PAIR]
        triangles = sorted(set(inc))
        self.incidence = np.array([triangles.index(t) for t in inc])
        self.interior = np.array([t not in boundary for t in triangles])
        self.angles = np.pi * (1 + self.interior.astype(int))
        self.triangle_edges = np.array([[edges.index(e) for e in combinations(t, 2)]
                                        for t in triangles])

    def evaluate(self, sq):
        """Cayley–Menger inverse gives dihedral cosines. Angles in radians."""
        dist = np.zeros((7, 7), dtype=sq.dtype)
        i, j = self.edges.T
        dist[i, j] = dist[j, i] = sq
        cell = dist[self.cells[:, :, None], self.cells[:, None, :]]
        cm = np.ones((len(cell), 6, 6), dtype=sq.dtype)
        cm[:, 0, 0] = 0
        cm[:, 1:, 1:] = cell
        inv = np.linalg.inv(cm)[:, 1:, 1:]
        i, j = np.array(PAIR).T
        cosine = inv[:, i, j] / np.sqrt(inv[:, i, i] * inv[:, j, j])
        deficit = self.angles.astype(sq.dtype)
        np.add.at(deficit, self.incidence, -np.arccos(cosine).ravel())
        sides = sq[self.triangle_edges]
        total = np.sum(sides, axis=1)
        area = np.sqrt(total**2 - 2 * np.sum(sides**2, axis=1)) / 4
        momentum = np.zeros_like(sq)
        increments = deficit[:, None] * (total[:, None] - 2*sides) / (16*area[:, None])
        np.add.at(momentum, self.triangle_edges, increments)
        return area @ deficit, momentum, deficit[self.interior]

    def hessian(self, sq):
        step = 1e-19
        return np.stack([self.evaluate(sq + 1j*step*v)[1].imag / step
                         for v in np.eye(len(sq))], axis=1)


STAR = Ball([a+b+(O,) for a in combinations(A, 2) for b in combinations(B, 2)],
            EDGE + RAY)
COARSE = (Ball([A+b for b in combinations(B, 2)], EDGE),
          Ball([a+B for a in combinations(A, 2)], EDGE))


def solve(boundary, initial, section):
    def equations(x):
        return section.T @ STAR.evaluate(np.r_[boundary, section @ x])[1][15:]

    def jacobian(x):
        h = STAR.hessian(np.r_[boundary, section @ x])[15:, 15:]
        return section.T @ h @ section

    sol = root(equations, initial, jac=jacobian, tol=1e-11)
    radial = section @ sol.x
    assert np.max(np.abs(STAR.evaluate(np.r_[boundary, radial])[1][15:])) < 2e-12
    return radial


def check_admissibility(squared):
    distance = np.zeros((7, 7))
    i, j = STAR.edges.T
    distance[i, j] = distance[j, i] = squared
    cell = distance[STAR.cells[:, :, None], STAR.cells[:, None, :]]
    grams = (cell[:, 0, 1:, None]+cell[:, None, 0, 1:]-cell[:, 1:, 1:])/2
    assert np.linalg.eigvalsh(grams).min() > 1e-3


def summary(boundary, radial):
    squared = np.r_[boundary, radial]
    check_admissibility(squared)
    action, f, delta = STAR.evaluate(squared)
    norm = np.linalg.norm
    assert abs(squared @ f-action) < 8e-14  # first-degree homogeneity
    a, b = (coarse.evaluate(boundary) for coarse in COARSE)
    changes = np.array([a[0]-action, b[0]-action, a[0]-b[0]])
    impulses = np.array([norm(a[1]-f[:15]), norm(b[1]-f[:15]), norm(a[1]-b[1])])
    return changes, impulses, norm(f[15:], np.inf), norm(delta, np.inf)


def hinge_barycenter(boundary, triangle):
    dist = np.zeros((6, 6))
    i, j = np.array(EDGE).T
    dist[i, j] = dist[j, i] = boundary
    v = np.array(triangle)
    return dist[v].mean(axis=0) - dist[np.ix_(v, v)].mean()/2


def certify_radial_root(boundary, radial, inverse):
    """Interval Krawczyk test on the exact four-decimal nonsymmetric boundary."""
    from mpmath import iv

    iv.dps = 35
    d = {e: iv.mpf(int(round(value*10000)))/10000 for e, value in zip(EDGE, boundary)}
    center = [iv.mpf(format(x, ".16f")) for x in radial]
    radius = iv.mpf("1e-9")
    box = [x + radius*iv.mpf([-1, 1]) for x in center]

    def radial_data(r):
        delta = {e: 2*iv.pi for e in EDGE}
        dd = {e: [iv.mpf(0) for _ in RAY] for e in EDGE}
        for cell in STAR.cells:
            v = list(cell[:4])
            gram = iv.matrix(4)
            for i, j in combinations(range(4), 2):
                gram[i, j] = gram[j, i] = (r[v[i]]+r[v[j]]-d[v[i], v[j]])/2
            for i in range(4):
                gram[i,i] = r[v[i]]
                assert iv.det(gram[:i+1,:i+1]).a > 0
            q = gram**-1
            rows = [sum(q[i,j] for j in range(4)) for i in range(4)]
            for i, j in combinations(range(4), 2):
                hinge = tuple(v[k] for k in range(4) if k not in (i,j))
                den = iv.sqrt(q[i,i]*q[j,j])
                c = -q[i,j]/den
                sn = iv.sqrt(1-c*c)
                delta[hinge] -= iv.atan2(sn, c)
                for k in range(4):
                    # d q_ij / d r_k = -(q_ik rowSum_j + rowSum_i q_kj)/2.
                    term = (q[i,k]*rows[j] + rows[i]*q[k,j])/(2*den)
                    term += c*(q[i,k]*rows[i]/q[i,i]+q[j,k]*rows[j]/q[j,j])/2
                    dd[hinge][v[k]] += term/sn
        residual, jac = iv.matrix(6,1), iv.matrix(6)
        for e, s in d.items():
            i, j = e
            total = s+r[i]+r[j]
            area = iv.sqrt(total**2-2*(s**2+r[i]**2+r[j]**2))/4
            deriv = {k:(total-2*r[k])/(16*area) for k in e}
            for k in e:
                residual[k] += delta[e]*deriv[k]
                for l in range(6):
                    jac[k,l] += dd[e][l]*deriv[k]
                for l in e:
                    dd_area = ((1-2*int(k==l))/16-deriv[k]*deriv[l])/area
                    jac[k,l] += delta[e]*dd_area
        return residual, jac, delta

    f, _, _ = radial_data(center)
    _, j, curvature = radial_data(box)
    y = iv.matrix([[iv.mpf(format(v, ".16g")) for v in row] for row in inverse])
    contraction = iv.eye(6)-y*j
    # Infinity norm divided by box radius of the entire Krawczyk displacement.
    ratio = max((abs((y*f)[i])/radius +
                 sum(abs(contraction[i,k]) for k in range(6))).b for i in range(6))
    curved = max(abs(v).a for v in curvature.values())
    assert ratio < 1 and curved > .16
    # Congruence by this numerical eigenbasis (enclosed as decimal rationals)
    # produces a strictly diagonally dominant real symmetric matrix throughout
    # the box. Scaling off-diagonals to zero preserves its inertia.
    _, basis = np.linalg.eigh((inverse+inverse.T)/2)
    v = iv.matrix([[iv.mpf(format(t, ".16g")) for t in row] for row in basis])
    rotated = v.T*j*v
    for i in range(6):
        assert abs(rotated[i,i]).a > sum(abs(rotated[i,k]).b for k in range(6) if k!=i)
    assert sum(rotated[i,i].b < 0 for i in range(6)) == 5
    print(f"  certified curved root in radius 1e-9  "
          f"relative Krawczyk bound={float(ratio):.5g}  "
          f"max absolute deficit lower bound={float(curved):.6f}  inertia=(-5,+1)")


def main():
    np.set_printoptions(precision=9)
    flat_radial = SECTION @ [1., 2.]
    changes, impulses, residual, delta = summary(FLAT, flat_radial)
    assert max(np.max(abs(changes)), max(impulses), residual, delta) < 5e-14
    for tau in (-.12, -.06, .03, .06, .12):
        b = FLAT + tau*CROSS
        radial = solve(b, np.array([1., 2.])+tau/3, SECTION)
        ds, dp, error, delta = summary(b, radial)
        assert min(abs(ds)) > 1e-6 and min(dp) > .001 and delta > .01
        print(f"tau={tau:+.3f}  radial={radial[[0,3]]}  max|R_i|={error:.2g}  "
              f"max|deficit|={delta:.7f}  dS[A-star,B-star,A-B]={ds}  |dp|={dp}")

    # At finite curvature the formerly translational eigenvalues are nonzero.
    # Disturb all boundary edge classes independently, without imposing a
    # height or position condition on the center. Start on the connected branch.
    shape = np.array([.94, -.63, .31, -.55, .26, -.84, .77, -.43, .61,
                      -.88, .37, .12, -.54, .72, -.31])
    for amp in (.001, .003, .006, .01):
        b = FLAT + tau*CROSS + amp*shape
        radial = solve(b, radial, np.eye(6))
    squared = np.r_[b, radial]
    h = STAR.hessian(squared)
    assert np.max(abs(h-h.T)) < 2e-13
    eig = np.linalg.eigvalsh(h[15:,15:])
    assert min(abs(eig)) > 2e-5
    ds, dp, error, delta = summary(b, radial)
    assert min(abs(ds)) > .0001 and min(dp) > .01 and delta > .01
    step = 2e-5
    def stationary_value(boundary):
        r = solve(boundary, radial, np.eye(6))
        return STAR.evaluate(np.r_[boundary, r])[0]

    grad = np.array([(stationary_value(b+step*v)-stationary_value(b-step*v))/(2*step)
                     for v in np.eye(15)])
    envelope_error = max(abs(grad-STAR.evaluate(squared)[1][:15]))
    assert envelope_error < 2e-8
    # Begin a fresh six-variable solve at each unrelaxed coarse realization.
    # Verify the distinct seed actions and all their boundary momenta by
    # pulling the fine gradient back along the barycenter section.
    for coarse, triangle in zip(COARSE, (A, B)):
        section = np.column_stack([hinge_barycenter(v, triangle) for v in np.eye(15)])
        seed = section @ b
        value, f, _ = STAR.evaluate(np.r_[b, seed])
        coarse_value, coarse_p, _ = coarse.evaluate(b)
        assert abs(value-coarse_value) < 2e-13
        assert max(abs(f[:15]+section.T @ f[15:]-coarse_p)) < 1e-13
        assert np.max(abs(f[15:])) > .2
        recovered = solve(b, seed, np.eye(6))
        assert max(abs(recovered-radial)) < 1e-10
        print(f"  coarse hinge {triangle}  seed max|R_i|={max(abs(f[15:])):.7f}  "
              f"relaxed radial agreement={max(abs(recovered-radial)):.2g}")
    print(f"asymmetric  radial={radial}  max|R_i|={error:.2g}  "
          f"max|deficit|={delta:.7f}  radial Hessian={eig}\n"
          f"  dS={ds}  |dp|={dp}  all 15 envelope error={envelope_error:.3g}")
    certify_radial_root(b, radial, np.linalg.inv(h[15:,15:]))


if __name__ == "__main__":
    main()
