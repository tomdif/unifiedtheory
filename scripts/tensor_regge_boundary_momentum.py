"""Off-facet boundary response of the stationary Regge cell and all oscillator modes."""

from itertools import combinations

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm

from tensor_regge_stationary_star_continuation import (A, B, COARSE, CROSS, EDGE, SECTION,
                                                       STAR, solve)


E_A, E_B, F = (EDGE.index(q) for q in ((0,1),(3,4),(2,5)))


def flat_boundary(a,b):
    return np.array([3*a if j<3 else 3*b if i>=3 else a+b for i,j in EDGE])


def radius_squared(boundary, triangle):
    sides = np.array([boundary[EDGE.index(e)] for e in combinations(triangle,2)])
    return np.prod(sides)/(sides.sum()**2-2*sides@sides)


def vacuum(boundary, axes):
    """Twenty-four unit-mass real coordinates, including both auxiliary arms."""
    angle = [cell.evaluate(boundary)[2].item() for cell in COARSE]
    a,b = (radius_squared(boundary,tri) for tri in (A,B))
    D = a*a+a*b+b*b
    unit = np.eye(4)
    pin = np.kron(np.diag([np.sqrt(D)]*2+[0.]*4),unit)
    constraints = [pin[:8]]
    for j in range(2):
        off = 8+8*j
        rows = np.zeros((12,24))
        rows[:4,4:8] = -unit/np.sqrt(3)
        rows[:4,off:off+4] = unit
        rows[4:8,off:off+4] = -unit
        rows[4:8,off+4:off+8] = unit
        rows[8:,4:8] = unit/np.sqrt(3)
        rows[8:,off+4:off+8] = -expm(angle[j]*axes[j])
        constraints.append(rows)
    op = np.vstack(constraints)
    return np.sqrt(np.linalg.eigvalsh(op.T@op)).sum()/2


def mixed_difference(fn, x, edge, step):
    e,f = np.eye(len(x))[[edge,F]]
    return sum(i*j*fn(x+step*(i*e+j*f)) for i in (-1,1) for j in (-1,1))/(4*step**2)


def test(a,b):
    boundary = flat_boundary(a,b)
    radial = SECTION @ [a,b]
    D = a*a+a*b+b*b
    h = STAR.hessian(np.r_[boundary,radial])
    j = h[:15,15:] @ SECTION
    effective = h[:15,:15]-j @ np.linalg.solve(SECTION.T @ h[15:,15:] @ SECTION,j.T)
    target = np.array([-b*b/(6*a*D), -a*a/(6*b*D)])
    np.testing.assert_allclose(effective[[E_A,E_B],F],target,atol=1e-13)
    assert abs(COARSE[0].hessian(boundary)[E_B,F]) < 1e-14
    assert abs(COARSE[1].hessian(boundary)[E_A,F]) < 1e-14

    # The proper six-variable Schur response on genuinely curved saddles
    # approaches the centered value from both sides of the flat locus.
    points = []
    for step in (-.002,.002):
        curved = boundary+step*CROSS
        center = solve(curved, np.array([a,b]), SECTION)
        mat = STAR.hessian(np.r_[curved,center])
        fine = mat[:15,:15]-mat[:15,15:]@np.linalg.solve(mat[15:,15:],mat[15:,:15])
        points.append(fine[[E_A,E_B],F])
    np.testing.assert_allclose(np.mean(points,axis=0),target,atol=1e-5)

    ja,jb = np.zeros((4,4)),np.zeros((4,4))
    ja[0,1],ja[1,0] = 1,-1
    jb[2,3],jb[3,2] = 1,-1
    def c(w):
        t = w*w
        f0 = t+D+4*t/(3*(t+1))
        return 2/(3*(t+1)*(t+3)*f0)
    ez = quad(c,0,np.inf,epsabs=1e-13)[0]/np.pi
    expected = 4.5*ez*(1/a**2+1/b**2)/3
    observed = []
    for e in (E_A,E_B):
        fn = lambda v:-4.5*vacuum(v,(ja,jb))
        coarse = mixed_difference(fn,boundary,e,.004)
        fine = mixed_difference(fn,boundary,e,.002)
        observed.append((4*fine-coarse)/3)
    np.testing.assert_allclose(observed,expected,atol=8e-8)
    assert expected>0>max(target)
    print(f"radii²=({a:g},{b:g}): stationary Regge {target}, "
          f"oscillator {observed}, spectral integral {expected:.10f}")


if __name__ == "__main__":
    for radii in ((1.,1.),(1.,2.),(1.,3.),(2.,1.)):
        test(*radii)
