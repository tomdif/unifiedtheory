"""Circumcentric sectional curvature and oriented edge moments on the nine-cell star."""

from itertools import combinations

import numpy as np
from scipy.spatial import ConvexHull

from tensor_regge_radon_star import BOUNDARY, STAR, ReggeCell, generic_example


PAIRS = list(combinations(range(6), 2))
CELLS = [v[:-1] for v in STAR]


def shapes(a, b):
    triangle = np.array([[1.,0.],[-.5,np.sqrt(3)/2],[-.5,-np.sqrt(3)/2]])
    points = np.zeros((6,4))
    points[:3,:2] = np.sqrt(a)*triangle
    points[3:,2:] = np.sqrt(b)*triangle
    return points


def deficit_and_arms(boundary, radial):
    """Unfold each hinge using the two remaining rays projected normal to it."""
    distances = np.zeros((6,6), dtype=radial.dtype)
    for (i,j), d in zip(PAIRS, boundary):
        distances[i,j] = distances[j,i] = d
    gram = (radial[:, None]+radial[None, :]-distances)/2
    deficits = np.full(len(PAIRS), 2*np.pi, dtype=radial.dtype)
    arms = np.zeros((6,len(PAIRS)), dtype=radial.dtype)
    for h,(i,j) in enumerate(PAIRS):
        face = [i,j]
        hinge = gram[np.ix_(face,face)]
        for cell in CELLS:
            if i not in cell or j not in cell:
                continue
            other = [k for k in cell if k not in face]
            cross = gram[np.ix_(face,other)]
            normal = gram[np.ix_(other,other)]-cross.T @ np.linalg.solve(hinge,cross)
            deficits[h] -= np.arccos(normal[0,1]/np.sqrt(normal[0,0]*normal[1,1]))
        for v,w in ((i,j),(j,i)):
            # Place v on the positive horizontal axis. The hinge circumcenter
            # has horizontal coordinate |Ov|/2, signed vertical coordinate arm.
            length = np.sqrt(radial[v])
            along = gram[v,w]/length
            perpendicular = np.sqrt(radial[w]-along**2)
            arms[v,h] = (radial[w]-length*along)/(2*perpendicular)
    return deficits, arms


def dual_polygons(points):
    centers = [np.linalg.solve(points[list(cell)],np.sum(points[list(cell)]**2,axis=1)/2)
               for cell in CELLS]
    areas = []
    for i,j in PAIRS:
        polygon = np.array([c for cell,c in zip(CELLS,centers) if i in cell and j in cell])
        basis = np.linalg.svd(points[[i,j]])[2][2:].T
        areas.append(ConvexHull(polygon @ basis).volume)
    return np.array(areas)


def check_symmetric(a, b):
    points = shapes(a,b)
    boundary = np.array([np.sum((points[i]-points[j])**2) for i,j in PAIRS])
    radial = np.sum(points**2,axis=1)
    mixed = np.array([i<3<=j for i,j in PAIRS], dtype=float)
    classes = np.array([0 if j<3 else 1 if i>=3 else 2 for i,j in PAIRS])
    groups = [classes == c for c in range(3)]
    expected_dual = [3*np.sqrt(3)*b/4, 3*np.sqrt(3)*a/4, 3*np.sqrt(a*b)]
    dual = dual_polygons(points)
    for group, expected in zip(groups,expected_dual):
        np.testing.assert_allclose(dual[group],expected)

    def slopes(heights):
        epsilon = 1e-16
        shift = np.repeat(heights,3)
        angles,_ = deficit_and_arms(boundary+1j*epsilon*mixed,radial+1j*epsilon*shift)
        return angles.imag/epsilon

    base = slopes([0,0])
    jacobian = np.column_stack([slopes(v)-base for v in np.eye(2)])
    bare_fit = -np.linalg.lstsq(jacobian, base, rcond=None)[0]
    expect_bare = np.array([4*a/b,4*b/a])/(1+4*a/b+4*b/a)
    np.testing.assert_allclose(bare_fit,expect_bare)
    def ricci(heights):
        sectional = slopes(heights)/dual
        in_b, in_a, mixed = [sectional[group].mean() for group in groups]
        return np.array([in_a+2*mixed,in_b+2*mixed])
    ricci_base = ricci([0,0])
    ricci_jac = np.column_stack([ricci(v)-ricci_base for v in np.eye(2)])
    heights = -np.linalg.solve(ricci_jac,ricci_base)
    d = a*a+a*b+b*b
    np.testing.assert_allclose(heights,[a*a/d,b*b/d])
    residual = slopes(heights)
    for group, expected in zip(groups,[4/d,4/d,-2/d]):
        np.testing.assert_allclose(residual[group]/dual[group],expected)
    _, arms = deficit_and_arms(boundary,radial)
    np.testing.assert_allclose(arms @ residual,0,atol=2e-13)
    sine_holdout = -(arms @ residual**3)/6
    expected_holdout = np.repeat([-13.5*np.sqrt(a)*b*b*(3*b-4*a)/d**3,
                                  -13.5*np.sqrt(b)*a*a*(3*a-4*b)/d**3],3)
    np.testing.assert_allclose(sine_holdout,expected_holdout,atol=1e-13)
    print(f"a={a:g}, b={b:g}, bare holonomy {bare_fit}, Ricci heights {heights}, "
          f"residual sine coefficient {sine_holdout[0]:.8f}, {sine_holdout[-1]:.8f}")


def check_skew():
    transform = np.array([[1.,.3,.15,-.25],[.05,1.1,.2,.05],[0,0,.85,.12],[0,0,.1,1.2]])
    points = generic_example(np.array([.2,.34,.46]),np.array([.41,.23,.36]),transform)
    boundary = np.array([np.sum((points[i]-points[j])**2) for i,j in PAIRS])
    radial = np.sum(points**2,axis=1)
    d = np.cos(np.arange(15)+.2)
    r = np.sin(np.arange(6)+.7)
    star = ReggeCell(STAR)
    for epsilon in (.004,.002,.001):
        shifted = radial+epsilon*r
        angles, arms = deficit_and_arms(boundary+epsilon*d,shifted)
        lengths = np.r_[boundary+epsilon*d,shifted]
        _, gradient, _ = star.values(lengths)
        np.testing.assert_allclose(arms @ angles,2*np.sqrt(shifted)*gradient[-6:],atol=1e-13)
        sine_error = np.linalg.norm(arms @ (np.sin(angles)-angles))
        for levers in arms:
            measured = check_ancilla(angles, levers)
            assert measured >= -1e-14
        print(f"asymmetric curved data {epsilon:g}, largest log-angle flux error "
              f"{max(abs(arms @ angles-2*np.sqrt(shifted)*gradient[-6:])):.2g}, "
              f"sine/log difference {sine_error:.5g}")


def check_ancilla(angles, levers):
    active = levers != 0
    d, angles = levers[active], angles[active]
    norm = sum(abs(d))
    weights = np.sqrt(abs(d)/norm)
    size = len(d)
    source = np.r_[weights, np.zeros(size)]
    detector = np.r_[np.zeros(size), np.sign(d)*weights]
    cosine, sine = np.diag(np.cos(angles)), np.diag(np.sin(angles))
    transport = np.block([[cosine,-sine],[sine,cosine]])
    mismatch = transport.T @ detector
    pin = 1.7
    h = pin*(np.eye(2*size)-np.outer(source,source)) + np.outer(mismatch,mismatch)
    lowest = np.linalg.eigvalsh(h)[0]
    probability = (d @ np.sin(angles)/norm)**2
    target = 2*pin*probability/(1+pin+np.sqrt((1+pin)**2-4*pin*probability))
    np.testing.assert_allclose(lowest,target,atol=4e-15)
    return lowest


if __name__ == "__main__":
    for a,b in ((1,1),(1,2),(.7,1.8),(2,1.5)):
        check_symmetric(a,b)
    check_skew()
