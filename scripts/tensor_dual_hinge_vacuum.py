"""Boundary phase of two positive harmonic loops with elementary face rotations."""

import numpy as np
from scipy.linalg import expm


def generator(i, j):
    matrix = np.zeros((4, 4))
    matrix[i, j], matrix[j, i] = 1, -1
    return matrix


JA, JB = generator(0, 1), generator(2, 3)
FRAMES = (expm(.37*generator(0, 2)), expm(.28*generator(1, 2)))


def loop_energy_squared_lengths(angle, plane, boundary, spring=1.):
    """Minimize the three separate transported link energies over both interior sites."""
    unit = np.eye(4)
    a, b = FRAMES
    holonomy = expm(angle*plane)
    links = (a, b@a.T, holonomy@b.T)
    difference = np.block([[unit, 0*unit], [-links[1], unit], [0*unit, -links[2]]])
    offset = np.r_[-links[0]@boundary, np.zeros(4), boundary]
    interior = np.linalg.lstsq(difference, -offset, rcond=None)[0]
    residual = difference@interior+offset
    precision = spring*difference.T@difference
    np.testing.assert_allclose(np.linalg.eigvalsh(precision),
                               spring*np.repeat([1., 3.], 4), atol=2e-14)
    value = spring*(residual@residual)/2
    expected = spring*np.linalg.norm(boundary-holonomy@boundary)**2/6
    np.testing.assert_allclose(value, expected, atol=1e-14)
    return value


def hinge_deficit(u, radius_squared):
    return 2*np.pi-3*np.arccos((u-radius_squared/2)/(radius_squared+u))


def response(a, b, dual=True):
    planes = (JA, JB) if dual else (JB, JA)
    def energy(u, boundary):
        return (loop_energy_squared_lengths(hinge_deficit(u, b), planes[0], boundary)
                + loop_energy_squared_lengths(hinge_deficit(u, a), planes[1], boundary))
    step = 3e-5*min(a, b)
    reference_axes = np.eye(4)[[0, 2]]
    return np.array([-2*(energy(step, x)+energy(-step, x)-2*energy(0, x))/step**2
                     for x in reference_axes])


def doublet_response(a, b, angle, spring, penalty):
    """Minimize the positive doublet and a full three-link loop in a rotating plane."""
    turn = np.array([[-.5, -np.sqrt(3)/2], [np.sqrt(3)/2, -.5]])
    unit = np.eye(2)
    zero = np.zeros((2, 2))
    left = a*unit - b*turn
    right = a*unit + b*turn
    holonomy = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
    # Variables are the two planar arms of the doublet, then the two loop sites.
    arm = np.c_[zero, unit/np.sqrt(3)]
    constraints = np.block([
        [np.sqrt(penalty)*np.kron(left, unit), np.zeros((4, 4))],
        [-np.sqrt(spring)*arm, np.sqrt(spring)*unit, zero],
        [np.zeros((2, 4)), -np.sqrt(spring)*unit, np.sqrt(spring)*unit],
        [np.sqrt(spring)*arm, zero, -np.sqrt(spring)*holonomy],
    ])
    external = np.r_[np.sqrt(penalty)*np.kron(right[:, 0], [1., 0.]), np.zeros(6)]
    solution = np.linalg.lstsq(constraints, external, rcond=None)[0]
    assert np.linalg.eigvalsh(constraints.T@constraints)[0] > 0
    residual = constraints@solution-external
    measured = residual@residual/2
    d = a*a+a*b+b*b
    gain = a*b/d
    cost = spring*2*np.sin(angle/2)**2/3
    predicted = gain**2*cost/(1+2*cost/(3*penalty*d))
    np.testing.assert_allclose(measured, predicted, rtol=2e-11, atol=1e-15)
    return measured


def check():
    for a, b in ((1., 1.), (1., 2.), (3., .8), (.7, 3.)):
        dual, ordinary = response(a, b), response(a, b, False)
        target = -81*np.array([a*a, b*b])/(a*a+a*b+b*b)**2
        factor = target/dual
        np.testing.assert_allclose(dual, -18/np.array([b*b, a*a]), rtol=3e-8)
        np.testing.assert_allclose(ordinary, dual[::-1], rtol=3e-8)
        np.testing.assert_allclose(factor, 4.5*(a*b/(a*a+a*b+b*b))**2, rtol=3e-8)
        print(f"a,b={a},{b}: measured dual {dual[0]/dual[1]:.8f}, "
              f"ordinary {ordinary[0]/ordinary[1]:.8f}, Regge {target[0]/target[1]:.8f}, "
              f"required common gain {factor[0]:.8f}")
        for penalty in (.5, 2.):
            doublet_response(a, b, .37, 4.5, penalty)
            step = 2e-4*min(a, b)
            curvatures = []
            for radius in (b, a):
                shifts = [doublet_response(a, b, hinge_deficit(j*step, radius), 4.5, penalty)
                          for j in (-1, 0, 1)]
                curvatures.append(-2*(shifts[0]-2*shifts[1]+shifts[2])/step**2)
            np.testing.assert_allclose(curvatures, target, rtol=6e-7)
        print(f"  doublet phase derivatives {curvatures[0]:.8f}, {curvatures[1]:.8f}")
    # In an oriented orthonormal basis *J01=J23, *J12=J03 and *J02=−J13.
    bracket = lambda x, y: x@y-y@x
    np.testing.assert_array_equal(bracket(JA, generator(1,2)), generator(0,2))
    mismatch = bracket(JB, generator(0,3)) + generator(1,3)
    assert np.linalg.norm(mismatch) > 1.
    print(f"Dualized Lie-bracket mismatch, Frobenius norm {np.linalg.norm(mismatch):.8f}")


if __name__ == "__main__":
    check()
