"""Inverse-length neighbor transport measured by native hopping currents."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog
from scipy.sparse.csgraph import shortest_path
from scipy.spatial.distance import cdist


def check_current_transport():
    points = np.array([[0, 0], [.35, 0], [.16, .22], [.71, .09],
                       [-.07, -.29], [.46, -.32], [.85, -.19], [.12, -.61]])
    length = cdist(points, points)
    edge = (length > 0) & (length < .54)
    weights = np.divide(1, length, out=np.zeros_like(length), where=edge)
    geom = shortest_path(np.where(edge, length, 0), directed=False)
    lap = np.diag(weights.sum(axis=1)) - weights

    def read(x):
        state = 1j * edge[x].astype(complex)
        state[x] = 1
        state /= np.linalg.norm(state)
        rate = 2 * np.real(state.conj() * (-1j * (lap @ state)))
        assert np.allclose(rate[x], -sum(rate[edge[x]]))
        measured = rate[edge[x]] / sum(rate[edge[x]])
        assert np.allclose(measured, weights[x, edge[x]] / weights[x].sum())
        return measured

    x, y = 0, 1
    source, target = read(x), read(y)
    cost = geom[np.ix_(edge[x], edge[y])]
    m, n = cost.shape
    constraints = np.vstack((np.kron(np.eye(m), np.ones(n)),
                             np.kron(np.ones(m), np.eye(n))))
    rhs = np.r_[source, target]
    primal = linprog(cost.ravel(), A_eq=constraints, b_eq=rhs, method="highs")
    dual = linprog(-rhs, A_ub=constraints.T, b_ub=cost.ravel(),
                   bounds=(None, None), method="highs")
    assert primal.success and dual.success and abs(primal.fun + dual.fun) < 1.e-9
    for phase in (.1, .8):
        current = weights[x, y] * np.sin(phase)
        assert np.isclose(current, -weights[x, y]*np.sin(-phase))
    print(f"Inverse-length current law and primal/dual transport: "
          f"kappa={1-primal.fun/length[x,y]:.9f}, gap={primal.fun+dual.fun:.2g}")


def spherical_ricci(radius, epsilon, sign):
    """Exact optimal reflection transport, integrated over a radial 3-ball."""
    roots, weights = leggauss(48)
    rho = epsilon * (roots + 1) / 2
    delta = .8 * epsilon
    sin, cos, asin = (np.sin, np.cos, np.arcsin) if sign > 0 else (
        np.sinh, np.cosh, np.arcsinh)
    t = delta / (2 * radius)
    # Ambient normal coordinate, evaluated on the source's exponential ball.
    normal = (sin(t) * cos(rho/radius)[:, None]
              + cos(t) * sin(rho/radius)[:, None] * roots[None, :])
    signed_distance = radius * asin(normal)
    radial = weights * sin(rho/radius)**2 / rho
    transport = np.dot(radial, signed_distance @ weights) / radial.sum()
    return 12 * (1 - transport/delta) / epsilon**2


def check_ricci_and_force():
    radius = 1.37
    for sign in (1, -1):
        exact = sign * 2 / radius**2
        epsilons = [.4, .2, .1, .05]
        values = [spherical_ricci(radius, e, sign) for e in epsilons]
        errors = np.abs(np.array(values) - exact)
        assert np.all(errors[1:] < .27 * errors[:-1])
        print(f"Constant sectional curvature {sign/radius**2:+.6f}: "
              f"Ricci {values[0]:+.8f} -> {values[-1]:+.8f}, exact {exact:+.8f}")

    epsilon = .05
    def integral(r):
        scalar = 3 * spherical_ricci(r, epsilon, 1)
        return 2 * np.pi**2 * r**3 * scalar

    tau = .015
    force = (integral(radius+tau)-integral(radius-tau))/(2*tau)
    assert abs(force/(12*np.pi**2) - 1) < .0002
    print(f"Round S^3 integrated metric response {force:.6f}, exact {12*np.pi**2:.6f}")


def check_invisible_metric():
    b = .43

    def connection(z):
        metric = np.eye(3, dtype=np.result_type(z, float))
        metric[0, 1] = metric[1, 0] = b * np.sin(z)
        derivative = np.zeros((3, 3, 3), dtype=metric.dtype)
        derivative[2, 0, 1] = derivative[2, 1, 0] = b * np.cos(z)
        inverse = np.linalg.inv(metric)
        gamma = np.einsum("kl,ijl->kij", inverse,
                          derivative + derivative.transpose(1, 0, 2)
                          - derivative.transpose(1, 2, 0)) / 2
        assert np.all(gamma.diagonal(axis1=1, axis2=2) == 0)
        return inverse, gamma

    def scalar(z):
        inverse, gamma = connection(z)
        dg = np.zeros((3, 3, 3, 3))
        dg[2] = connection(z+1.e-18j)[1].imag / 1.e-18
        ric = (np.einsum("kkij->ij", dg) - np.einsum("jkik->ij", dg)
               + np.einsum("kkl,lij->ij", gamma, gamma)
               - np.einsum("kjl,lik->ij", gamma, gamma))
        return np.sum(inverse * ric)

    z = np.arange(96) * (2 * np.pi / 96)
    vol = np.sqrt(1-(b*np.sin(z))**2)
    integrated = (2*np.pi)**3 * np.mean(vol*[scalar(t) for t in z])
    predicted = -(2*np.pi)**3/2 * np.mean((b*np.cos(z))**2/vol)
    assert np.isclose(scalar(0), 1.5*b**2)
    assert np.isclose(integrated, predicted) and integrated < 0
    print(f"Identical axial bond lengths, curved torus: R(0)={scalar(0):.6f}, "
          f"integrated R={integrated:.6f}, flat reference 0")


def metric_triangle(b):
    return .4*(1+.1*b*b), .52*(1+.13*b), .67*(1+.05*b)


def triangle_transport(b):
    a01, a12, a02 = metric_triangle(b)
    source1 = a02/(a01+a02)
    target0 = a12/(a01+a12)
    return target0*a01 + (source1-target0)*a12


def pinned_dual(b, spacing, gap):
    a01, a12, a02 = metric_triangle(b)
    levels = spacing*np.arange(-int(1/spacing), int(1/spacing)+1)
    u1, u2 = np.ix_(levels, levels)

    def lowest(leaf_to_hub_weight_ratio, v0, v1):
        ratio = leaf_to_hub_weight_ratio
        a, d = gap*ratio+v0, gap+v1
        return (a+d-np.hypot(a-d, 2*gap*np.sqrt(ratio)))/2

    penalty = (np.maximum(abs(u1)-a01, 0) + np.maximum(abs(u1-u2)-a12, 0)
               + np.maximum(abs(u2)-a02, 0))
    sources = lowest(a01/a02, -u1, -u2) + lowest(a01/a12, 0, u2)
    return np.min(penalty + sources)


def cubic_weights(s):
    k = np.floor(s).astype(int)
    t = s-k
    return (k + np.arange(-1, 3),
            np.array([(1-t)**3, 4-6*t*t+3*t**3, 1+3*t+3*t*t-3*t**3, t**3])/6,
            np.array([-3*(1-t)**2, -12*t+9*t*t, 3+6*t-9*t*t, 3*t*t])/6)


def check_dual_force():
    b = .36
    target = -triangle_transport(b)
    defects = []
    for spacing, gap in ((.05, 8), (.01, 60), (.0025, 800)):
        value = pinned_dual(b, spacing, gap)
        defects.append(abs(value-target))
        assert target-2/(gap-2) <= value <= target+4*spacing
    assert defects[-1] < .0004
    target_derivative = -triangle_transport(b+1e-20j).imag/1e-20
    delta = .16
    slots, weights, slopes = cubic_weights(b/delta)
    energies = np.array([pinned_dual(delta*j, .001, 2000) for j in slots])
    force = np.dot(slopes, energies)/delta
    assert min(weights) >= 0 and abs(sum(slopes)) < 1e-14
    assert abs(force-target_derivative) < .001
    print(f"Autonomous height and source ground energy: error {defects[0]:.4g}"
          f" -> {defects[-1]:.4g}; signed bank slope {force:.7f}, "
          f"exact {target_derivative:.7f}")


if __name__ == "__main__":
    check_current_transport()
    check_ricci_and_force()
    check_invisible_metric()
    check_dual_force()
