"""Pinned H² chain: integrate horocycles, check forests, and measure ground covariances."""

from itertools import combinations

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.special import kve, roots_laguerre, spence

from tensor_hyperbolic_endpoint_stiffness import one_site
from tensor_quantum_hyperbolic_shears import radial_ground


def finite_graph_integral():
    # Three bonds, two mobile H² sites, both endpoints fixed at the origin.
    # The Busemann integration is restricted to the same [-4,4] in both
    # computations. Every horocycle coordinate runs over the entire real line.
    s, ds = leggauss(42)
    s, ds = 4*s, 4*ds
    angles, weights = leggauss(84)
    q = np.tan(np.pi*angles/2)
    dq = weights * (np.pi/2) * (1+q**2)
    couplings = np.array([1.1, .8, 1.4])
    direct = np.zeros(4)
    marginal = np.zeros(4)
    for i, first in enumerate(s):
        for j, second in enumerate(s):
            h1, h2 = np.exp(first), np.exp(second)
            # Original hyperboloid distance from null embedding coordinates
            # X+=exp(s), X-=exp(-s)+exp(s) q², X1=exp(s) q.
            left_minus = 1/h1 + h1*q*q
            right_minus = 1/h2 + h2*q*q
            left_distance = (h1+left_minus)/2
            right_distance = (h2+right_minus)/2
            middle_distance = ((h1*right_minus[None, :] + left_minus[:, None]*h2)/2
                               - h1*h2*q[:, None]*q[None, :])
            action = (couplings[0]*(left_distance[:, None]-1)
                      + couplings[1]*(middle_distance-1) + couplings[2]*(right_distance[None, :]-1))
            original = dq @ np.exp(-action) @ dq
            base = np.cosh([first, second-first, second]) - 1
            a, b, c = couplings * [h1, h1*h2, h2]
            determinant = a*b + a*c + b*c
            reduced = 2*np.pi*np.exp(-couplings @ base) / np.sqrt(determinant)
            observable = ds[i]*ds[j]*h1*h2 * np.array([1., first, first*second, second**2])
            direct += observable*original
            marginal += observable*reduced
    np.testing.assert_allclose(direct, marginal, rtol=2e-8, atol=1e-10)
    print(f"four-coordinate integral {direct[0]:.9f}, determinant marginal {marginal[0]:.9f}, "
          f"largest absolute raw-moment difference {max(abs(direct-marginal)):.2g}")


def forest_hessian():
    # Two open spatial pins at each of two time slices. There are four mobile
    # sites, an interior spacetime cycle, and inequivalent weighted forests.
    edges = [(-1,0,1.1), (0,1,.8), (1,-1,1.4), (-1,2,.7), (2,3,1.2), (3,-1,.9),
             (0,2,1.3), (1,3,.6)]
    count = 4
    incidence = np.zeros((len(edges), count))
    degrees = np.zeros_like(incidence)
    for row, (left, right, _) in enumerate(edges):
        for site, sign in ((left, -1), (right, 1)):
            if site >= 0:
                incidence[row, site] = sign
                degrees[row, site] = 1
    coupling = np.array([edge[2] for edge in edges])
    height = np.array([-.3, .27, .11, -.18])
    levels = coupling*np.exp(degrees @ height)
    forest_weight, forest_degrees = [], []
    for subset in combinations(range(len(edges)), count):
        rows = np.array(subset)
        if abs(np.linalg.det(incidence[rows])) < .5:
            continue
        forest_weight.append(np.prod(levels[rows]))
        forest_degrees.append(degrees[rows].sum(axis=0))
    weights = np.array(forest_weight)
    forest_degrees = np.array(forest_degrees)
    centered = forest_degrees - np.average(forest_degrees, weights=weights, axis=0)
    covariance = centered.T @ (weights[:, None]*centered) / weights.sum()

    def marginal_potential(s):
        conductances = coupling*np.exp(degrees @ s)
        matrix = incidence.T @ (conductances[:, None] * incidence)
        return coupling @ (np.cosh(incidence @ s) - 1) - s.sum() + np.linalg.slogdet(matrix)[1]/2

    laplacian = incidence.T @ (levels[:, None]*incidence)
    np.testing.assert_allclose(np.linalg.det(laplacian), weights.sum())
    bond_hessian = incidence.T @ ((coupling*np.cosh(incidence @ height))[:, None]*incidence)
    predicted = bond_hessian + covariance/2
    mesh = .0003
    directions = mesh*np.eye(count)
    numeric = np.empty_like(predicted)
    for i, v in enumerate(directions):
        for j, w in enumerate(directions):
            numeric[i,j] = (marginal_potential(height+v+w) - marginal_potential(height+v-w)
                            - marginal_potential(height-v+w) + marginal_potential(height-v-w))/(4*mesh**2)
    np.testing.assert_allclose(numeric, predicted, rtol=2e-6, atol=2e-7)
    covariance_spectrum = np.linalg.eigvalsh(covariance)
    assert covariance_spectrum.min() > 1e-3
    print(f"{len(weights)} rooted forests, degree-covariance eigenvalues "
          + ", ".join(f"{x:.5f}" for x in covariance_spectrum)
          + f", largest Hessian error {np.max(abs(numeric-predicted)):.2g}")

    # Optional boundary counterexample. Endpoint horocycle coordinates differ
    # by D, while both heights are zero. Test the Schur cost independently.
    def boundary_potential(z, horizontal_gap):
        a, b, c = np.exp(z), 1., np.exp(-z)
        local = np.array([[a+b,-b],[-b,b+c]])
        source = np.array([0., c*horizontal_gap])
        boundary_energy = (c*horizontal_gap**2 - source @ np.linalg.solve(local, source))/2
        return 2*np.cosh(z) + np.cosh(2*z) - 3 + np.linalg.slogdet(local)[1]/2 + boundary_energy

    for horizontal_gap in (0., 4., 9.):
        curvature = 2*(boundary_potential(mesh, horizontal_gap)-boundary_potential(0, horizontal_gap))/mesh**2
        np.testing.assert_allclose(curvature, 6+1/3-horizontal_gap**2/9, atol=2e-6)
        print(f"endpoint horocycle separation {horizontal_gap:g}, antisymmetric curvature {curvature:.7f}")


def one_mobile_ground(kinetic, coupling):
    # ||Busemann|| fluctuations in the actual radial continuum-time ground.
    # At radius cosh r=x the angle gives b=log(x+sqrt(x²-1)cos θ).
    tangent = np.sqrt(kinetic/(4*coupling))
    variances = []
    for cells in (3200, 6400, 12800):
        _, x, ground, _ = radial_ground(kinetic/2, 2*coupling, cells, 28)
        weights = ground**2/np.sum(ground**2)
        conditional_mean = np.log((x+1)/2)
        conditional_var = 2*spence(2/(x+1))  # 2 Li₂((x-1)/(x+1)).
        mean = weights @ conditional_mean
        variance = weights @ (conditional_var + (conditional_mean-mean)**2)
        variances.append(variance)
    assert abs(variances[-1]-variances[-2]) < 5e-6 and variance < tangent
    print(f"one-mobile-site ground Busemann mean {mean:.7f}, variance {variance:.7f}, "
          f"Gaussian bound {tangent:.7f}")


def two_mobile_ground(kinetic, coupling, cells, retained):
    energies, projection, embedding, _ = one_site(kinetic, coupling, cells, 3.2, retained)
    c, x, y = embedding
    projected = [projection.T @ (coord[:, None]*projection) for coord in embedding]
    onsite = np.add.outer(energies, energies) - coupling

    def hamiltonian(state):
        amplitude = state.reshape(retained, retained)
        result = onsite*amplitude
        for sign, coordinate in zip((1,-1,-1), projected):
            result += sign*coupling*coordinate @ amplitude @ coordinate.T
        return result.ravel()

    matrix = LinearOperator((retained**2, retained**2), matvec=hamiltonian, dtype=float)
    initial = np.zeros(retained**2)
    initial[0] = 1
    _, vector = eigsh(matrix, k=1, which='SA', v0=initial, tol=1e-11)
    weights = (projection @ vector[:, 0].reshape(retained, retained) @ projection.T)**2
    weights /= weights.sum()
    # b=log(X0+X2) in the original two-component position basis.
    busemann = np.log(c+y)
    mean = weights.sum(axis=1) @ busemann
    centered = busemann-mean
    variance = weights.sum(axis=1) @ centered**2
    covariance = centered @ weights @ centered
    eigenvalues = np.array([variance+covariance, variance-covariance])
    gaussian = np.sqrt(kinetic/(2*coupling))/np.sqrt([1.,3.])
    assert np.all(eigenvalues < gaussian)
    return eigenvalues, gaussian


def one_mobile_vacuum_overlap():
    """Compare full positive wavefunctions in the same coordinate measure."""
    angles = 2*np.pi*np.arange(192)/192
    previous = 0
    for inertia in (1, 4, 16, 64):
        kinetic, coupling = 1/(2*inertia), float(inertia)
        variance = np.sqrt(kinetic/(4*coupling))
        overlaps = []
        for cells in (2400, 4800):
            xmax = 1+48*variance
            _, radial, amplitude, _ = radial_ground(kinetic/2, 2*coupling, cells, xmax)
            total = 0.0
            for indices in np.array_split(np.arange(cells), 24):
                x = radial[indices, None]
                radius = np.sqrt(x*x-1)
                exp_p = x+radius*np.cos(angles)
                p = np.log(exp_p)
                q = radius*np.sin(angles)/exp_p
                # The factor exp(-P/2) converts the flat Gaussian amplitude
                # to the invariant measure of the radial ground.
                gaussian = np.exp(-(p*p+q*q)/(4*variance))/np.sqrt(exp_p)
                total += amplitude[indices] @ gaussian.mean(axis=1)
            overlaps.append(total*(xmax-1)/(cells*np.sqrt(variance)))
        assert abs(overlaps[-1]-overlaps[-2]) < 2e-5
        assert previous < overlaps[-1] < 1
        previous = overlaps[-1]
        print(f"inertia {inertia:2d}, full ground amplitude overlap with flat Gaussian {previous:.8f}")
    assert previous > 0.998


def one_bond_score_and_gaussian_limit():
    """Two directional Busemann readings in the classical one-root cone graph.

    Polar measure is exactly Exp(1) in E=c(cosh r-1), uniform in angle.
    The same variables generate the comparison Gaussian vector at all gains.
    This finite Euclidean-graph marginal is separate from the quantum ground
    checks above.
    """
    energy, radial_weights = roots_laguerre(96)
    energy = energy[:, None]
    angles = 2*np.pi*np.arange(256)/256
    unit = np.stack([np.cos(angles), np.sin(angles)], axis=-1)
    gaussian = np.sqrt(2*energy)[:, :, None] * unit
    frequency = np.array([.7, .9])
    limiting_characteristic = np.exp(-(frequency @ frequency)/2)

    def average(values):
        return radial_weights @ values.mean(axis=1)

    previous_joint_error = np.inf
    for gain in (2., 8., 32., 128., 512.):
        radial_excess = energy/gain
        score = np.sqrt(radial_excess*(2+radial_excess))[:, :, None] * unit
        reading = np.log1p(radial_excess[:, :, None] + score)
        first = reading[:, :, 0]
        mean = average(first)
        centered = first-mean
        first_score = score[:, :, 0]
        np.testing.assert_allclose(average(first_score*centered), 1/gain, rtol=2e-12)
        np.testing.assert_allclose(average(first_score**2), 1/gain+1/gain**2, rtol=2e-12)
        # Independent marginal from integrating the horocycle coordinate.
        tilt = .43
        np.testing.assert_allclose(average(np.exp(tilt*first)),
                                   kve(.5+tilt, gain)/kve(.5, gain), rtol=2e-12)
        score_error = average((first_score-centered)**2)
        variance = average(centered**2)
        np.testing.assert_allclose(score_error, variance-1/gain+1/gain**2, rtol=4e-11)
        # Conditional law S=sinh(P)-Z²/(2c), Z a standard normal independent
        # of P. The residual contains conditional variance 1/(2c²).
        conditional = np.sinh(first)-first
        np.testing.assert_allclose(score_error,
                                   .5/gain**2 + average((conditional-average(conditional))**2),
                                   rtol=1e-11)
        assert .5/gain**2 <= score_error <= min(1/gain**2, np.expm1(3/gain)/gain)
        scaled = np.sqrt(gain)*reading
        direct_coupling_error = average((scaled[:, :, 0]-np.sqrt(gain)*mean-gaussian[:, :, 0])**2)
        upper_rms = 1/np.sqrt(gain) + np.sqrt(3/8)/gain
        assert direct_coupling_error <= upper_rms**2
        joint = average(np.exp(1j*(scaled @ frequency)))
        joint_error = abs(joint-limiting_characteristic)
        assert joint_error < .64*previous_joint_error
        previous_joint_error = joint_error
        print(f"one-bond c={gain:g}, c Var(P)={gain*variance:.7f}, "
              f"c² score residual={gain**2*score_error:.7f}, "
              f"two-direction characteristic error={joint_error:.6f}")
    assert previous_joint_error < .02


if __name__ == "__main__":
    finite_graph_integral()
    forest_hessian()
    one_bond_score_and_gaussian_limit()
    one_mobile_vacuum_overlap()
    A, J = .5, 1.2
    one_mobile_ground(A, J)
    previous, _ = two_mobile_ground(A, J, 19, 20)
    measured, comparison = two_mobile_ground(A, J, 25, 32)
    assert np.max(abs(previous-measured)) < .012
    print("two-mobile-site ground variances (in-phase, opposite) "
          + ", ".join(f"{v:.7f}" for v in measured)
          + "; Gaussian bounds " + ", ".join(f"{v:.7f}" for v in comparison))
