"""Static separated-plane response of the filled cubic Weyl sea, in lattice units."""

from math import pi

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad


def transformed_rule(nodes, weights, distance, half_angle):
    angle = half_angle * nodes
    return np.tan(angle)/distance, weights*half_angle/(distance*np.cos(angle)**2)


def plane_forces(distance, order, pairs):
    """Energy and centered normal force between two adjacent-layer averages."""
    nodes, weights = leggauss(order)
    u_nodes, u_weights = transformed_rule(nodes, weights, distance, pi/2)
    k, k_weights = transformed_rule(nodes, weights, distance, np.arctan(distance*pi/2))
    px, py = np.sin(k[:, None]), np.sin(k[None, :])
    cx, cy = np.cos(k[:, None]), np.cos(k[None, :])
    area_weights = k_weights[:, None]*k_weights[None, :]
    spatial_sq = px*px + py*py
    results = np.zeros((len(pairs), 2))
    for u, w in zip(u_nodes, u_weights):
        a_sq = u*u+spatial_sq
        t = np.arcsinh(np.sqrt(a_sq))
        transfer = 4*w*area_weights*np.exp(-2*distance*t)/((2*pi)**3*(1+a_sq))
        centered_derivative = .5*np.sinh(4*t)
        for index, (left, right) in enumerate(pairs):
            # n=0 selects a mass at rest; |n|=1 selects a tangent null beam.
            l = left[0]*cx*px + left[1]*cy*py
            r = right[0]*cx*px + right[1]*cy*py
            dot = left[0]*right[0]*cx*cx + left[1]*right[1]*cy*cy
            real_product = l*r-u*u
            even = -2*(real_product*(spatial_sq-u*u-a_sq*dot+2*l*r)
                       - 2*u*u*(l+r)**2)/a_sq
            odd = -2*real_product*(1-dot)
            central, adjacent = (even, odd) if distance % 2 == 0 else (odd, even)
            kernel = .5*(central + np.cosh(2*t)*adjacent)*transfer
            results[index, 0] += np.sum(kernel)
            results[index, 1] += np.sum(centered_derivative*kernel)
    return results


def check_resolvents():
    """Direct Brillouin-zone inverse vs. the even/odd transfer calculation."""
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1, -1])
    eye = np.eye(2)
    u, kx, ky = .39, .25, -.47
    px, py = np.sin([kx, ky])
    a_sq = u*u+px*px+py*py
    t = np.arcsinh(np.sqrt(a_sq))
    kz = 2*pi*np.arange(512)/512
    h = px*sx+py*sy+np.sin(kz)[:, None, None]*sz
    resolvents = np.linalg.inv(1j*u*eye-h)
    for n in (-5, -4, 3, 6):
        observed = np.mean(np.exp(1j*kz*n)[:, None, None]*resolvents, axis=0)
        numerator = (1j*u*eye+px*sx+py*sy)/np.sqrt(a_sq) if n % 2 == 0 else 1j*np.sign(n)*sz
        expected = -numerator*np.exp(-abs(n)*t)/np.sqrt(1+a_sq)
        np.testing.assert_allclose(observed, expected, atol=3e-14)
    # Check the real Pauli traces used in the quadrature without expanding them.
    a = np.array([.6, .8])*np.cos([kx, ky])
    b = np.array([-.8, .6])*np.cos([kx, ky])
    l, r = a @ [px, py], b @ [px, py]
    v = (1j*u-l)*(eye-a[0]*sx-a[1]*sy)
    w = (1j*u-r)*(eye-b[0]*sx-b[1]*sy)
    for n in (4, 5):
        gp, gm = [np.mean(np.exp(1j*kz*j)[:, None, None]*resolvents, axis=0) for j in (n, -n)]
        raw = -np.trace(v @ gp @ w @ gm).real
        if n % 2 == 0:
            predicted = -2*((l*r-u*u)*(px**2+py**2-u*u-a_sq*(a@b)+2*l*r)-2*u*u*(l+r)**2)/a_sq
        else:
            predicted = -2*(l*r-u*u)*(1-a@b)
        np.testing.assert_allclose(raw, predicted*np.exp(-2*n*t)/(1+a_sq), atol=1e-15)


def check_hamiltonian_response():
    """Filled-level second derivative on a finite ring vs. a frequency integral."""
    size, separation = 18, 5
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1, -1])
    kx, ky = .31, -.45
    kz = 2*pi*np.arange(size)/size
    spinor = np.sin(kx)*sx + np.sin(ky)*sy
    shift = np.roll(np.eye(size), 1, axis=1)
    h = np.kron(np.eye(size), spinor) + np.kron((shift-shift.T)/(2j), sz)
    eig, vec = np.linalg.eigh(h)
    momenta = np.array([np.sin(kx), np.sin(ky)])
    slopes = np.cos([kx, ky])
    angles = [np.array([.6, .8]), np.array([-.8, .6])]
    matrices, scalars, transitions = [], [], []
    for z, direction in zip([0, separation], angles):
        current = direction*slopes
        scalar = current @ momenta
        a = np.eye(2) - current[0]*sx - current[1]*sy
        pick = np.zeros(size)
        pick[z] = 1.
        port = np.kron(np.diag(pick), a)
        vertex = (port @ h+h @ port)/2-scalar*port
        transitions.append(vec[:, eig < 0].conj().T @ vertex @ vec[:, eig > 0])
        matrices.append(a)
        scalars.append(scalar)
    spectral = 2*np.sum((transitions[0]*transitions[1].conj()).real
                        /(eig[eig > 0][None, :]-eig[eig < 0][:, None]))

    def bubble(u):
        denominator = u*u + np.dot(momenta, momenta) + np.sin(kz)**2
        numerator = 1j*u*np.eye(2) + spinor + np.sin(kz)[:, None, None]*sz
        g = -numerator/denominator[:, None, None]
        gp, gm = [np.mean(g*np.exp(1j*kz*d)[:, None, None], axis=0)
                  for d in (separation, -separation)]
        # gp has row at +d. The cyclic trace starts at the first plane.
        trace = np.trace(matrices[0] @ gm @ matrices[1] @ gp)
        return -((1j*u-scalars[0])*(1j*u-scalars[1])*trace).real/(2*pi)

    integrated = quad(bubble, -np.inf, np.inf, epsabs=1e-13)[0]
    np.testing.assert_allclose(spectral, integrated, atol=3e-12)
    print(f"Finite filled-level response {spectral:.10g}, Euclidean integral {integrated:.10g}")


def main():
    check_resolvents()
    check_hamiltonian_response()
    rest, x, y, opposite = (0, 0), (1, 0), (0, 1), (-1, 0)
    pairs = [(rest, rest), (rest, x), (x, x), (x, (.6, .8)), (x, y), (x, opposite)]
    target = np.array([2/3, 1., 0., .16, 1., 4.])
    scale = 3/pi**2  # eight two-component cones, one identical vertex calibration
    for n in [12, 24, 48, 96, 192]:
        measurements = plane_forces(n, 64, pairs)
        forces = measurements[:, 1]*n**6/scale
        print(f"r={n:2}  r^6 F / (3/pi²): {np.array2string(forces, precision=6)}")
    refined = plane_forces(n, 88, pairs)
    np.testing.assert_allclose(measurements[:, 1]*n**6, refined[:, 1]*n**6, atol=2e-6)
    np.testing.assert_allclose(forces, target, atol=.015)
    np.testing.assert_allclose(refined[:, 0]*n**5/(scale/5), target, atol=.015)


if __name__ == "__main__":
    main()
