"""Measure a planar metric with the particle-hole thresholds of a filled Dirac lattice."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import minimize_scalar
from scipy.special import xlogy

from tensor_weyl_ball_modular import PAULI
from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


ALPHA = np.array([np.kron(PAULI[0], s) for s in PAULI])
BETA = np.kron(PAULI[2], np.eye(2))
FRAME = np.array([[1.18, .26, -.30], [.22, .96, .18], [-.09, .18, 1.32]])


def measure_metric():
    """Minimize actual band energies without giving the metric to the decoder."""
    a, mass = .21, .74
    metric = np.linalg.inv(FRAME.T @ FRAME)
    estimates = np.zeros((3, 3))
    counts = np.zeros((3, 3))
    strengths = []
    for normal in range(3):
        tangent = [i for i in range(3) if i != normal]
        hopping = np.einsum("i,ist->st", FRAME[:, normal], ALPHA)
        def edge(k):
            v = FRAME[:, tangent] @ k
            def matrix(p):
                vector = v + np.sin(p)/a*FRAME[:, normal]
                return np.einsum("i,ist->st", vector, ALPHA) + mass*BETA
            def energy(p):
                return np.linalg.eigvalsh(matrix(p))[-1]
            minimum = minimize_scalar(energy, bounds=(-np.pi/2, np.pi/2), method="bounded",
                                      options={"xatol": 2e-13})
            _, spin = np.linalg.eigh(matrix(minimum.x))
            element = spin[:, 2:].conj().T @ (hopping*np.cos(minimum.x)) @ spin[:, :2]
            strengths.append(np.linalg.norm(element)**2)
            return minimum.fun**2 - mass**2
        radius = .67
        xx, yy, xy = [edge(radius*np.array(d))/radius**2 for d in ((1, 0),(0, 1),(1, 1))]
        block = np.linalg.inv([[xx,(xy-xx-yy)/2],[(xy-xx-yy)/2,yy]])
        indices = np.ix_(tangent, tangent)
        estimates[indices] += block
        counts[indices] += 1
        np.testing.assert_allclose(block, metric[indices], atol=2e-12)
    estimate = estimates / counts
    print(f"Threshold reconstruction: maximum metric error {np.max(abs(estimate-metric)):.2g}, "
          f"least squared interband current {min(strengths):.6f}")
    assert min(strengths) > .4


def channel_count():
    """Integrate the actual allowed p_z length at each p_y over the four valleys."""
    Q = 1.23
    normal = FRAME[:, 0]
    transverse = FRAME[:, 1:]
    projected = transverse - np.outer(normal, normal @ transverse)/(normal @ normal)
    S = projected.T @ projected
    metric = np.linalg.inv(FRAME.T @ FRAME)
    predicted = Q**2*np.sqrt(np.linalg.det(metric[1:, 1:]))/np.pi
    second = Q**2*np.trace(np.linalg.inv(S))/8
    nodes, weights = leggauss(96)
    phi = nodes*np.pi/2
    limit_y = Q/np.sqrt(S[0, 0]-S[0, 1]**2/S[1, 1])
    ky = limit_y*np.sin(phi)
    mid = -S[0, 1]*ky/S[1, 1]
    width = Q*np.cos(phi)/np.sqrt(S[1, 1])
    errors = []
    for a in (.24, .12, .06, .03, .015):
        pz_length = np.arcsin(a*(mid+width))-np.arcsin(a*(mid-width))
        jac_y = a*limit_y*np.cos(phi)/np.sqrt(1-(a*ky)**2)
        measured = 4*np.sum(weights*np.pi/2*jac_y*pz_length)/(2*np.pi*a)**2
        relative = measured/predicted-1
        errors.append(abs(relative/a**2-second))
        print(f"a={a:g}, face count {measured:.9f}, relative area error {relative:.7g}")
    assert errors[-1] < .00015 and all(before/after>3.8 for before, after in zip(errors, errors[1:]))


def hinge_area():
    """Integrate the staggered constraint row with a piecewise affine lapse."""
    L, a = 14, .137
    rng = np.random.default_rng(21)
    h = rng.normal(size=(L, 6))
    # These are the plane means of the six labeled coframe components.
    clock = a*np.minimum(np.arange(L), L-np.arange(L))/2
    transformed = np.fft.fft(h, axis=0)
    evaluate = symbol_functions(stencil_symbols()[0])
    curvature = []
    for j in range(L):
        _, b, _, _ = evaluate(np.array([2*np.pi*j/L, 0., 0.]))
        curvature.append((b @ transformed[j]).item())
    summed = a*np.dot(clock, np.fft.ifft(curvature).real)/a**2
    def patch_area(u, row):
        yz = row[4]/np.sqrt(2)
        return np.sqrt(np.linalg.det(np.eye(2)+u*np.array([[row[1], yz],[yz,row[2]]])))
    def difference(u):
        return patch_area(u, h[0])-patch_area(u, h[L//2])
    step = 1e-5
    twice_area_variation = (difference(step)-difference(-step))/step
    np.testing.assert_allclose(summed, twice_area_variation, atol=5e-10)
    print(f"Signed hinge per coordinate area {summed:.9f}, twice area variation {twice_area_variation:.9f}")


def entropy_check():
    """Finite entanglement spectra at a site-labeled cut of a periodic normal chain."""
    side, widths = 40, (20, 40)
    k = 2*np.pi*np.arange(side)/side
    indices = (np.arange(side//2)[:, None]-np.arange(side//2)) % side
    def slab_entropy(mu):
        inv = 1/np.sqrt(mu**2+np.sin(k)**2)
        sym = (np.eye(2)-mu*inv[:, None, None]*PAULI[2]
               -(np.sin(k)*inv)[:, None, None]*PAULI[0])/2
        blocks = np.fft.ifft(sym, axis=0)[indices]
        cov = blocks.transpose(0, 2, 1, 3).reshape(side, side)
        s = np.clip(np.linalg.eigvalsh(cov), 0., 1.)
        # Two identical chains per transverse momentum and two interfaces.
        return float(np.sum(-xlogy(s, s)-xlogy(1-s, 1-s)))
    for width in widths:
        py, pz = np.meshgrid((np.arange(width)+.5)*2*np.pi/width,
                             (np.arange(width)+.5)*2*np.pi/width, indexing="ij")
        energies = []
        for a in (.32, .16, .08):
            values = []
            for scale in (1., 1.4):
                mu = np.sqrt((.6*a/scale)**2+.93**2*np.sin(py)**2+1.17**2*np.sin(pz)**2)
                unique, count = np.unique(np.round(mu, 13), return_counts=True)
                values.append(sum(n*slab_entropy(m) for m,n in zip(unique,count))/width**2)
            energies.append(abs(values[1]-values[0]))
        print(f"Coordinate-cut entropy, {width}² transverse modes, dilation differences "
              +", ".join(f"{d:.6g}" for d in energies))
        assert 0 < energies[-1] < energies[0]/6


if __name__ == "__main__":
    measure_metric()
    channel_count()
    hinge_area()
    entropy_check()
