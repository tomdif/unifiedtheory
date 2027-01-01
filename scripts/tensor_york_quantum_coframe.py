"""Crossed normal clocks on material scalar rods and independent shape registers.

The finite-mode affine Heisenberg matrices below are exact for Weyl-ordered
quadratic Hamiltonians. The spatial torus and its normal clock metric are fixed.
"""

from itertools import product

import numpy as np
from scipy.sparse import bmat, coo_matrix, csr_matrix, diags

from tensor_york_spin2_anchor import polarization_frame


class ScalarClocks:
    def __init__(self, cutoff, spring=(1.,1.,1.)):
        self.spring = np.asarray(spring)
        self.k = np.array(list(product(range(-cutoff, cutoff+1), repeat=3)))
        self.index = {tuple(k): i for i, k in enumerate(self.k)}
        self.gradient = [diags(1j * self.k[:, i]) for i in range(3)]

    def normal(self, profile):
        # H_N = integral N [p²+|w+grad u|²]/2. The last 3 columns act on
        # fixed winding w. For an ordinary scalar shape component choose w=0.
        n = len(self.k)
        target, source, weights = [], [], []
        winding = np.zeros((n, 3), dtype=complex)
        for q, coefficient in profile.items():
            dq = np.asarray(q)
            r = self.index.get(q)
            if r is not None:
                winding[r] += 1j * coefficient * dq * self.spring
            for i, k in enumerate(self.k):
                j = self.index.get(tuple(k+dq))
                if j is not None:
                    target.append(j)
                    source.append(i)
                    weights.append(coefficient)
        a = coo_matrix((weights, (target, source)), shape=(n, n)).tocsr()
        b = sum((weight * (d.conj().T @ a @ d)
                 for weight, d in zip(self.spring, self.gradient)), start=0*a)
        blank = csr_matrix((3, 3))
        return bmat([[None, a, None], [-b, None, csr_matrix(winding)],
                     [None, None, blank]], format="csr")

    def fourier_clock(self, q):
        # Four strictly positive readouts 1 ± η cos and 1 ± η sin.
        # The complex Fourier test is obtained by bilinearity across real experiments.
        eta = .6
        zero, plus, minus = (0, 0, 0), tuple(q), tuple(-q)
        experiments = []
        for phase in (1, -1j):
            for sign in (1, -1):
                coefficient = sign*eta*phase/2
                experiments.append(self.normal({zero: 1, plus: coefficient,
                                                minus: coefficient.conjugate()}))
        reconstructed = (experiments[0]-experiments[1]
                         + 1j*(experiments[2]-experiments[3]))/(2*eta)
        discrepancy = reconstructed - self.normal({plus: 1.})
        assert max(abs(discrepancy.data), default=0.) < 2e-13
        return reconstructed


def positive_metric_signal(j_mean, h, noise_scale, fluctuations):
    # At a single time all rod gradients and shape coordinates commute.
    # Rod flavors have covariance delta_AB C_ij and are independent of shape.
    root = noise_scale * np.array([[.6, 0, 0], [.2, .7, 0], [-.1, .3, .4]])
    rod_noise, shape_noise = fluctuations
    rods = j_mean + root @ rod_noise
    results = []
    for sign in (1, -1):
        material = np.eye(3) + (sign*h + shape_noise)/2
        tetrads = rods[:, None] @ material[None, :]
        metrics = tetrads @ tetrads.swapaxes(-2, -1)
        assert np.linalg.eigvalsh(metrics).min() > -2e-13
        results.append(metrics.mean(axis=(0, 1)))
    measured = (results[0]-results[1])/2
    contraction = root @ root.T * np.trace(h)
    assert np.max(abs(measured - j_mean @ h @ j_mean.T - contraction)) < 1e-13
    return measured


def centered_fluctuations():
    # The 2d points ±sqrt(d) e_i with uniform weights integrate all first and
    # second Gaussian moments. The metric is quadratic in each independent group.
    eye9 = np.eye(9).reshape(9, 3, 3)
    rod = 3*np.concatenate((eye9, -eye9))
    shapes = []
    for i in range(3):
        for j in range(i, 3):
            h = np.zeros((3, 3))
            h[i, j] = h[j, i] = .4
            shapes.append(h)
    shape = np.sqrt(6)*np.concatenate((shapes, -np.asarray(shapes)))
    return rod, shape


def coframe_test(clocks, k, alpha, beta, crossed=False):
    n = len(clocks.k)
    q, d = alpha+beta, beta-alpha
    f = k+q
    a, b = clocks.fourier_clock(alpha), clocks.fourier_clock(beta)
    loop = a @ b - b @ a
    i, j, iq = (clocks.index[tuple(v)] for v in (k, f, q))

    # Exact normal loop on shape and on all three material rod clocks.
    spatial = -d @ k
    shape = loop[:n, i].toarray().ravel()
    target_shape = np.zeros(n)
    target_shape[j] = spatial
    assert np.max(abs(shape-target_shape)) < 2e-12
    target_momentum = np.zeros(n)
    target_momentum[j] = -d @ f  # div(xi p), with xi=i d exp(i q.x)
    momenta = loop[n:2*n, n+i].toarray().ravel()
    assert np.max(abs(momenta-target_momentum)) < 2e-12
    rods = loop[:n, 2*n:].toarray()
    wanted_rods = np.zeros((n, 3), dtype=complex)
    wanted_rods[iq] = 1j*d
    assert np.max(abs(rods-wanted_rods)) < 2e-12
    assert abs(loop[0:2*n, 2*n:]).count_nonzero() > 0
    coframe = 1j*np.outer(q, rods[iq])
    assert np.max(abs(coframe+np.outer(q, d))) < 2e-12

    # Material mean values are grad X_L=grad X_R=I and G=I+h(k).
    # Distinct scalar registers make their product expectation factorize
    # exactly on coherent product states, for any finite component variance.
    # Extract the sideband at f. The uniform metric background contributes at q.
    polar = polarization_frame(k).reshape(2, 3, 3)
    evolved, direct = [], []
    for h in polar:
        # The derivation of sym[(grad X_L) G (grad X_R)^t] acts on three factors.
        material = coframe @ h + shape[j]*h + h @ coframe.T
        evolved.append((material+material.T)/2)
        expected = spatial*h - np.outer(q, d @ h) - np.outer(h @ d, q)
        direct.append(expected)
    frame = polarization_frame(f)
    measured = frame @ np.asarray(evolved).reshape(2, 9).T
    lie = frame @ np.asarray(direct).reshape(2, 9).T
    assert np.max(abs(measured-lie)) < 2e-12
    circular = np.array([[1, 1], [1j, -1j]])/np.sqrt(2)
    flip = abs((circular.conj().T @ measured @ circular)[0, 1])
    rates = np.linalg.svd(measured, compute_uv=False)
    if crossed:
        assert spatial == 0
        assert np.allclose(rates, [2/3, 10/(9*np.sqrt(3))], atol=2e-12, rtol=0)
        assert abs(flip - (1/3-5/(9*np.sqrt(3)))) < 2e-12
        # Real quadrature at the origin. With zero orbital coefficient the mean
        # shape stays fixed to first order. Spatial covariance may also change.
        fluct = centered_fluctuations()
        step = .023
        derivative = []
        for h in polar:
            plus = positive_metric_signal(np.eye(3)+step*coframe.real, h, 1+step, fluct)
            minus = positive_metric_signal(np.eye(3)-step*coframe.real, h, 1-step, fluct)
            derivative.append((plus-minus)/(2*step))
        positive = frame @ np.asarray(derivative).reshape(2, 9).T
        assert np.max(abs(positive-lie)) < 2e-13
        recovered_flip = abs((circular.conj().T @ positive @ circular)[0, 1])
        print(f"positive metric by opposite coherent preparations, flip {recovered_flip:.10f}, "
              f"full matrix error {np.max(abs(positive-lie)):.2g}")
    else:
        assert spatial != 0 and flip > .001
    print(f"k {k}, lapses {alpha}, {beta}, orbital {spatial}, TT matrix\n{measured.real}\n"
          f"singular values {rates}, helicity flip {flip:.10f}, "
          f"full tensor Lie error {np.max(abs(measured-lie)):.2g}")


def anisotropic_shape():
    axes = np.eye(3, dtype=int)[:2]
    measured = []
    for spring in ((1.,1.,1.),(.5,2.,1.)):
        clocks = ScalarClocks(3, spring)
        i = clocks.index[(1,1,0)]
        charges = []
        for direction in axes:
            a, b = clocks.fourier_clock(direction), clocks.fourier_clock(-direction)
            cosine, sine = (a+b)/2, (a-b)/(2j)
            charges.append(((cosine @ sine - sine @ cosine)[i,i]/1j).real)
        np.testing.assert_allclose(charges, spring[:2], atol=1e-13)
        measured.append(np.array(charges))
    lab, calibrated = measured
    best_gain = 2/sum(calibrated)
    mismatch = max(abs(lab-best_gain*calibrated))
    assert abs(mismatch-.6)<1e-13
    print(f"anisotropic shape, lab charges {lab}, matched springs {calibrated}, "
          f"minimum common-lapse discrepancy {mismatch:.6f}")


if __name__ == "__main__":
    anisotropic_shape()
    clock = ScalarClocks(4)
    x, y, z = np.eye(3, dtype=int)
    coframe_test(clock, np.array([1, 1, 1]), x, y, crossed=True)
    coframe_test(clock, np.array([1, -1, 2]), x+z, y)
