"""First off-band matrix element of the compact curvature Hessian on a flat ring."""

import numpy as np

from tensor_packet_rotation_force import EPS, quat, read


def flat_covariances(n, hbar=1.):
    a = 2 * np.pi / n
    theta = 2 * np.pi * np.arange(n) / n
    sine = np.abs(np.sin(theta / 2))
    eta = a**5 * (.75 - a*a / 2)
    spectrum = 2 * hbar * sine**3 / np.sqrt(1 + eta * (2*sine/a)**2)
    return np.array([np.mean(spectrum * np.cos(m*theta)) for m in (0, 1, 2)])


def norms(c, sigma):
    zero, one, two = c**2
    factors = [4*(zero-one), 3*zero-4*one+two, zero-two, 2*(zero-one)]
    return (11/8) * sigma * np.sqrt(factors)


def check_wave_norms():
    hbar, gain = 1., 1.2
    sigma = np.sqrt(hbar / (2*gain))
    limiting = 8*hbar/np.pi * np.array([1/3, -1/5, 1/35])
    target = norms(limiting, sigma)
    for n in (31, 127, 511):
        finite = norms(flat_covariances(n, hbar), sigma)
        print(f"n={n}, projected norm / sqrt(n), outgoing / shared + / shared - / "
              f"independent = {finite}")
    np.testing.assert_allclose(finite, target, rtol=4e-6)
    print("Continuum limits", target)


def native_level_jet(spacing, probe, strain, normals, sigma, *, polarization="plus", slot=(0, 1)):
    # The same Gaussian oscillator coordinates are used through the coframe
    # variation, including all correlations of outgoing links at a common site.
    # A coherent shift in the physical x=(r_1)_2 direction implements the exact
    # first-Hermite projection by Gaussian integration by parts.
    shift_step = .002

    def shift_derivative(strain_scale):
        s = strain_scale * strain
        ex, ey = np.exp(s), np.exp(-s)
        e = np.stack([np.diag(x) for x in np.stack((ex, ey, np.ones_like(s)), axis=1)])
        if polarization == "cross":
            e[:, 0, 0] = e[:, 1, 1] = np.cosh(s)
            e[:, 0, 1] = e[:, 1, 0] = np.sinh(s)
        mass = np.einsum('ijk,abc,nkc->niajb', EPS, EPS, e).reshape(-1, 9, 9)
        eig, vec = np.linalg.eigh(mass)
        width = np.einsum('nik,nk,njk->nij', vec, sigma/np.sqrt(np.abs(eig)), vec)
        fluct = np.einsum('bnj,nij->bni', normals, width).reshape(-1, len(s), 3, 3)
        source = np.einsum('ik,nkb->nib', EPS[:, 2], e-np.roll(e,1,axis=0))
        mean = -np.linalg.solve(mass, source.reshape(-1, 9, 1)).reshape(-1, 3, 3)
        controls = spacing * fluct + mean[None, ...]
        direction = (width[:, :, 3*slot[0]+slot[1]]/sigma).reshape(-1, 3, 3)

        def measured(rate):
            shifted = controls + spacing * rate * (probe[:, None, None]*direction)[None,...]
            links = quat(shifted, 1.)
            holonomies = [links, links, links, np.roll(links, -1, axis=1)]
            return spacing * np.sum(read(e, 1., spacing, holonomies), axis=1)

        return (measured(shift_step) - measured(-shift_step)) / (2*shift_step)

    center = shift_derivative(0.)
    def quadratic(step):
        return (shift_derivative(step) + shift_derivative(-step) - 2*center) / (2*step**2)
    return (4*quadratic(.002) - quadratic(.004)) / 3


def check_true_levels():
    generator = np.random.default_rng(92109)
    n = 7
    # A repeating non-smooth probe verifies the local stencil without taking a
    # continuum smooth-field limit. Actual increasing-volume wave norms above
    # separately sum the whole quantum band.
    strain = generator.normal(size=n)
    p = np.roll(strain, -1) + np.roll(strain, 1) - 2*strain
    probe = np.roll(p**2, 1) - p**2
    probe /= np.linalg.norm(probe)
    expected = -11/8 * np.dot(np.roll(probe, -1) - probe, p**2)
    sample = generator.normal(size=(128, n, 9))
    paired = np.concatenate((sample, -sample))
    sigma = np.sqrt(1 / 2.4)
    for a in (.24, .12, .06, .03):
        values = native_level_jet(a, probe, strain, paired, sigma)
        means = (values[:len(sample)] + values[len(sample):])/2
        unaveraged = native_level_jet(a, probe, strain, np.zeros((1, n, 9)), sigma)[0]
        relative = abs(np.mean(means)/expected - 1)
        print(f"a={a:.3f}, actual levels first-Hermite shear-Hessian "
              f"{np.mean(means):.6f} +/- {np.std(means, ddof=1)/np.sqrt(len(means)):.6f}, "
              f"zero fluctuation {unaveraged:.6f}, exact leading {expected:.6f}")
    assert relative < .003


def check_uniform_fast_contact():
    n = 13
    sigma = np.sqrt(1/2.4)
    probe = np.ones(n)
    sample = np.random.default_rng(9091).normal(size=(64, n, 9))
    paired = np.concatenate((sample, -sample))
    for mode in (2, 5):
        strain = np.cos(2*np.pi*mode*np.arange(n)/n)
        d = strain - np.roll(strain, 1)
        p = np.roll(strain, -1) + np.roll(strain, 1) - 2*strain
        for polarization, expected in (("plus", np.sum(d*d)/2), ("cross", np.sum(p*p)/8)):
            values = native_level_jet(.03, probe, strain, paired, sigma,
                                      polarization=polarization, slot=(0, 2))
            means = (values[:len(sample)] + values[len(sample):])/2
            zero = native_level_jet(.03, probe, strain, np.zeros((1, n, 9)), sigma,
                                    polarization=polarization, slot=(0, 2))[0]
            print(f"Uniform longitudinal fast read, {polarization} polarization, k={mode}, "
                  f"full regression {means.mean():.7f}, zero spread {zero:.7f}, "
                  f"analytic {expected:.7f}")
            np.testing.assert_allclose(zero, expected, atol=2e-6)
            np.testing.assert_allclose(means.mean(), expected, rtol=.012)
    print("One-fast / zero-wave limiting matrix element / sqrt(n)", sigma*5/(6*np.pi))


def check_other_forces_and_mirror():
    n = 11
    sigma = np.sqrt(1/2.4)
    wave = np.cos(2*np.pi*3*np.arange(n)/n)
    d = wave - np.roll(wave, 1)
    noise = np.zeros((1, n, 9))
    for slot, sign in (((2, 0), -1.), ((2,1), 1.)):
        value = native_level_jet(.04, np.ones(n), wave, noise, sigma, polarization="cross", slot=slot)[0]
        target = sign*np.dot(d,np.roll(d,-1))/2
        np.testing.assert_allclose(value, target, atol=2e-6)
        print(f"Third-link contact {slot}, native {value:.7f}, analytic {target:.7f}")

    wave = np.random.default_rng(14381).normal(size=n)
    d = wave - np.roll(wave, 1)
    product = d*(np.roll(d,-1)-np.roll(d,1))
    probe = product/np.linalg.norm(product)
    order = (-np.arange(n)) % n
    reflected_probe = -np.roll(probe,-1)[order]
    target = probe @ product / 8
    value = (native_level_jet(.04, probe, wave, noise, sigma, polarization="cross", slot=(0,2))[0]
             + native_level_jet(.04, reflected_probe, wave[order], noise, sigma,
                                polarization="cross", slot=(0,2))[0])/2
    print(f"Shifted conjugated mirror, two cross waves, native {value:.7f}, analytic {target:.7f}")
    np.testing.assert_allclose(value, target, atol=3e-5)


if __name__ == '__main__':
    check_wave_norms()
    check_true_levels()
    check_uniform_fast_contact()
    check_other_forces_and_mirror()
