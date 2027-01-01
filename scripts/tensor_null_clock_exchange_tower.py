"""Check the positive focusing and commutator in a tower of true exchange dimers."""

from math import factorial, gamma as gamma_function, pi, sqrt

import numpy as np
from scipy.special import spherical_jn

from tensor_null_clock_exchange_corner import spin_operators


def reference_cell():
    axes = spin_operators(.5)
    spins = [[np.kron(np.kron(np.eye(2**p), axis), np.eye(2**(3-p)))
              for axis in axes] for p in range(4)]
    triplet = [sum(spins[p][i] @ spins[p+1][i] for i in range(3))+.75*np.eye(16)
               for p in (0, 2)]
    h = sum(triplet)/2
    e = np.array([[.3, .4, .2], [.4, -.8, -.1], [.2, -.1, .5]])
    e /= np.linalg.norm(e)
    x = 4*sum(e[i,j]*(spins[0][i] @ spins[2][j]) for i in range(3) for j in range(3))
    singlet = np.array([0., 1., -1., 0.])/sqrt(2)
    vacuum = np.kron(singlet, singlet)
    u = x @ vacuum
    w = x @ u-vacuum
    d = 1j*(h @ x-x @ h)
    np.testing.assert_allclose([np.linalg.norm(u), np.linalg.norm(w), abs(vacuum @ w)],
                               [1, 1, 0], atol=1e-14)
    for vector in [u,w]:
        np.testing.assert_allclose(h @ vector, vector, atol=1e-14)
    np.testing.assert_allclose(d @ d @ vacuum, vacuum, atol=1e-14)
    vals, basis = np.linalg.eigh(h)
    vals = np.rint(2*vals)/2
    return vals, basis.conj().T @ x @ basis, basis.conj().T @ vacuum, basis.conj().T @ w


def compact_fourier(frequency, start=.2, stop=1.7, power=6):
    """Fourier transform ∫w(t)exp(iwt)dt of [1−((t−center)/half)^2]^power."""
    half, center = (stop-start)/2, (stop+start)/2
    argument = np.asarray(frequency, dtype=float)
    z = abs(argument)*half
    shape = np.empty_like(z)
    zero = z == 0
    shape[zero] = sqrt(pi)*factorial(power)/gamma_function(power+1.5)
    nz = z[~zero]
    shape[~zero] = 2**(power+1)*factorial(power)*spherical_jn(power,nz)/nz**power
    return half*np.exp(1j*center*argument)*shape


def physical_dephasing(cell, count, strength):
    vals, local_x, blank, local_w = cell
    labels = np.arange(1,count+1)
    size = 16**count
    energy = np.zeros(size)
    x = np.zeros((size,size), dtype=complex)
    vacuum = np.array([1.])
    for i,n in enumerate(labels):
        left, right = np.eye(16**i), np.eye(16**(count-i-1))
        energy += n*np.repeat(np.tile(vals, len(left)), len(right))
        x += sqrt(strength/n)*np.kron(np.kron(left, local_x), right)
        vacuum = np.kron(vacuum, blank)
    gaps = energy[:,None]-energy[None,:]
    d = 1j*gaps*x
    square = d @ d
    period = 4*pi
    b = period*(gaps == 0)*square
    # The sampled Fourier average is exact for this finite frequency set.
    weight = np.mean(np.exp(1j*gaps[None,:,:]*(period*np.arange(32)/32)[:,None,None]), axis=0)
    np.testing.assert_allclose(b, period*weight*square, atol=3e-13)
    np.testing.assert_allclose(gaps*b, 0, atol=1e-14)
    np.testing.assert_allclose(b @ vacuum, period*strength*sum(labels)*vacuum, atol=2e-13)
    for threshold in (0., .5, 1.):
        floor = period*strength*sum(labels[labels > 2*threshold])
        positive = b - np.diag(floor*(energy<=threshold))
        assert np.linalg.eigvalsh(positive)[0] > -2e-12
    start, stop = .19, .92
    xt, xs = np.exp(1j*gaps*stop)*x, np.exp(1j*gaps*start)*x
    impulse = xt @ (xs @ vacuum)-xs @ (xt @ vacuum)
    tau = stop-start
    reference = -2j*strength*sum(np.sin(labels*tau)/labels)*vacuum
    for i,n in enumerate(labels):
        w = np.array([1.])
        for j in range(count):
            w = np.kron(w, local_w if i==j else blank)
        reference += strength*(np.exp(1j*n*start)-np.exp(1j*n*stop))*w/n
    np.testing.assert_allclose(impulse, reference, atol=5e-14)
    filtered = compact_fourier(gaps)*square
    frequencies = labels.astype(float)
    mean, variance = tower_moments(frequencies, strength)
    np.testing.assert_allclose(vacuum.conj() @ filtered @ vacuum, mean, atol=1e-13)
    np.testing.assert_allclose(np.linalg.norm(filtered @ vacuum-mean*vacuum)**2,
                               variance, atol=2e-13)
    assert np.min(np.linalg.eigvalsh(filtered)) >= -2e-13
    probe = (blank+local_x @ blank)/sqrt(2)
    test = probe
    for _ in range(count-1):
        test = np.kron(test,blank)
    by_tags = excited_residual(cell, probe, frequencies, strength)
    np.testing.assert_allclose(np.linalg.norm(filtered @ test-mean*test)**2,
                               by_tags, atol=2e-13)
    print(f"{count} cells, dim {size}: dephased vacuum eigenvalue {period*strength*sum(labels):.8f}")


def tower_moments(omega, strength, window=compact_fourier, first_label=1):
    weight = omega**2/np.arange(first_label,first_label+len(omega))
    mean = strength*window(0).real*sum(weight)
    # Tags can only occupy two distinct cells. Local d_n^2 is the identity
    # on its vacuum, so no missing one-cell or same-site term occurs.
    variance = 0.
    for m in range(1,len(omega)):
        variance += weight[m]*np.sum(weight[:m]*abs(window(omega[m]+omega[:m]))**2)
    return mean, 4*strength**2*variance


def excited_residual(cell, probe, omega, strength):
    """Squared norm after centering at the vacuum mean. Cell one contains probe."""
    vals, local_x, _, _ = cell
    gaps = omega[0]*(vals[:,None]-vals[None,:])
    derivative = 1j*sqrt(strength)*gaps*local_x
    low_filter = compact_fourier(gaps)*(derivative @ derivative)
    low_mean = strength*omega[0]**2*compact_fourier(0).real
    no_high_tag = np.linalg.norm(low_filter @ probe-low_mean*probe)**2
    # Each high tag is orthogonal to the low subsystem and all other high tags.
    shifted = compact_fourier(omega[1:,None,None]+gaps[None,:,:])
    tagged = (shifted*derivative) @ probe
    weight = omega[1:]**2/np.arange(2,len(omega)+1)
    one_high_tag = 4*strength*np.dot(weight, np.sum(abs(tagged)**2, axis=1))
    _, two_high_tags = tower_moments(omega[1:], strength, first_label=2)
    return no_high_tag+one_high_tag+two_high_tags


def sine_limit(strength):
    n = np.arange(1,131073)
    for tau in (.04,.3,.92):
        mean = -2*strength*np.sum(np.sin(n*tau)/n)
        error_sq = 4*strength**2*np.sum((np.sin(n*tau/2)/n)**2)
        assert abs(mean+strength*(pi-tau)) < 3*strength/(len(n)*np.sin(tau/2))
        np.testing.assert_allclose(error_sq, strength**2*(pi*tau-tau**2/2), atol=4/len(n))
    print(f"At τ={tau}, Im vacuum commutator {mean:.8f}, squared noncentral part {error_sq:.8f}")


def nonresonant(cell, strength):
    grid, weights = np.polynomial.legendre.leggauss(64)
    sample = np.array([0., .34, 5.73, 11.25])
    integrated = np.exp(1j*np.outer(sample, .95+.75*grid)) @ (.75*weights*(1-grid**2)**6)
    np.testing.assert_allclose(integrated, compact_fourier(sample), atol=3e-14)
    results = []
    _, local_x, blank, _ = cell
    probe = (blank+local_x @ blank)/sqrt(2)
    for size in (8, 32, 128, 512):
        n = np.arange(1,size+1)
        omega = n+.17*np.sin(n)
        mean, variance = tower_moments(omega,strength)
        excited = excited_residual(cell, probe, omega, strength)
        results.append((mean, variance, excited))
        print(f"Aperiodic {size:>3} cells: window mean {mean:.8f}, variance {variance:.8f}, "
              f"excited squared residual {excited:.8f}")
    assert all(b[0]>a[0] for a,b in zip(results,results[1:]))
    assert abs(results[-1][1]-results[-2][1]) < 2e-7
    assert abs(results[-1][2]-results[-2][2]) < 2e-7


if __name__ == "__main__":
    gamma = .7
    site = reference_cell()
    for count in (1,2):
        physical_dephasing(site, count, gamma)
    sine_limit(gamma)
    nonresonant(site,gamma)
