"""Flat three-dimensional cochains under a positive, spatially varying symplectic clock."""
import numpy as np
from scipy.linalg import eigvalsh, svdvals


def operators(n, mass, curvature=0.):
    sites = n**3
    x = 2*np.pi*np.indices((n, n, n))/n
    profile = .7*np.cos(x[0])+.2*np.sin(x[1]-x[2])+.24*np.sin(x[0]+x[1])
    exterior = np.zeros((8*sites, 8*sites))
    for axis in range(3):
        wedge = np.zeros((8, 8))
        for mask in range(8):
            if not mask & (1 << axis):
                parity = bin(mask & ((1 << axis)-1)).count("1")
                wedge[mask+(1 << axis), mask] = (-1)**parity
        factors = [np.eye(n) for _ in range(3)]
        factors[axis] = (np.roll(np.eye(n), -1, axis=0)-np.eye(n))*n/(2*np.pi)
        derivative = np.kron(np.kron(factors[0], factors[1]), factors[2])
        exterior += np.kron(wedge, derivative)
    degree = np.repeat([bin(mask).count("1") for mask in range(8)], sites)
    metric = np.exp((3-2*degree)*curvature*np.tile(profile.ravel(), 8))
    exterior *= np.sqrt(metric[:, None]/metric[None, :])
    grading = (-1.)**degree
    return exterior+exterior.T+mass*np.diag(grading), profile


def excess(h, profile, amplitude):
    lapse = 1+amplitude*np.tile(profile.ravel(), 8)
    assert lapse.min() > 0
    boson = h*lapse[None, :]
    fermion = np.sqrt(lapse[:, None]*lapse[None, :])*h
    singular_values = svdvals(boson)
    value = singular_values.sum()-abs(eigvalsh(fermion)).sum()
    bound = np.linalg.norm(boson-boson.T, 'fro')**2/(8*singular_values[0])
    return value, bound


def fourier_hessian(profile, mass):
    n = len(profile)
    k = np.indices(profile.shape)
    symbol = 4*np.sum(np.sin(np.pi*k/n)**2, axis=0)/(2*np.pi/n)**2
    frequency = np.sqrt(mass**2+symbol)
    weights = abs(np.fft.fftn(profile)/n**3)**2
    exact, gradient = 0., 0.
    for q in zip(*np.nonzero(weights > 1e-15)):
        translated = np.roll(frequency, tuple(-v for v in q), axis=(0, 1, 2))
        coefficient = 4*weights[q]*symbol[q]
        exact += coefficient*np.sum(1/(frequency+translated))
        gradient += coefficient*np.sum(.5/frequency)
    return exact, gradient


def scaled_coefficient(n, mass):
    # For q=(1,0,0) return a² times the Hessian per unit volume and lattice gradient².
    a = 2*np.pi/n
    term = 4*np.sin(np.pi*np.arange(n)/n)**2
    energy = np.sqrt((mass*a)**2+term[:, None, None]+term[None, :, None]+term[None, None, :])
    return 4*np.mean(1/(energy+np.roll(energy, -1, axis=0)))


def nonlinear_repair(h, profile, amplitude, direct_carriers=False):
    # Target +Tr_1 -3Tr_0 at this mass, requiring three complete mirrors.
    sites = profile.size
    degree = np.repeat([bin(mask).count("1") for mask in range(8)], sites)
    lapse = 1+amplitude*np.tile(profile.ravel(), 8)
    g = np.sqrt(lapse[:, None]*lapse[None, :])*h
    a = h*lapse[None, :]
    squared = a.T@a
    frequencies = np.array([np.sqrt(eigvalsh(squared[np.ix_(degree == p,
                                                           degree == p)])).sum()
                            for p in range(4)])
    signed = np.array([-3, 1, 0, 0])
    mirrors = 3
    original = (signed+mirrors)@frequencies-mirrors*np.abs(eigvalsh(g)).sum()
    if direct_carriers:
        # Directly diagonalize the two added physical systems, independently of the norm identity.
        zeros = np.zeros_like(a)
        bands = eigvalsh(np.block([[zeros, a], [a.T, zeros]]))
        positive = np.sqrt(eigvalsh(g@g))
        companion = positive.sum()+bands[bands < 0].sum()
    else:
        companion = np.abs(eigvalsh(g)).sum()-svdvals(a).sum()
    repaired = original+mirrors*companion
    np.testing.assert_allclose(repaired, signed@frequencies, atol=8e-12)
    return original, repaired, companion


def main():
    mass = .8
    h, profile = operators(3, mass)
    zero, _ = excess(h, profile, 0.)
    assert abs(zero) < 3e-12
    value, bound = excess(h, profile, .48)
    assert value >= bound > 0
    print(f"Finite-amplitude full ground energy {value:.8f}, commutator bound {bound:.8f}")
    step = .008
    actual = (excess(h, profile, step)[0]+excess(h, profile, -step)[0]-2*zero)/step**2
    expected, local = fourier_hessian(profile, mass)
    np.testing.assert_allclose(actual, expected, rtol=7e-5)
    assert local > expected
    print(f"Direct Hessian {actual:.8f}, exact Fourier sum {expected:.8f}, "
          f"local gradient estimate {local:.8f}")
    limits = [scaled_coefficient(n, mass) for n in (12, 24, 48, 96)]
    print("a² times single-mirror gradient Hessian:", ", ".join(f"{v:.7f}" for v in limits))
    assert limits[-1] > .7 and abs(limits[-1]-limits[-2]) < .005
    weights = np.array([-1, 3, -3, 1])
    mirrors = np.maximum(3*weights, -weights)
    assert mirrors.sum() == 16
    print("Minimum physical mirror pairs by mass:", mirrors.tolist())
    original, repaired, compensator = nonlinear_repair(h, profile, .48, True)
    assert original > 0 and abs(repaired) < 1e-11
    print(f"Full positive companion repair at finite lapse on flat q {repaired:+.3g}")
    curved, _ = operators(3, mass, curvature=.18)
    native, repaired, companion = nonlinear_repair(curved, profile, .48, True)
    assert abs(repaired) > .005 and companion < 0
    eps = .0005
    plus = np.array(nonlinear_repair(curved, profile, eps))
    minus = np.array(nonlinear_repair(curved, profile, -eps))
    slopes = (plus-minus)/(2*eps)
    assert abs(slopes[0]) > .01 and abs(slopes[0]-slopes[1]) < 2e-6
    levels, orbitals = np.linalg.eigh(curved)
    density = (orbitals**2)@abs(levels)
    signed = np.repeat([(-3, 1, 0, 0)[bin(mask).count("1")] for mask in range(8)],
                       profile.size)
    predicted = np.dot(density*signed, np.tile(profile.ravel(), 8))
    np.testing.assert_allclose(slopes[:2], predicted, atol=8e-7)
    print(f"Curved finite lapse: original={native:.8f}, repaired={repaired:.8f}, "
          f"single companion={companion:.8f}; first derivatives {slopes[:2]}, "
          f"local trace={predicted:.8f}")


if __name__ == "__main__":
    main()
