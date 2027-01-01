"""All-spin corner counts, an exact singlet evolution, and entropy ensembles."""

from itertools import combinations_with_replacement

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.linalg import eigh_tridiagonal
from scipy.special import gammaln


def casimir_constants():
    iv = mp.iv
    iv.dps = 45
    def bound(gamma):
        gamma = iv.mpf(gamma)
        last = 100
        partial = sum((n+1)*iv.exp(-iv.pi*gamma*iv.sqrt(n*(n+2)))
                      for n in range(1, last+1))
        q = iv.exp(-iv.pi*gamma)
        tail = q**(last+1)*((last+2)/(1-q)+q/(1-q)**2)
        return partial, partial+tail
    assert bound("0.274066858232829995")[0] > 1
    assert bound("0.274066858232829997")[1] < 1
    gamma = .274066858232829996
    labels = np.arange(1, 120)
    area = np.pi*gamma*np.sqrt(labels*(labels+2))
    prob = (labels+1)*np.exp(-area)
    mu, b = prob@area, prob@(labels*(labels+2))/6
    coefficient = np.sqrt(mu)/(2*np.sqrt(np.pi)*b**1.5)
    print(f"root enclosed in interval of width 2e-18; fixed-window coefficients "
          f"{1/mu:.9f} (all), {coefficient:.9f} (singlet)")
    # Independent positive-real-axis check of the singular term of the
    # tilted area transform. Angular quadrature resolves its shrinking peak.
    from scipy.integrate import quad
    def difference(t):
        def integrand(theta):
            # Evaluate 1-character near zero without subtracting two nearly
            # equal values, using its exact sum over magnetic weights.
            if theta < .01:
                magnet = np.arange(-labels[-1], labels[-1]+1)
                # The base angular loss for spin n is 2 sum_m sin²(m theta/2).
                weights = 2*np.sin(magnet*theta/2)**2
                losses = np.where(abs(magnet)[None,:] <= labels[:,None],
                                  ((magnet[None,:]-labels[:,None])%2 == 0)*weights, 0).sum(axis=1)
                norm_chi = 1-losses/(labels+1)
                den = np.exp(-area)@losses
            else:
                norm_chi = np.sin((labels+1)*theta)/((labels+1)*np.sin(theta))
                den = 1-prob@norm_chi
            diff = (prob*(-np.expm1(-t*area)))@norm_chi
            return 2/np.pi*np.sin(theta)**2*diff/(den*(den+diff))
        points = [np.sqrt(t), .01]
        return quad(integrand, 0, np.pi, points=points, epsabs=1e-12)[0]
    ratio = difference(1e-7)/np.sqrt(1e-7)
    np.testing.assert_allclose(ratio, np.sqrt(mu)/b**1.5, rtol=.002)
    return area


def admits_singlet(labels):
    spins = {0}
    for n in labels:
        spins = {j for old in spins for j in range(abs(old-n), old+n+1, 2)}
    return 0 in spins


def test_interior(area):
    s0 = 2*area[0]
    second = 2*area[1]
    spectrum = []
    for count in range(1, int(second/area[0])+1):
        for labels in combinations_with_replacement(range(1, 8), count):
            s = sum(area[n-1] for n in labels)
            if s <= second+1e-12 and admits_singlet(labels):
                spectrum.append((s, labels))
    assert sorted(spectrum) == [(s0, (1, 1)), (second, (2, 2))]
    assert s0 < 1.25*s0 < 1.5*s0 < second
    initial = 60.
    mean = initial/s0
    n = np.arange(110)
    coherent = np.exp(-mean/2+n*np.log(mean)/2-gammaln(n+1)/2)*(1j**n)
    positive = coherent.copy()
    positive[0] = 0
    positive /= np.linalg.norm(positive)
    def empty_probability(wall):
        hops = np.sqrt(n[1:]/s0)
        if wall:
            hops[0] = 0
        energies, vec = eigh_tridiagonal(np.zeros(len(n)), hops)
        final = vec @ (np.exp(-1j*energies*np.sqrt(initial))*(vec.T@positive))
        return abs(final[0])**2
    hit, stay_out = empty_probability(False), empty_probability(True)
    np.testing.assert_allclose(hit, -np.expm1(-mean), rtol=0, atol=8e-14)
    assert stay_out < 1e-26
    print(f"first singlet areas {s0:.9f}, {second:.9f}; empty probability at "
          f"t=sqrt(60): {hit:.12f} (pair shift), {stay_out:.2g} (wall)")
    cutoff = 110
    k = np.arange(cutoff)
    diagonal = np.full(cutoff+1, np.sqrt(cutoff/s0))
    energies, vec = eigh_tridiagonal(diagonal, np.sqrt((k+1)*(1-k/cutoff)/s0))
    assert energies[0] > -1e-12
    turn = np.sqrt(cutoff*s0)*np.arcsin(np.sqrt(initial/(cutoff*s0)))
    state = vec@(np.exp(1j*turn*energies)*vec[0])
    np.testing.assert_allclose(abs(state)**2 @ (s0*np.arange(cutoff+1)), initial)
    state[0] = 0
    state /= np.linalg.norm(state)
    final = vec@(np.exp(-1j*turn*energies)*(vec.T@state))
    np.testing.assert_allclose(abs(final[0])**2, 1-(1-initial/(cutoff*s0))**cutoff,
                               atol=3e-14, rtol=0)


def entropy_ensemble():
    b, c, lam, mass, delta = sp.symbols("b c lam mass delta", positive=True)
    i0 = c*b**2
    corr = sp.log(b)/b**2
    beta = mass/(2*c)
    # Any first-order change of saddle cancels out of the fixed-mass entropy.
    fixed_mass = b*mass-i0-lam*corr
    change = sp.diff(fixed_mass.subs(b, beta+lam*delta), lam).subs(lam, 0)
    assert sp.simplify(change+corr.subs(b, beta)) == 0
    assert sp.simplify(b*sp.diff(corr,b)-corr-(1-3*sp.log(b))/b**2) == 0
    sigma = sp.Rational(209, 480)
    assert 2*sp.pi*sigma == 209*sp.pi/240
    print("fixed-mass and fixed-temperature log multipliers: -1 and -3")


if __name__ == "__main__":
    test_interior(casimir_constants())
    entropy_ensemble()
