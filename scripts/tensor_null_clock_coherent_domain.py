"""Continuum second-moment leakage of the modewise, phase-sensitive null clock."""

import numpy as np

from tensor_null_clock_sharp_cut import A, LENGTH, find_frequencies, mode_values, quadrature


def off_diagonal_gram(k, end):
    """Exact ∫conj(f_n)f_1 for n>1, via the Dirichlet Lagrange identity."""
    x, f, _, _ = mode_values(k, end)
    x, f = x.ravel(), f.ravel()
    n, one = k[1:], k[0]
    return (one*f[1:].conj()*x[0] - n*x[1:].conj()*f[0]
            - 2j*one*n*x[1:].conj()*x[0])/(one-n)


def fixed_cut(k, fraction):
    end = A+fraction*LENGTH
    overlaps = off_diagonal_gram(k, end)
    u, weights = quadrature(end, k[12])
    _, f, _, _ = mode_values(k[:13], u)
    np.testing.assert_allclose((f[1:].conj()*weights) @ f[0], overlaps[:12], atol=2e-10)
    _, boundaries, _, _ = mode_values(k[:1], np.array([A,end]))
    g0, gw = boundaries[0]
    integral = (weights/(2*u)) @ f[0]
    # For n != 1 the one-particle output |1_n> has amplitude
    # F(1)^2 /4 times the displayed Gram entry. F(1)^2=2/3.
    leading = (abs(gw)**2 + abs(g0-integral)**2)/(144*np.pi)
    n = np.arange(2,len(k)+1)
    predicted_wave = (-1j/np.sqrt(4*np.pi*n)) * (
        np.exp(2j*np.pi*n*fraction)*gw - g0 + integral)
    assert np.max(abs((overlaps-predicted_wave)[-32:])*np.sqrt(n[-32:])) < .06
    increments = []
    for start in (32, 128, 512):
        band = (n>=start) & (n<2*start)
        increments.append(np.sum(abs(overlaps[band]/6)**2) / np.sum(1/n[band]))
    assert abs(increments[-1]/leading-1) < .025
    print(f"Cut {fraction:.2f}, coefficient of divergent second moment from one tag:",
          np.round(increments,7), "limit", round(leading,7))


if __name__ == "__main__":
    modes = find_frequencies(1024)
    for section in (.25, .5, .7):
        fixed_cut(modes, section)
