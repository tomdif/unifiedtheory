"""Disjoint spatial measurements of the third-order clock commutator."""

import numpy as np
from scipy.special import hankel2


def windows(modes, points):
    z = 2*np.pi*np.arange(points)/points
    distance = np.minimum(z, 2*np.pi-z)
    inside = distance < 0.7
    bump = np.zeros(points)
    bump[inside] = np.exp(-1/(1-(distance[inside]/0.7)**2))
    bump /= bump.mean()
    spectrum = np.fft.rfft(bump)/points
    n = np.arange(1, modes+1)
    return n, 2*(-1.0)**n*np.abs(spectrum[n])**2


def test(modes, points):
    n, weights = windows(modes, points)
    ref = np.sqrt(n*n+1.0)
    r = np.sqrt(1+4/n**2)
    omega = 4*n*r/(3*r+1)
    difference = -12*(3*r*r+8*r+1)/((r+1)**2*(3*r+1)**2)
    third = -weights @ difference
    assert -0.217 < third < -0.215
    scaled = []
    errors = []
    for dt in (0.24, 0.12, 0.06):
        reference = weights @ (n*n*np.sin(ref*dt)/ref)
        assert abs(reference) < 5e-10
        measured = weights @ (n*n*(np.sin(omega*dt)/omega-np.sin(ref*dt)/ref))
        scaled.append(6*measured/dt**3)
        errors.append(abs(scaled[-1]-third))
        # An independent full Hankel readout at T=1 on the selected schedule.
        initial = np.sqrt(np.pi)*hankel2(0, n)/2
        advanced = np.sqrt(np.pi*(1+dt))*hankel2(0, n*(1+dt))/2
        commutator = -2*np.imag(advanced*initial.conj())
        assert abs(weights @ (n*n*commutator)) < 5e-10
    assert errors[2] < 0.26*errors[1] < 0.26**2*errors[0]
    return third, scaled


if __name__ == "__main__":
    fine, scaled = test(1024, 16384)
    coarse, _ = test(512, 8192)
    assert abs(fine-coarse) < 1e-11
    print(f"disjoint-window coefficient {fine:.10f}")
    print("6 times response / dt^3 at dt=.24,.12,.06:", *(f"{v:.10f}" for v in scaled))
