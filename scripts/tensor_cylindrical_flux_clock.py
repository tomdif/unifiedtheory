"""Check a chiral flux interferometer against cylindrical optical geometry."""

from functools import lru_cache
from math import exp, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm


def finite_flux():
    rng = np.random.default_rng(538)
    n, spacing = 11, .27
    radius = (np.arange(n)+.5)*spacing
    face = (radius[:-1]+radius[1:])/2
    weight = radius*spacing
    spring = face/spacing
    q, v = rng.normal(size=(2, n))
    stretch = np.diff(q)
    bond = spring*stretch
    force = np.r_[bond, 0.]-np.r_[0., bond]
    potential_rate = bond*np.diff(v)
    for j in range(n-1):
        left_rate = (v[:j+1]@force[:j+1]
                     + potential_rate[:j].sum()+potential_rate[j]/2)
        mean_v = (v[j]+v[j+1])/2
        grad = stretch[j]/spacing
        fpos, fneg = sqrt(face[j]/2)*np.array([mean_v+grad, mean_v-grad])
        np.testing.assert_allclose(fpos*fpos-fneg*fneg, 2*left_rate, atol=3e-14)
    assert np.all(weight > 0)


def weyl_meter():
    n, gain, dt = 28, .61, .21
    ann = np.diag(np.sqrt(np.arange(1, n)), 1)
    x = (ann+ann.T)/sqrt(2)
    p = (ann-ann.T)/(1j*sqrt(2))
    def loop(f):
        side = gain*sqrt(dt)*f
        d1, d2 = expm(1j*side*p), expm(1j*side*x)
        return d1 @ d2 @ d1.conj().T @ d2.conj().T
    fpos, fneg = 1.18, -.47
    blank = np.eye(n)[:,0]
    actual = loop(fpos) @ loop(fneg).conj().T @ blank
    phase = gain**2*dt*(fpos**2-fneg**2)
    error = np.linalg.norm(actual - np.exp(1j*phase)*blank)
    assert error < 2e-13
    print(f"Finite-chain current and return of the Weyl meter, phase {phase:.9g}, error {error:.2g}")


GAIN = .62


def shear(t, r):
    speed = 1+1j*t
    z = speed**2+r*r
    return (GAIN*np.real(z**(-.5)), GAIN*np.real(-1j*speed*z**(-1.5)),
            GAIN*np.real(-r*z**(-1.5)))


@lru_cache(maxsize=4096)
def accumulated_phase(t, r):
    def flux(s):
        _, time_derivative, radial_derivative = shear(s,r)
        return 2*r*time_derivative*radial_derivative
    return quad(flux, -np.inf, t, epsabs=2e-13, epsrel=2e-13)[0]


def energy_inside(t, r):
    def density(radius):
        _, time_derivative, radial_derivative = shear(t, radius)
        return radius*(time_derivative**2+radial_derivative**2)
    return quad(density, 0, r, epsabs=2e-13, epsrel=2e-13)[0]


def clock_metric(position, clock_gain):
    t, r = position[:2]
    psi = shear(t,r)[0]
    gamma = clock_gain*accumulated_phase(t,r)
    base = exp(2*(gamma-psi))
    return np.diag([-base, base, exp(2*psi), r*r*exp(-2*psi)])


def numerical_ricci(position, gain):
    axes = np.eye(4)
    def derivative(fun, pos, step):
        return np.array([(fun(pos-2*step*d)-8*fun(pos-step*d)
                          +8*fun(pos+step*d)-fun(pos+2*step*d))/(12*step)
                         for d in axes])
    metric = lambda p: clock_metric(p, gain)
    def gamma(pos):
        dg = derivative(metric, pos, .001)
        return np.einsum("il,jlk->ijk", np.linalg.inv(metric(pos)),
                         dg+dg.transpose(2,1,0)-dg.transpose(1,0,2))/2
    con = gamma(position)
    dc = derivative(gamma, position, .0021)
    return (np.einsum("iijk->jk", dc)-np.einsum("kiji->jk", dc)
            + np.einsum("iil,ljk->jk", con, con)-np.einsum("ikl,lij->jk", con, con))


def check_collision():
    for t, r in ((-2.2, 2.3), (0, 1.2), (.6, 1.3), (2, .7)):
        np.testing.assert_allclose(accumulated_phase(t,r), energy_inside(t,r), atol=5e-13)
    r = 1.2
    peak = GAIN**2*r**4/(4*(1+r*r)**2)
    np.testing.assert_allclose(accumulated_phase(0, r), peak, atol=1e-13)
    point = np.array([.6, 1.3, 0., 0.])
    direct = np.max(np.abs(numerical_ricci(point, 1)))
    wrong = np.max(np.abs(numerical_ricci(point, 1.25)))
    assert direct < 8e-8 and wrong > .01
    print(f"At zero instantaneous flux the accumulated phase is {peak:.10f}.")
    print(f"Maximum metric Ricci component at overlap: one loop {direct:.3g}, "
          f"rescaled loop {wrong:.8g}")
    t0, t1, r0 = -.25, .82, .73
    path = lambda t: r0+t-t0
    def null_energy(t):
        _, time_derivative, radial_derivative = shear(t,path(t))
        return path(t)*(time_derivative+radial_derivative)**2
    delta_psi = shear(t1,path(t1))[0]-shear(t0,path(t0))[0]
    frequency_ratio = exp(delta_psi - quad(null_energy,t0,t1)[0])
    metric_ratio = sqrt(clock_metric([t0,path(t0)],1)[0,0]/clock_metric([t1,path(t1)],1)[0,0])
    np.testing.assert_allclose(frequency_ratio, metric_ratio, atol=2e-13)
    print(f"Outgoing radial light, detector frequency ratio {frequency_ratio:.9f}")


def boundary_transfer():
    area_per_energy, duration, mode_frequency = .43, 1.3, .89
    energies = mode_frequency*np.arange(9)
    mean_jumps = duration/area_per_energy
    probability = exp(-mean_jumps)
    transfer = np.full_like(energies, probability)
    for jumps in range(1, 45):
        probability *= mean_jumps/jumps
        transfer += probability*np.exp(-jumps*area_per_energy*energies)
    proper_energies = -np.log(transfer)/duration
    exact = -np.expm1(-area_per_energy*energies)/area_per_energy
    np.testing.assert_allclose(proper_energies, exact, atol=2e-14)
    gaps = np.diff(proper_energies)
    np.testing.assert_allclose(gaps[1:]/gaps[:-1], exp(-area_per_energy*mode_frequency))
    print(f"Positive boundary transfer: first two proper-time gaps "
          f"{gaps[0]:.8f}, {gaps[1]:.8f}; laboratory spacing {mode_frequency:.2f}")


if __name__ == "__main__":
    finite_flux()
    weyl_meter()
    check_collision()
    boundary_transfer()
