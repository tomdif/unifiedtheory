"""Test a live longitudinal Gowdy rod on a prescribed tilted area foliation.

Oscillator inertia comes from measured Gaussian moments. Coordinate Ricci
uses Christoffel symbols. A separate three-dimensional spectral calculation
measures a finite proper-time window of the filled-band curvature probe.
Orbit area is normalized out, while the marked circle has period 2 pi.
"""

from itertools import product
from math import comb, factorial
import os

if __name__ == "__main__":
    # The spectrum consists of many small independent dense matrices.
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
    os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

import numpy as np
from numpy.polynomial.hermite import hermgauss
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import jv

from tensor_york_gowdy_curvature import derivative, ricci_from_metric


def integrate(x):
    return 2*np.pi*np.mean(x)


def area(s, z):
    return .96 + .73*s + .17*np.sin(z+.3*s) + .055*np.cos(2*z-.7*s)


def area_velocity(s, z):
    return .73 + .051*np.cos(z+.3*s) + .0385*np.sin(2*z-.7*s)


def bessel_fields(t, z):
    amp, k = .68, 2
    j0, j1 = jv(0, k*t), jv(1, k*t)
    wave = amp*j0*np.cos(k*z)
    mean_lambda = .5*(amp*k*t)**2 * (j0*j0 + j1*j1 - j0*j1/(k*t))
    lam = mean_lambda - .5*amp**2*k*t*j0*j1*np.cos(2*k*z)
    return wave, lam


def configuration(s, z, on_shell):
    f = area(s,z)
    b = .17*np.cos(z+.3*s) - .11*np.sin(2*z-.7*s)
    if on_shell:
        wave, lam = bessel_fields(f,z)
        logh = -.25*np.log(f) + .5*np.log(1-b*b) + .25*lam
    else:
        wave = .46*np.cos(2*z-.4*s) + .14*np.sin(3*z+.7*s)
        logh = .23*np.sin(2*z+.62*s)+.1*np.cos(z-1.27*s) + .12*s
    q = np.zeros((len(z),3,3), dtype=f.dtype)
    q[:,0,0], q[:,1,1], q[:,2,2] = np.exp(2*logh), f*np.exp(wave), f*np.exp(-wave)
    return q, wave, logh


def time_diff(fn, s, step=2e-4):
    return (fn(s-2*step)-8*fn(s-step)+8*fn(s+step)-fn(s+2*step))/(12*step)


def inertia(q, velocity, gain):
    # Evaluate 2||d(sqrt(V) psi_q)||^2 - 2 gain (d sqrt(V))^2.
    # q is diagonal in the three coordinate axes for this polarized experiment.
    nodes, weights = hermgauss(3)
    ids = np.array(list(product(range(3),repeat=3))).T
    prob = weights[ids].prod(axis=0) / np.pi**1.5
    qd = np.diagonal(q,axis1=1,axis2=2)
    endom = np.diagonal(velocity,axis1=1,axis2=2) / qd
    volume = np.sqrt(qd.prod(axis=1))
    trace4 = .25*endom.sum(axis=1)
    score = trace4[:,None] - .5*endom @ (nodes[ids]**2)
    return volume*(2*(trace4[:,None]+score)**2 @ prob - 2*gain*trace4**2)


def graph(s, z, on_shell):
    q, wave, logh = configuration(s,z,on_shell)
    dq = time_diff(lambda u: configuration(u,z,on_shell)[0], s)
    dw = time_diff(lambda u: configuration(u,z,on_shell)[1], s)
    f, v = area(s,z), area_velocity(s,z)
    b = derivative(f)
    alpha = v/(1-b*b)
    return q, dq, wave, dw, logh, f, v, b, np.exp(logh)*alpha, -alpha*b


def lagrangian(data, lapse, shift, gain=3.):
    q, dq = data[:2]
    lie = shift[:,None,None]*derivative(q)
    lie[:,0,0] += 2*q[:,0,0]*derivative(shift)
    normal_velocity = (dq-lie)/lapse[:,None,None]
    kinetic = inertia(q,normal_velocity,gain)
    curvature = np.sqrt(np.linalg.det(q))*ricci_from_metric(q)
    return integrate(lapse*(kinetic+curvature))


def endpoint(s,z,on_shell):
    _, _, logh = configuration(s,z,on_shell)
    f = area(s,z)
    b = derivative(f)
    return integrate(-2*logh - .5*np.log(f) + 2*b*np.arctanh(b) + np.log1p(-b*b))


def check_action(z):
    start, stop = -.15, .61
    nodes, weights = leggauss(14)
    for on_shell in (False,True):
        difference, worst = 0., 0.
        for point, weight in zip(nodes, weights):
            s = (start+stop)/2 + point*(stop-start)/2
            data = graph(s,z,on_shell)
            _, _, wave, dw, _, f, v, b, lapse, shift = data
            alpha = v/(1-b*b)
            gradient = derivative(wave)
            reduced = integrate(.5*f*((dw-shift*gradient)**2/alpha-alpha*gradient**2))
            diff = lagrangian(data,lapse,shift) - reduced
            worst = max(worst, abs(diff-time_diff(lambda u: endpoint(u,z,on_shell), s)))
            difference += (stop-start)*weight*diff/2
        exact = endpoint(stop,z,on_shell)-endpoint(start,z,on_shell)
        print(f"{'Physical' if on_shell else 'Independent'} rod, endpoint {exact:.8f}, "
              f"integrated and differential errors {abs(difference-exact):.2e}, {worst:.2e}")
        assert max(abs(difference-exact),worst) < 3e-9


def variational_constraints(z):
    s = .23
    for on_shell in (False,True):
        data = graph(s,z,on_shell)
        _, _, wave, dw, logh, f, v, b, lapse, shift = data
        denom = 1-b*b
        alpha = v/denom
        grad = derivative(wave)
        mom = f*(dw-shift*grad)/alpha
        energy = mom**2/(2*f)+f*grad**2/2
        pf = -1/(2*f) - (energy-b*mom*grad+2*derivative(b))/denom
        # Momentum from measured geometry tangent, before either constraint.
        logh_t = time_diff(lambda u: configuration(u,z,on_shell)[2], s)
        measured_pf = -1/f-2*(logh_t-shift*derivative(logh)-derivative(shift))/alpha
        spatial = -2*derivative(logh) + b*pf + mom*grad
        ntest = .51*np.sin(z+.2)+.31*np.cos(2*z-.7)
        stest = .26*np.cos(z+.8)-.38*np.sin(2*z)
        step = 2e-6
        def variations(gain):
            dn = time_diff(lambda h: lagrangian(data,lapse+h*ntest,shift,gain),0.,step)
            ds = time_diff(lambda h: lagrangian(data,lapse,shift+h*stest,gain),0.,step)
            return np.array([dn,ds])
        variations_ok = variations(3.)
        if on_shell:
            wrong = variations(2.75)
            assert np.max(abs(spatial)) < 2e-11 and np.max(abs(measured_pf-pf)) < 1e-10
            assert np.max(abs(variations_ok)) < 2e-8 and np.min(abs(wrong)) > .006
            print(f"Exact tilted wave, momentum and canonical reconstruction residuals "
                  f"{max(abs(spatial)):.2e}, {max(abs(measured_pf-pf)):.2e}.")
            print("Fixed-metric lapse/shift variations, calibrated", variations_ok,
                  "mistuned", wrong)
        else:
            assert np.min(abs(variations_ok)) > .01
            print("Off-shell lapse/shift variations", variations_ok)


def finite_band_window(n, transverse_cutoff):
    # Period 2 pi in all three directions. Each transverse Fourier momentum
    # is an independent 1D half-density diffusion operator on the live rod.
    z = 2*np.pi*np.arange(n)/n
    data = graph(.23,z,False)
    q, lapse = data[0], data[-2]
    vol = np.sqrt(np.linalg.det(q))
    qi = np.linalg.inv(q)
    dz = derivative(np.eye(n))
    axial = (dz.T*(vol*qi[:,0,0])) @ dz / np.sqrt(np.outer(vol,vol))
    times = np.array([.055, .075, .1, .14, .19])
    traces = np.zeros(len(times))
    masses = np.array([6., 8., 10., 12.])
    differences = np.array([(-1)**j*comb(6,j) for j in range(7)])
    increments = .09*masses**2
    squared_masses = masses[:,None]**2 + increments[:,None]*np.arange(-3,4)
    occupation_traces = np.zeros(len(masses))
    expected = integrate(lapse*vol*ricci_from_metric(q))
    # Heat time and this finite wave-number ceiling specify the sampled window.
    for k in range(transverse_cutoff+1):
        for l in range(transverse_cutoff+1):
            block = axial + np.diag(k*k*qi[:,1,1]+l*l*qi[:,2,2])
            spectrum, vectors = eigh(block, driver="evd")
            local_weight = lapse @ (vectors*vectors)
            mult = (1 if k == 0 else 2)*(1 if l == 0 else 2)
            traces += mult * (np.exp(-np.outer(times,spectrum)) @ local_weight) / (2*np.pi)**2
            # Sixth difference of actual occupation susceptibilities. Its
            # rational product form avoids subtracting seven nearly equal
            # numbers. This genuine band observable falls as D^-8 in the UV.
            poles = squared_masses[:,:,None] + spectrum
            filtered = (factorial(6)*increments[:,None]**6*np.sum(1/poles,axis=1)
                        / np.prod(poles,axis=1))
            occupation_traces += mult*(filtered @ local_weight)/(2*np.pi)**2
            if (k,l) == (1,2):
                # Actual half-filled fast row kernel, weak occupation readout.
                # Its common normalized null frame determines (A^2+eps^2)^-1.
                a = 4**2*np.eye(n) + block
                eps = .43
                row = np.column_stack((a, eps*np.eye(n)))
                _, _, vh = np.linalg.svd(row,full_matrices=True)
                top = vh[n:,:n]
                direct = np.sum((top**2) @ lapse) / eps**2
                spectral = local_weight @ (1/((4**2+spectrum)**2+eps**2))
                assert abs(direct-spectral) < 1e-10
    inferred = 6*((4*np.pi*times)**1.5*traces-integrate(lapse*vol))/times
    # The integrand of the weighted resolvent is t exp(-m^2 t) times this heat
    # trace. No mass or curvature counterterm beyond flat volume was fitted.
    # Check a shrinking window and quantify the finite proper-time error.
    leading = np.polyfit(times[:3],inferred[:3],2)[-1]
    print(f"Grid {n}, transverse cutoff {transverse_cutoff}, heat-window readouts", inferred)
    print(f"Window extrapolation {leading:.7f}, independent integrated Ricci {expected:.7f}")
    assert abs(leading-expected) < .015*abs(expected)
    # Apply the same physical mass difference to its known flat baseline and
    # R/6 heat coefficient, to compare the four matched curvature readings.
    flat = (squared_masses**-.5 @ differences)*integrate(lapse*vol)/(8*np.pi)
    coefficient = (squared_masses**-1.5 @ differences)/(96*np.pi)
    resolved = (occupation_traces-flat)/coefficient
    print("Finite-mass band differences at", masses, "measured curvature", resolved)
    assert np.max(abs(resolved-expected)) < .13*abs(expected)
    assert abs(resolved[-1]-expected) < .03*abs(expected)
    return resolved


if __name__ == "__main__":
    grid = 2*np.pi*np.arange(96)/96
    check_action(grid)
    variational_constraints(grid)
    coarse = finite_band_window(73,32)
    fine = finite_band_window(91,42)
    print("Spatial-cutoff change in individual mass comparisons", fine-coarse)
    assert np.max(abs(fine-coarse)) < .007
