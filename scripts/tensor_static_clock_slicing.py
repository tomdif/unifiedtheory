"""Compare two choices of time by diagonalizing the lifted Hodge heat operators."""
import numpy as np
from scipy.integrate import quad


def multiplication(values, modes):
    coefficients = np.fft.fft(values)/len(values)
    return coefficients[(modes[:, None]-modes[None, :]) % len(values)]


def spectral_slice(time, wave, amplitude, cutoff=8, bloch_points=7,
                   radial_order=7, angles=8):
    """Heat traces per four-dimensional coordinate volume on the periodic cover."""
    modes = np.arange(-cutoff, cutoff+1)
    n = len(modes)
    phase = 2*np.pi*np.arange(256)/256
    u = amplitude*np.cos(phase)
    du = multiplication(-wave*amplitude*np.sin(phase), modes)
    warp = multiplication(np.exp(-u), modes)
    lapse_y = multiplication(np.exp(-2*u), modes)
    eye = np.eye(n)
    qr, wr = np.polynomial.laguerre.laggauss(radial_order)
    transverse = np.cos(2*np.pi*(np.arange(angles)+.5)/angles)**2
    # Sign and reflection of either conserved momentum leave the heat trace invariant.
    weights = {}
    for z in transverse:
        key = round(z, 12)
        weights[key] = weights.get(key, 0.)+1/angles
    sums = np.zeros(2)
    for shift in (np.arange(bloch_points)+.5)/bloch_points-.5:
        derivative = np.diag(1j*wave*(modes+shift))
        for w, weight in zip(qr, wr):
            r2 = w/time
            # Pull exp(-time*r²) into the radial Gaussian quadrature weight.
            for slot, (s, fractions) in enumerate(((2, {1.: 1.}), (1, weights))):
                b = s/2
                # Coordinate-form exterior derivative with the left/right
                # density conjugations appropriate to each spatial form grade.
                x0 = derivative-b*du
                xw = derivative-(b-1)*du
                x_spectator = xw if s == 2 else x0
                for fz, angle_weight in fractions.items():
                    dz = 1j*np.sqrt(r2*fz)*warp
                    ext = r2*(1-fz)*lapse_y if s == 1 else np.zeros_like(warp)
                    scalar = x0.conj().T @ x0+dz.conj().T @ dz+ext
                    # One-form x/warped block of d0*d0† + d1†*d1, and
                    # remaining decoupled one-form component.
                    mixed = x0 @ dz.conj().T-dz.conj().T @ xw
                    xx = x0 @ x0.conj().T+dz.conj().T @ dz+ext
                    ww = dz @ dz.conj().T+xw.conj().T @ xw+ext
                    pair = np.block([[xx, mixed], [mixed.conj().T, ww]])
                    spectator = x_spectator.conj().T @ x_spectator+dz.conj().T @ dz+ext
                    eig0 = np.linalg.eigvalsh(scalar)
                    eig1 = np.r_[np.linalg.eigvalsh(pair), np.linalg.eigvalsh(spectator)]
                    tr = np.exp(-time*(eig1-r2)).sum()-3*np.exp(-time*(eig0-r2)).sum()
                    sums[slot] += weight*angle_weight*tr/bloch_points
    # The t momentum gives a scalar Gaussian, the y,z polar integral a
    # second Gaussian factor, and x is normalized per spatial period.
    return sums*(wave/(2*np.pi))/(4*np.pi*time)**1.5


def hessian_formula(time, wave):
    s = time*wave**2
    f = quad(lambda v: np.exp(-s*v*(1-v)), 0., 1.)[0]
    # Literal second derivative for the unit real cosine.
    return s*(2-(2+s)*f)/(4*np.pi*time)**2


def check():
    for time, wave in [(.85, 1.), (.56, 2.), (.90, 2.)]:
        if time*wave**2 < 1:
            cutoff = 9
        else:
            cutoff = 7
        def estimate(amplitude):
            two = spectral_slice(time, wave, amplitude, cutoff=cutoff)
            return 2*(two[0]-two[1])/amplitude**2
        coarse = estimate(.034)
        fine = estimate(.017)
        extrapolated = (4*fine-coarse)/3
        expected = hessian_formula(time, wave)
        np.testing.assert_allclose(extrapolated, expected, rtol=8.e-6, atol=3e-10)
        print(f't={time:g} k={wave:g}: full heat Hessian {extrapolated:.10g}; '
              f'kernel {expected:.10g}; difference {abs(extrapolated-expected):.3g}')
    moment = quad(lambda y: np.exp(-y)*(-np.expm1(-y))**3/y, 0., np.inf)[0]
    np.testing.assert_allclose(moment, np.log(32/27), atol=1e-13)


if __name__ == '__main__':
    check()
