"""Causal transverse response on an on-shell polarized Gowdy background."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.special import hankel2, jv, jvp, spence, yv, yvp


def regular_zero(time, preparation):
    return (1 - 1j*np.log(time / preparation)) / np.sqrt(2)


def outgoing(modes, time):
    return np.sqrt(np.pi)/2 * hankel2(0, modes*time)


def kernel(time, earlier, preparation, modes, complete_tail=False):
    earlier = np.atleast_1d(earlier)[:, None]
    product = outgoing(modes, time) * np.conj(outgoing(modes, earlier))
    radiative = -4*earlier[:, 0] * np.sum((product**2).imag, axis=1)
    if complete_tail:
        separation = time - earlier
        partial = np.sum(np.sin(2*separation*modes)/modes**2, axis=1)
        # Cl_2(2h)=Im Li_2(exp(2ih)) supplies the exact leading UV tail.
        exact = spence(1-np.exp(2j*separation[:, 0])).imag
        radiative += (exact-partial)/time
    zero = regular_zero(time, preparation) * np.conj(regular_zero(earlier[:, 0], preparation))
    return radiative - 2*earlier[:, 0] * (zero**2).imag


def bessel_variance_change(time, preparation, speed, modes):
    initial_point = modes*preparation
    final_point = modes*time
    order = abs(speed)
    initial_value = outgoing(modes, preparation)
    initial_velocity = -np.sqrt(np.pi)/2 * modes * hankel2(1, initial_point)
    initial_j, initial_y = jv(order, initial_point), yv(order, initial_point)
    derivative_j = modes*jvp(order, initial_point)
    derivative_y = modes*yvp(order, initial_point)
    wronskian = 2/(np.pi*preparation)
    coeff_j = (initial_value*derivative_y-initial_velocity*initial_y)/wronskian
    coeff_y = (initial_velocity*initial_j-initial_value*derivative_j)/wronskian
    evolved = coeff_j*jv(order, final_point) + coeff_y*yv(order, final_point)
    change = 2*np.sum(np.abs(evolved)**2-np.abs(outgoing(modes, time))**2)
    log_time = np.log(time/preparation)
    evolved_zero = (np.cosh(speed*log_time)-1j*np.sinh(speed*log_time)/speed)/np.sqrt(2)
    return change + abs(evolved_zero)**2 - abs(regular_zero(time, preparation))**2


def test_response():
    preparation, time = 1., 1.27
    nodes, weights = leggauss(180)
    earlier = (time+preparation)/2 + (time-preparation)*nodes/2
    for cutoff in (64, 256, 512):
        modes = np.arange(1, cutoff+1)
        retarded = np.dot(weights, kernel(time, earlier, preparation, modes)/earlier**2)
        retarded *= (time-preparation)/2
        # Derivative with respect to p² from two independent order-|p| evolutions.
        def ratio(speed):
            return bessel_variance_change(time, preparation, speed, modes)/speed**2
        bessel = (4*ratio(.02)-ratio(.04))/3
        np.testing.assert_allclose(bessel, retarded, rtol=6e-8, atol=1e-10)
        print(f"cutoff {cutoff}, retarded integral {retarded:.9f}, Bessel difference {bessel:.9f}")

    modes = np.arange(1, 400)
    slopes = []
    for h in (.02, .002, .0002, .00002):
        values = kernel(time, time-np.array([h, 2*h]), preparation, modes, complete_tail=True)
        slopes.append((values[0]/h-values[1]/(2*h))/np.log(2))
    np.testing.assert_allclose(slopes[-1], 2/time, rtol=.001)
    print("logarithmic slopes", *(f"{v:.7f}" for v in slopes), f"expected {2/time:.7f}")


def test_standing_wave():
    preparation, time, k, cutoff = 1., 1.22, 2, 7
    harmonic = 2*k
    labels = np.arange(-cutoff, cutoff+1)
    dimension = len(labels)
    zero = cutoff

    def fields(t):
        radial = outgoing(np.maximum(abs(labels), 1), t)
        radial[zero] = regular_zero(t, preparation)
        return radial

    def source(t):
        p, v = jv(0, k*t)**2, jv(1, k*t)**2
        return k*k*(v-p)/2, k*k*(v+p)/2

    def continuum_integrand(t):
        # Symmetric Galerkin restriction of the continuum bubble.
        product = fields(time) * fields(t).conj()
        pairs = [(label, harmonic-label) for label in labels if abs(harmonic-label) <= cutoff]
        loop = sum(product[i+cutoff] * product[j+cutoff] for i, j in pairs)
        return -2*t*loop.imag*source(t)[1]

    nodes, weights = leggauss(52)
    times = (time+preparation + (time-preparation)*nodes)/2
    response = (time-preparation)/2 * np.dot(weights, [continuum_integrand(t) for t in times])
    initial_velocity = -np.sqrt(np.pi)/2*np.maximum(abs(labels), 1)*hankel2(1, np.maximum(abs(labels),1)*preparation)
    initial_velocity[zero] = -1j/(np.sqrt(2)*preparation)
    initial = np.stack([np.diag(fields(preparation)), np.diag(initial_velocity)])

    def jacobi_response(amplitude):
        def evolution(t, state):
            value, velocity = state.reshape(2, dimension, dimension)
            mean, cosine = source(t)
            acceleration = -velocity/t - labels[:, None]**2 * value + amplitude**2 * mean * value
            acceleration[harmonic:] += amplitude**2 * cosine/2 * value[:-harmonic]
            acceleration[:-harmonic] += amplitude**2 * cosine/2 * value[harmonic:]
            return np.stack([velocity, acceleration]).ravel()

        evolved = solve_ivp(evolution, (preparation, time), initial.ravel(), method="DOP853",
                            rtol=2e-12, atol=1e-14)
        assert evolved.success
        mode_matrix = evolved.y[:, -1].reshape(2, dimension, dimension)[0]
        covariance = mode_matrix @ mode_matrix.conj().T
        return 2*np.trace(covariance, offset=-harmonic).real/amplitude**2

    measured = (4*jacobi_response(.03)-jacobi_response(.06))/3
    np.testing.assert_allclose(response, measured, atol=2e-9)
    print(f"standing k={k}, second harmonic {harmonic}, paired loop {response:.9f}, "
          f"coupled Jacobi evolution {measured:.9f}")


if __name__ == "__main__":
    test_response()
    test_standing_wave()
