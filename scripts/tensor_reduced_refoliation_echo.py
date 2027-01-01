"""Read an axial tensor wave after a closed, spatially nonuniform clock ripple."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import jv


def integrate(rhs, initial, final_time):
    result = solve_ivp(rhs, (0., final_time), initial, method="DOP853",
                       rtol=3e-11, atol=3e-13, t_eval=[final_time])
    assert result.success
    return result.y[:, -1]


def graph(time, position, amplitude):
    sine = np.sin(time)
    pulse = sine**4
    derivative = 4*sine**3*np.cos(time)
    return amplitude*derivative*np.cos(position), -amplitude*pulse*np.sin(position)


def ray_speed(u, s, chirality, exact):
    if exact:
        return chirality*(1+u)/(1-chirality*s)
    return chirality*(1+u)*(1+chirality*s)


def check_characteristics():
    launch = np.linspace(0., 2*np.pi, 65, endpoint=False)
    duration = np.pi
    for chirality in [-1, 1]:
        for exact in [True, False]:
            def rhs(time, position):
                u, s = graph(time, position, .22)
                return ray_speed(u, s, chirality, exact)
            arrival = integrate(rhs, launch, duration)
            mismatch = np.max(abs(arrival-launch-chirality*duration))
            assert mismatch < 2e-10 if exact else mismatch > .01
            print(f"chirality {chirality:+d}, complete tilt {exact}, "
                  f"largest closed-pulse ray displacement {mismatch:.8g}")


def mode_transfer(sites, amplitude, exact):
    length = 2*np.pi
    spacing = length/sites
    positions = spacing*np.arange(sites)
    incoming, outgoing = 2, 4
    omega_in, omega_out = 2*np.sin(spacing*np.array([incoming, outgoing])/2)/spacing
    q = np.exp(1j*incoming*positions)/np.sqrt(2*omega_in*length)
    initial = np.concatenate((q, -1j*omega_in*q))
    midpoints = positions + spacing/2

    def rhs(time, state):
        q, p = np.split(state, 2)
        u, slope = graph(time, midpoints, amplitude)
        energy_weight = 1+u
        if exact:
            energy_weight = energy_weight/(1-slope**2)
        flux_weight = energy_weight*slope
        strain = (np.roll(q, -1)-q)/spacing
        flux = energy_weight*strain - flux_weight*(np.roll(p,-1)+p)/2
        qdot = (energy_weight+np.roll(energy_weight, 1))*p/2
        qdot -= (flux_weight*strain + np.roll(flux_weight*strain, 1))/2
        pdot = (flux-np.roll(flux, 1))/spacing
        return np.concatenate((qdot,pdot))

    duration = np.pi
    q, p = np.split(integrate(rhs, initial, duration), 2)
    mode = np.mean((q+1j*p/omega_out)*np.exp(-1j*outgoing*positions))
    return np.sqrt(length*omega_out/2)*np.exp(1j*omega_out*duration)*mode



def check_tilted_lattice_band():
    # Native signed branch E(K)=2 sin(aK/2)/a; q=a k/2 on the two-sheeted branch.
    slope, spacing = .6, .8
    width = np.arccosh(1/slope) - np.sqrt(1-slope**2)
    q = np.linspace(-np.pi, np.pi, 500, endpoint=False)
    theta = q.copy()
    for _ in range(12):
        theta -= (theta-slope*np.sin(theta)-q)/(1-slope*np.cos(theta))
    assert np.max(abs(theta-slope*np.sin(theta)-q))<1e-14
    exact = 2*np.sin(theta)/spacing
    previous = np.inf
    for order in [2, 4, 8, 16, 32]:
        n = np.arange(1, order+1)
        coefficients = 4*jv(n, n*slope)/(spacing*slope*n)
        trial = coefficients @ np.sin(n[:,None]*q)
        error = np.max(abs(trial-exact))
        bound = (4/(spacing*slope)*np.exp(-(order+1)*width) /
                 ((order+1)*(1-np.exp(-width))))
        assert error < min(previous, bound)
        previous = error
        print(f"affine tilt: {order:2d} half-steps, uniform dispersion "
              f"error {error:.7g}, bound {bound:.7g}")

if __name__ == "__main__":
    check_tilted_lattice_band()
    check_characteristics()
    target = 1j*7*np.pi*np.sqrt(2)/64
    eps = .025
    last_error = np.inf
    for sites in [32, 64, 128, 256]:
        # The outgoing mode differs from the incoming one by two ripple harmonics,
        # so translation by half a period makes both amplitudes even in eps.
        linear, complete = [mode_transfer(sites, eps, exact)/eps**2
                            for exact in [False, True]]
        difference = linear - complete
        error = abs(difference-target)
        print(f"sites {sites}, linear {linear:.8f}, graph {complete:.8f}, "
              f"contact difference error {error:.7g}")
        assert error < last_error
        last_error = error
    assert abs(complete)<2.3e-3 and last_error<2e-3
