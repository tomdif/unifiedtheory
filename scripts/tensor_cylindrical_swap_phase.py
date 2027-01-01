"""Two null-link SWAP comparisons and their independent flat-space calibration."""
import math

import numpy as np
from scipy.integrate import quad


def precision(p, q):
    ep = math.exp(p)
    return np.array([[ep, ep*q], [ep*q, 1/ep + ep*q*q]])


def flat_mark(t, r):
    return precision(math.acosh(t/r), 0.)


def flat_lapse(t, r):
    return -math.log(4*(t*t-r*r))/4


def rotating_mark(t, r):
    p = .4*t + .2*math.sin(r)
    q = math.sin(.7*t*r)
    return precision(p, q)


def rotating_flux(t, r):
    p = .4*t + .2*math.sin(r)
    return r/2*(.08*math.cos(r) + math.exp(2*p)*.49*r*t*math.cos(.7*t*r)**2)


def odd_swap_probability(mark1, mark2):
    # Squared Gaussian overlap equals 4/det(S1+S2) for det(S_i)=1.
    return -math.expm1(math.log(4.) - np.linalg.slogdet(mark1+mark2)[1])/2


def read_clock(mark, r, t0, t1, steps, copies):
    dt = (t1-t0)/steps
    radial_cells = round(r/dt)
    assert abs(radial_cells*dt-r) < 1e-12
    angle = radial_cells/copies
    phase_logs = 0j
    mean_phase = 0.
    for i in range(steps):
        current = t0+(i+1)*dt
        end = mark(current, r)
        for direction in (1, -1):
            start = mark(current-dt, r-direction*dt)
            prob = odd_swap_probability(start, end)
            phase_logs += copies*np.log1p(prob*np.expm1(direction*1j*angle))
            mean_phase += direction*radial_cells*prob
    return mean_phase, phase_logs.imag, math.exp(phase_logs.real)


def main():
    r, t0, t1 = 1., 1.5, 2.5
    flat_change = flat_lapse(t1,r)-flat_lapse(t0,r)
    rotating_change = quad(rotating_flux,t0,t1,args=(r,),epsabs=1e-13)[0]
    g = np.array([[1., .33], [-.17, 1-.17*.33]])
    assert abs(np.linalg.det(g)-1.) < 1e-14

    def changed_basis(t, r):
        return g.T @ rotating_mark(t,r) @ g

    for name, mark, exact in (("flat rods", flat_mark, flat_change),
                              ("two active directions", rotating_mark, rotating_change)):
        errors, losses = [], []
        for steps in (32,64,128,256,512):
            mean, phase, visibility = read_clock(mark,r,t0,t1,steps,steps**2)
            errors.append(abs(mean-exact))
            losses.append(1-visibility)
            assert abs(phase-mean) < 1/steps**2
            print(f"{name:23s} {steps:3d} ticks, phase {phase:.9f}, "
                  f"target {exact:.9f}, visibility {visibility:.9f}")
        assert max(np.array(errors[1:])/errors[:-1]) < .57
        assert max(np.array(losses[1:])/losses[:-1]) < .57
    transformed = read_clock(changed_basis,r,t0,t1,128,128**2)
    original = read_clock(rotating_mark,r,t0,t1,128,128**2)
    np.testing.assert_allclose(transformed,original,rtol=0,atol=2e-11)


if __name__ == "__main__":
    main()
