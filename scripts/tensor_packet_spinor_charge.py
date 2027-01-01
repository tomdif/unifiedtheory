"""Signed true-port readout, a spinor hopping band and four finite quantum comparisons."""

from itertools import product

import numpy as np
from scipy.linalg import expm
from scipy.optimize import root

from tensor_lorentz_packet_transport import PAULI, spin_generator
from tensor_packet_constraint_energy import AXES, IDENTITY, cell_measure, clock_failure


def signed_strobe(u, loops, a):
    active, p = cell_measure(u, loops, a)
    reference, q = cell_measure(np.zeros(4), loops, a)
    t0 = 2*np.pi*a**4
    gaps = np.subtract.outer(active, reference)
    probabilities = np.multiply.outer(p, q)
    return np.sum(probabilities*np.sin(t0*gaps))/(t0*(1-a*a)), active[0]-reference[0]


def spinor_pin():
    directions = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])/np.sqrt(3)
    rows = []
    for n in directions:
        spin = np.einsum("i,ijk->jk", n, PAULI)
        ket = np.linalg.eigh(spin)[1][:, 1]
        rows.append(ket.conj()/np.sqrt(2))
    v = np.array(rows)
    pin = np.eye(4)-v @ v.conj().T
    np.testing.assert_allclose(v.conj().T @ v, np.eye(2), atol=1e-15)
    np.testing.assert_allclose(expm(-1j*np.pi*pin), 2*v @ v.conj().T-np.eye(4), atol=2e-15)
    return directions, v


def rough_regression():
    loops = [expm(spin_generator(np.array(row)))
             for row in [[.2,.5,.4,.7,-.2,.3], [0.,.3,-.1,-.4,.9,.2], [-.5,.3,0.,.4,.1,.6]]]
    errors = []
    for a in (.24, .16, .1, .07):
        estimate, actual = signed_strobe(np.array([1., .12, -.16, .21]), loops, a)
        errors.append(abs(estimate-actual))
        print(f"a={a:g} rough signed error {errors[-1]:.5g}, error/a^6 {errors[-1]/a**6:.6f}")
    assert errors[-1]/(.07**6) < 3


def packet_readings(parameters, a):
    shift = .4
    rods = [AXES[0], *(AXES[0]+shift*n for n in AXES[1:])]
    h, x, y, z = parameters
    xy = spin_generator(np.array([y, -x, 0., 0., 0., -h]))
    yz = spin_generator(np.array([0., z, 0., 0., 0., 0.]))
    loops = [expm(a*a*xy), expm(a*a*yz), IDENTITY]
    return np.array([signed_strobe(u, loops, a)[0] for u in rods])


def local_charges(a, directions):
    # -B(u,e_z;F_xy) supplies h*u0+x*u1+y*u2 and -B(u,e_x;F_yz) supplies z*u3.
    return np.stack([packet_readings(np.r_[3*first, 3*second[2]], a)
                     for first, second in product(directions, repeat=2)]).T


def check_spinor():
    directions, v = spinor_pin()
    extension = np.kron(v, v)
    pin = extension @ extension.conj().T
    # The two genuine local pin half-periods can be averaged separately.
    r = 2*v @ v.conj().T-np.eye(4)
    pulses = [np.kron(x, y) for x, y in product([np.eye(4), r], repeat=2)]
    d = 4
    bell = np.eye(d).ravel()/np.sqrt(d)
    labels_probability = abs(pin)**2/d
    np.testing.assert_allclose(labels_probability.sum(), 1.)
    targets = [np.kron(p, np.eye(2)) for p in PAULI]+[np.kron(np.eye(2), PAULI[2])]

    for a in (.14, .09, .055):
        labels = local_charges(a, directions)
        qs = []
        for values in labels:
            field = np.diag(values)
            frozen = sum(u @ field @ u.conj().T for u in pulses)/4
            assert np.linalg.norm((np.eye(16)-pin) @ frozen @ pin) < 1e-14
            qs.append(extension.conj().T @ frozen @ extension/a**3)
        independent = [qs[0], *((q-qs[0])/.4 for q in qs[1:])]
        error = max(np.linalg.norm(q-target, 2) for q, target in zip(independent, targets))
        commutator = np.linalg.norm(independent[0]@independent[1]-independent[1]@independent[0], 2)
        gram = np.array([[np.trace(x@y).real/d for y in independent] for x in independent])
        assert np.linalg.eigvalsh(gram)[0] > .85 and commutator > 1.8

        t0 = 2*np.pi*a**4
        steps = int(round(a**-1.75/t0))
        total = np.zeros((d*d, d*d), dtype=complex)
        wrong = 0.
        for q, readings in zip(qs, labels):
            paired = a**3*(np.kron(q,np.eye(d))-np.kron(np.eye(d),q.T))
            assert np.linalg.norm(paired @ bell) < 1e-14
            ev, basis = np.linalg.eigh(paired)
            total += (basis*clock_failure(ev,t0,steps)) @ basis.conj().T
            wrong += np.sum(labels_probability*clock_failure(np.subtract.outer(readings,readings),t0,steps))
        cost = np.vdot(bell, total@bell).real/a**2.5
        assert abs(cost) < 1e-13 and wrong/a**2.5 > .01
        print(f"a={a:g} four signed charges error {error:.6g}, commutator {commutator:.6f}, "
              f"normalized Bell costs before/after {cost:.2g}/{wrong/a**2.5:.7f}")
    assert error < 1e-3

    sites, k = 7, 2
    phase = 2*np.pi*k/sites
    translation = np.roll(np.eye(sites), 1, axis=0)
    hopping = 2*np.eye(sites)-translation-translation.T
    wave = np.kron(np.exp(1j*phase*np.arange(sites))/np.sqrt(sites),bell)
    parent = np.kron(np.eye(sites),total)+np.kron(hopping,np.eye(d*d))
    residual = np.linalg.norm(parent@wave - 2*(1-np.cos(phase))*wave)
    assert residual < 1e-13
    print(f"One occupied singlet on {sites} sites, nonzero momentum wave residual {residual:.2g}")


def check_single_arm():
    directions, v = spinor_pin()
    extension = np.kron(v, v)
    singlet = np.array([0., 1., -1., 0.])/np.sqrt(2)
    a = .1
    calibrated, original, costs = {}, [], []
    retuning = 0.
    for first, second in product(directions, repeat=2):
        scalar = 9*(first[0]*second[0]-first[1]*second[1])
        target = np.r_[scalar, 3*(first+second)]
        def map_charge(theta):
            readings = packet_readings(theta, a)/a**3
            return np.r_[readings[0], (readings[1:]-readings[0])/.4]
        if tuple(target) not in calibrated:
            fit = root(lambda theta: map_charge(theta)-target, target, tol=1e-10)
            measured = map_charge(fit.x)
            np.testing.assert_allclose(measured, target, atol=1e-10)
            retuning = max(retuning, np.linalg.norm(fit.x-target))
            calibrated[tuple(target)] = measured
        original.append(map_charge(target))
        costs.append(calibrated[tuple(target)])
    for name, raw in (("fixed", original), ("calibrated", costs)):
        matrices = [extension.conj().T @ (c[:, None]*extension) for c in np.array(raw).T]
        defect = max(np.linalg.norm(c@singlet) for c in matrices)
        gram = np.array([[np.trace(x@y).real/4 for y in matrices] for x in matrices])
        assert np.linalg.eigvalsh(gram)[0] > 1.9
        spectral = np.linalg.eigvalsh(matrices[0])
        assert spectral[0] < -1.9 < 0 < 1.9 < spectral[-1]
        print(f"One arm {name} true controls at a={a:g}: largest singlet residual/a³ {defect:.4g}")
    assert defect < 1e-10
    print(f"Maximum norm of calibration adjustment across all 16 labels {retuning:.6f}")


if __name__ == "__main__":
    rough_regression()
    check_spinor()
    check_single_arm()
