"""Infer the conformal dressing of TT momentum from the finite-spin energy on a slab."""
from itertools import product

import numpy as np
from scipy.integrate import solve_bvp, trapezoid
from scipy.linalg import eigh
from scipy.optimize import minimize, root


def pin_response(u):
    # Minus the two signed spin ground shifts; each summand is rationalized.
    hook = np.sqrt(1+u)
    trace = np.sqrt(1+8*u)
    value = 4*u/(1+trace)-u/(hook*(1+hook))
    derivative = 2/trace-1/(2*hook**3)
    return value, derivative


def source(x):
    # A transverse, traceless momentum on a slab: A_yy=-A_zz=.95 sin(pi x).
    return 2*(.95*np.sin(np.pi*x))**2


def energy_gradient(interior, boundary=1., source_scale=1.):
    phi = np.r_[boundary, interior, boundary]
    edges = len(phi)-1
    h = 1/edges
    s = source_scale*source(np.arange(edges+1)*h)[1:-1]
    left, right = phi[:-1], phi[1:]
    directional = right**2/left-left
    u = (2/3)*directional**2
    energy, response = pin_response(u)
    prefactor = (4/(3*h))*directional*response
    grad = np.zeros_like(phi)
    grad[:-1] += prefactor*(-1-(right/left)**2)
    grad[1:] += prefactor*(2*right/left)
    total = energy.sum()/h+h*np.sum(s*interior**(-6))/6
    return total, grad[1:-1]-h*s*interior**(-7)


def vacuum_profile(edges, boundary, source_scale=1.):
    interior = np.full(edges-1, boundary)
    fit = minimize(energy_gradient, interior, args=(boundary, source_scale), method="L-BFGS-B", jac=True,
                   bounds=[(.8, 1.3)]*len(interior),
                   options={"ftol": 1e-15, "gtol": 1e-9, "maxiter": 4000})
    assert fit.success and np.max(abs(fit.jac)) < 1e-5
    # Polish the stationary point before taking a boundary derivative.
    refined = root(lambda p: energy_gradient(p, boundary, source_scale)[1], fit.x, tol=1e-11,
                   options={"band": (1, 1)})
    assert np.max(abs(energy_gradient(refined.x, boundary, source_scale)[1])) < 2e-10
    return refined.x


def compare_minima():
    coarse = np.linspace(0, 1, 31)
    def equation(x, y):
        return np.array([y[1], -source(x)/(8*y[0]**7)])
    reference = solve_bvp(equation, lambda left, right: [left[0]-1, right[0]-1],
                          coarse, np.array([np.ones_like(coarse), np.zeros_like(coarse)]),
                          tol=1e-10, max_nodes=6000)
    assert reference.success
    def lapse_equation(x, y):
        phi, grad = reference.sol(x)
        # Physical maximal lapse: Delta_(phi^4 I) N = phi^(-12) s N.
        return np.array([y[1], source(x)*phi**(-8)*y[0]-2*grad/phi*y[1]])

    lapse = solve_bvp(lapse_equation, lambda a, b: [a[0]-1, b[0]-1], coarse,
                      np.array([np.ones_like(coarse), np.zeros_like(coarse)]),
                      tol=1e-10, max_nodes=6000)
    assert lapse.success
    errors, lapse_errors, generator_errors = [], [], []
    dense = np.linspace(0, 1, 2001)
    expected_generator = trapezoid(lapse.sol(dense)[0]*source(dense)/reference.sol(dense)[0]**6,
                                   dense)
    delta = 2e-4
    for edges in (12, 24, 48, 96):
        x = np.arange(1, edges)/edges
        center = vacuum_profile(edges, 1.)
        high = vacuum_profile(edges, 1.+delta)
        low = vacuum_profile(edges, 1.-delta)
        inferred = (high-low)/(2*delta*center)
        errors.append(np.max(abs(center-reference.sol(x)[0])))
        lapse_errors.append(np.max(abs(inferred-lapse.sol(x)[0])))
        # Read the boundary force from minimized pin energy, varying only its TT source strength.
        boundary_forces = []
        for scale in (1.-delta, 1.+delta):
            energies = []
            for boundary in (1.-delta, 1.+delta):
                profile = vacuum_profile(edges, boundary, scale)
                energies.append(energy_gradient(profile, boundary, scale)[0])
            boundary_forces.append((energies[0]-energies[1])/(2*delta))
        generator = (boundary_forces[1]-boundary_forces[0])/(2*delta)
        generator_errors.append(abs(generator-expected_generator))
    assert np.all(np.array(errors[1:]) < .55*np.array(errors[:-1]))
    print(f"Exact pin-energy minimizers vs independent elliptic solution {np.array(errors)}")
    print(f"Peak conformal scale {reference.sol(.5)[0]:.8f}")
    assert np.all(np.array(lapse_errors[1:]) < .65*np.array(lapse_errors[:-1]))
    print(f"Boundary-inferred lapse vs independent lapse equation {np.array(lapse_errors)}")
    print(f"Central maximal lapse {lapse.sol(.5)[0]:.8f}")
    assert np.all(np.array(generator_errors[1:]) < .55*np.array(generator_errors[:-1]))
    print(f"Boundary force source derivative vs ADM value {expected_generator:.8f}: {np.array(generator_errors)}")


def finite_register():
    grid = np.linspace(.98, 1.04, 6)
    labels = list(product(range(len(grid)), repeat=2))
    lookup = {label: i for i, label in enumerate(labels)}
    inverse_width = 90.
    def pin_energies(boundary, momentum):
        return np.array([energy_gradient(grid[np.array(label)], boundary, momentum**2)[0]
                         for label in labels])

    def quantities(boundary, momentum=1.):
        energy = pin_energies(boundary, momentum)
        log_weight = -inverse_width*energy
        log_norm = np.logaddexp.reduce(2*log_weight)/2
        expected = np.exp(log_weight-log_norm)
        parent = np.zeros((len(labels), len(labels)))
        for i, label in enumerate(labels):
            for site, item in enumerate(label):
                if item+1 == len(grid):
                    continue
                candidate = list(label)
                candidate[site] += 1
                j = lookup[tuple(candidate)]
                # Only neighboring pin changes and this site's momentum enter.
                vector = np.array([np.exp(-inverse_width*(energy[j]-energy[i])), -1.])
                vector /= np.linalg.norm(vector)
                parent[np.ix_([i, j], [i, j])] += np.outer(vector, vector)
        return parent, expected, -log_norm/inverse_width

    parent, expected, _ = quantities(1.)
    levels, states = eigh(parent)
    assert abs(levels[0]) < 2e-14 and levels[1] > .001
    assert abs(abs(states[:, 0] @ expected)-1) < 2e-14
    print(f"36-label clock-feedback parent ground energy {levels[0]:.2g}, gap {levels[1]:.6f}")
    eps = 1e-6
    high, _, work_high = quantities(1.+eps)
    low, _, work_low = quantities(1.-eps)
    mechanical = expected @ ((low-high)/(2*eps)) @ expected
    statistical = (work_low-work_high)/(2*eps)
    assert abs(mechanical) < 2e-7 and abs(statistical) > .1
    print(f"Ground-energy force {mechanical:.3g}, log-normalization force {statistical:.8f}")

    # Conditional boundary displacement depends only on the boundary spin energies.
    observable = (pin_energies(1.-eps, 0.)-pin_energies(1.+eps, 0.))/(2*eps)
    np.testing.assert_allclose(observable, (pin_energies(1.-eps, 1.2)-pin_energies(1.+eps, 1.2))
                               /(2*eps), atol=1e-9, rtol=0.)
    coupling = 2e-4
    momenta = [.80, 1.15]
    splittings, predictions, coherence = [], [], []
    for momentum in momenta:
        block, vacuum, _ = quantities(1., momentum)
        predictions.append(vacuum**2 @ observable)
        levels = []
        for sign in (-1, 1):
            eigenvalues, eigenstates = eigh(block+sign*coupling*np.diag(observable))
            levels.append(eigenvalues[0])
            coherence.append(abs(eigenstates[:, 0] @ vacuum)**2)
        splittings.append((levels[1]-levels[0])/(2*coupling))
    frequency = splittings[1]-splittings[0]
    expected_frequency = predictions[1]-predictions[0]
    assert abs(frequency-expected_frequency) < 6e-6 and frequency > .1 and min(coherence) > .9999
    print(f"Two-momentum normalized Ramsey beat {frequency:.8f}, boundary response {expected_frequency:.8f}")
    print(f"Smallest vacuum overlap probability {min(coherence):.9f}")


def polarized_mode():
    # Unit transverse area, diagonal coframe (1, exp(A f), exp(-A f)).
    # h times the two nonzero frame derivatives supply all the torsion channels.
    sites = 32
    h = 1/sites
    x = np.arange(sites+1)*h
    for harmonic in (1, 2, 3):
        wave = np.sin(harmonic*np.pi*x)
        norm = h*(wave @ wave)
        def minimum(boundary, shape, momentum):
            def energy(interior):
                phi = np.r_[boundary, interior, boundary]
                left, right = phi[:-1], phi[1:]
                delta = shape*np.diff(wave)
                y = right**2/left*np.exp(delta)-left
                z = right**2/left*np.exp(-delta)-left
                vector = (y+z)**2/3
                hook = y**2+z**2-vector
                root_hook = np.sqrt(1+hook)
                work = (2*vector/(1+np.sqrt(1+4*vector))
                        -hook/(root_hook*(1+root_hook)))
                shear = momentum*wave/(4*norm)
                longitudinal = shape*momentum*wave**2/(4*norm)
                squared = 2*shear**2+1.5*longitudinal**2
                return work.sum()/h+h*np.sum(squared*phi**(-6))/6

            result = minimize(energy, np.full(sites-1, boundary), method="L-BFGS-B", jac="cs",
                              bounds=[(.8, 1.3)]*(sites-1), options={"ftol": 1e-17, "gtol": 1e-10})
            assert result.success and np.max(abs(result.jac)) < 1e-6
            return result.fun

        db = 3e-4
        def boundary_work(shape, momentum):
            return (minimum(1-db, shape, momentum)-minimum(1+db, shape, momentum))/(2*db)
        step = .0005
        stiffness = 2*(boundary_work(step, 0.)-boundary_work(0., 0.))/step**2
        inverse_mass = 2*(boundary_work(0., step)-boundary_work(0., 0.))/step**2
        measured = np.sqrt(stiffness*inverse_mass)
        expected = 2*np.sin(harmonic*np.pi*h/2)/h
        assert abs(measured/expected-1) < 1e-5
        print(f"Boundary Hessian mode {harmonic}: frequency {measured:.7f}, lattice value {expected:.7f}")


if __name__ == "__main__":
    finite_register()
    compare_minima()
    polarized_mode()
