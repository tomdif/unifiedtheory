"""Test a microscopic volume-current coupling against local changes of slicing."""

import numpy as np
import torch
from scipy.integrate import solve_ivp
from scipy.linalg import eigh

from tensor_flat_clock_vacuum import clamped_spatial
from tensor_ring_gowdy import gowdy, lapse_profile


def finite_register():
    # Positive nonconstant volume and a positive kinetic operator on a periodic register.
    labels = np.arange(9)
    volume = np.diag(np.exp(.38*np.sin(2*np.pi*labels/len(labels))))
    difference = np.roll(np.eye(len(labels)), 1, axis=0)-np.eye(len(labels))
    kinetic = difference.T @ np.linalg.solve(volume, difference)
    current = 1j*(kinetic @ volume-volume @ kinetic)
    gain = np.sqrt(.5)
    effective = kinetic-gain**2*current @ np.linalg.solve(volume, current)
    errors = []
    for gap in (25., 100., 400., 1600.):
        mixing = np.sqrt(gap)*gain*current
        block = np.block([[kinetic, mixing], [mixing, kinetic+gap*volume]])
        low, vectors = eigh(block, subset_by_index=(0, len(labels)-1))
        bare = vectors[:len(labels)]
        u, _, vh = np.linalg.svd(bare)
        polar = u @ vh
        errors.append(np.linalg.norm((polar*low) @ polar.conj().T-effective, 2))
    assert np.all(np.array(errors[1:]) < .32*np.array(errors[:-1]))
    print("Noncommuting nine-label lower-band operator errors", np.array(errors))


def forward(value, axis, h):
    direction = 1 if h > 0 else -1
    return (torch.roll(value, -direction, dims=axis)-value)/h


def derivative(value, axis):
    n = value.shape[axis]
    shape = [1]*value.ndim
    shape[axis] = n
    freq = torch.fft.fftfreq(n, 1/n).reshape(shape)
    return torch.fft.ifft(1j*freq*torch.fft.fft(value, dim=axis), dim=axis).real


def clock_potential(q, lapse, h):
    # Derivative of the exact three pin energies in §97 with respect to the lapse, at N=1.
    e = torch.linalg.cholesky(q).transpose(-1, -2)
    inv = torch.linalg.inv(e)
    measure = torch.linalg.det(e)
    de = torch.stack([forward(e, i, h) for i in range(3)], dim=-3)
    torsion = torch.einsum("...ib,...jc,...iaj->...abc", inv, inv, de-de.transpose(-3, -1))
    trace = torch.einsum("...aac->...c", torsion)
    axial = (torsion+torsion.movedim(-3, -1)+torsion.movedim(-1, -3))/3
    squared_axial = (axial**2).sum(dim=(-1, -2, -3))
    squared_vector = 2*(trace**2).sum(-1)/3
    squared_hook = (torsion**2).sum(dim=(-1, -2, -3))-squared_axial-squared_vector

    factor = h**2*measure/2
    u, a, v = factor*squared_hook, factor*squared_axial, factor*squared_vector
    gradient = torch.stack([forward(lapse, i, h) for i in range(3)], dim=-1)
    mixed = 4*factor*torch.einsum("...c,...ic,...i->...", trace, inv, gradient)/3
    local = ((u*lapse+mixed)/(2*(1+u)**1.5)-a*lapse/torch.sqrt(16+4*a)
             -(v*lapse-mixed)/torch.sqrt(1+4*v))
    return 2*local.sum()/h**2


def reflected_potential(q, lapse, h):
    return (clock_potential(q, lapse, h)+clock_potential(q, lapse, -h))/2


def fixture(count, flat):
    h = 2*np.pi/count
    x, y, z = torch.meshgrid(*(torch.arange(count)*h,)*3, indexing="ij")
    q = torch.broadcast_to(torch.eye(3), (*x.shape, 3, 3)).clone()
    if not flat:
        q[..., 0, 0] = torch.exp(.18*torch.sin(x+z))
        q[..., 1, 1] = torch.exp(.22*torch.cos(x-y))
        q[..., 2, 2] = torch.exp(-.16*torch.sin(y+z))
        q[..., 0, 1] = q[..., 1, 0] = .08*torch.cos(z)
        q[..., 0, 2] = q[..., 2, 0] = -.06*torch.sin(y)
        q[..., 1, 2] = q[..., 2, 1] = .07*torch.cos(x)
    # The trace of the momentum density divided by metric volume.
    trace = .35+.21*torch.cos(x-z)-.1*torch.sin(y)
    first = torch.ones_like(x) if flat else 1+.17*torch.cos(x+z)
    second = torch.cos(x) if flat else .24*torch.sin(x-y)+.19*torch.cos(y+z)
    return q, trace, first, second


def relabel(q, first, second):
    grad_first = torch.stack([derivative(first, i) for i in range(3)], dim=-1)
    grad_second = torch.stack([derivative(second, i) for i in range(3)], dim=-1)
    covector = first[..., None]*grad_second-second[..., None]*grad_first
    shift = torch.linalg.solve(q, covector.unsqueeze(-1)).squeeze(-1)
    volume = torch.linalg.det(q).sqrt()
    div = sum(derivative(volume*shift[..., i], i) for i in range(3))/volume
    drag = sum(shift[..., i, None, None]*derivative(q, i) for i in range(3))
    jac = torch.stack([derivative(shift, i) for i in range(3)], dim=-2)
    action = drag+jac @ q+q @ jac.transpose(-2, -1)
    return action, div


def curvature_difference(q, first, second, h):
    q = q.detach().requires_grad_(True)
    force_n, = torch.autograd.grad(reflected_potential(q, first, h), q)
    force_m, = torch.autograd.grad(reflected_potential(q, second, h), q)
    return second[..., None, None]*force_n-first[..., None, None]*force_m


def bracket_action(count, flat=False):
    h = 2*np.pi/count
    q, trace, first, second = fixture(count, flat)
    target, div = relabel(q, first, second)
    difference = curvature_difference(q, first, second, h)
    trace_difference = (q*difference).sum(dim=(-2, -1))
    v = torch.linalg.det(q).sqrt()

    def measured(susceptibility):
        return (2*q @ difference @ q+(susceptibility*trace_difference)[..., None, None]*q)/v[..., None, None]

    if flat:
        before = measured(0.)[..., 1, 1]
        after = measured(-1.)[..., 1, 1]
        expected = -2*div
        assert torch.max(torch.abs(before-expected)) < .03 and torch.max(torch.abs(after)) < 1e-12
        print(f"Flat transverse strain before and after calibration {before.abs().max():.8f}, {after.abs().max():.2g}")
    else:
        norm = torch.linalg.vector_norm
        errors = []
        for susceptibility in (-1., -(1+2*trace**2/3)**(-1.5), 0.):
            theory = target-2*((1+susceptibility)*div)[..., None, None]*q
            observed = measured(susceptibility)
            errors.append(float(norm(observed-theory)/norm(target)))
        uncorrected = float(norm(measured(0.)-target)/norm(target))
        return np.array(errors), uncorrected


def well_and_brackets():
    # At calibrated gain the lower trace band has a second, lower, branch minimum.
    x = np.sqrt(5/8)
    energy = x*x/3+(1-np.sqrt(1+2*x*x))/2
    assert abs(energy+1/24) < 1e-14
    bracket_action(28, flat=True)
    series = []
    for count in (10, 20, 40):
        errors, uncorrected = bracket_action(count)
        series.append(errors)
        print(f"{count}^3 grid. Relative clock-action errors {errors}, bare discrepancy {uncorrected:.7f}")
    assert np.all(series[2] < .30*series[1]) and np.all(series[1] < .30*series[0])
    assert uncorrected > 1. and max(series[2]) < .01


def momentum_action_test():
    # Differentiate the *whole* clock bracket in a metric direction. The
    # inverse metric in the generated shift also varies off the constraint surface.
    errors = []
    for count in (8, 16, 32):
        h = 2*np.pi/count
        q, trace, first, second = fixture(count, flat=False)
        pi = (.4+second)[..., None, None]*torch.tensor([[.9, .2, .1], [.2, -.4, -.3], [.1, -.3, .2]])
        direction = torch.exp(first-1)[..., None, None]*torch.tensor([[.7, .1, .2], [.1, -.6, -.2],
                                                                      [.2, -.2, .5]])
        direction += (trace-.35)[..., None, None]*torch.eye(3)
        def work(metric):
            difference = curvature_difference(metric, first, second, h)
            d = (metric*pi).sum(dim=(-2,-1))
            velocity = (2*metric @ pi @ metric-d[..., None, None]*metric
                        )/torch.linalg.det(metric).sqrt()[..., None, None]
            physical = relabel(metric, first, second)[0]
            return np.array([float((difference*velocity).sum()), float((pi*physical).sum())])/count**3
        step = 2e-4
        measured, analytic = (work(q+step*direction)-work(q-step*direction))/(2*step)
        errors.append(abs(measured-analytic))
    print(f"Momentum action on an off-shell probe {measured:.8f} vs {analytic:.8f}, errors {np.array(errors)}")
    assert abs(analytic) > .001 and errors[-1] < .35*errors[1] < .35**2*errors[0]


def scalar_noise_floor():
    n = 24
    h = 2*np.pi/n
    x = torch.arange(n).reshape((n, 1, 1))*h
    q = torch.eye(3).expand(n, 1, 1, 3, 3).clone().requires_grad_(True)
    seed = torch.cos(x).reshape(n, 1)
    smears = [torch.ones_like(x), torch.cos(x)]
    spatial = [torch.autograd.grad(reflected_potential(q, lapse, h), q)[0].reshape(n, 3, 3)
               .diagonal(dim1=-2, dim2=-1) for lapse in smears]
    eye, zero = np.eye(3*n), np.zeros((3*n, 3*n))
    symplectic = np.block([[zero, eye], [-eye, zero]])
    for components in ([0., 1., 1.], [1., 1., 0.]):
        pi = seed*torch.tensor(components)
        trace = pi.sum(dim=1, keepdim=True)
        assert ((pi**2).sum(dim=1, keepdim=True)-trace**2/2).abs().max() < 1e-14
        rows = []
        for lapse, force in zip(smears, spatial):
            rows.append(torch.cat([force.ravel(), (lapse.reshape(n, 1)*(2*pi-trace)).ravel()]).numpy()/np.sqrt(n))
        readings = np.array(rows)
        poisson = readings @ symplectic @ readings.T
        expected = components[0]*(2*np.sin(h/2)/h)**2
        assert abs(abs(poisson[0, 1])-expected) < 1e-12
        # Add a weak isotropic regulator and evaluate the total reading variance
        # in the actual minimizing Gaussian of the resulting harmonic Hamiltonian.
        floor = []
        for regulator in (1e-3, 1e-5, 1e-7):
            stiffness = readings.T @ readings+regulator*np.eye(6*n)
            values, basis = eigh(stiffness)
            root = (basis*np.sqrt(values)) @ basis.T
            inverse_root = (basis/np.sqrt(values)) @ basis.T
            freqs, axes = eigh(1j*root @ symplectic @ root)
            covariance = inverse_root @ ((axes*abs(freqs)) @ axes.conj().T).real @ inverse_root/2
            floor.append(np.trace(readings @ covariance @ readings.T))
        print(f"Scalar-null seed {components}. Commutator floor {expected:.8f}, Gaussian readings {np.array(floor)}")
        assert abs(floor[-1]-expected) < .002 and abs(floor[-1]-expected) < abs(floor[0]-expected)


def gowdy_history():
    def integrate(n, gain_squared):
        h = 2*np.pi/n
        gap = 16/h**2
        z = np.arange(n)*h
        initial = gowdy(1., z)[1]
        def rhs(t, state):
            s = torch.tensor(state.reshape(initial.shape), requires_grad=True)
            rods, momenta = s
            a, b, c = rods
            lapse = torch.from_numpy(lapse_profile(t, z))
            v = a*b*c
            weighted = rods*momenta
            current = weighted.sum(0)/2
            energy = (weighted**2).sum(0)/(4*v)
            root = torch.sqrt(1+4*gain_squared*(current/v)**2/gap)
            energy = lapse*(energy-2*gain_squared*current**2/(v*(1+root)))
            for sign in (1, -1):
                y = (torch.roll(a, -sign)/a-1)/c
                w = (torch.roll(b, -sign)/b-1)/c
                vector = v*(y+w)**2/3
                hook = v*(y**2+w**2)-vector
                mixed = -2*v*(y+w)*(torch.roll(lapse, -sign)-lapse)/(3*c)
                energy = energy+((lapse*hook+mixed)/(2*(1+hook)**1.5)
                                 -(lapse*vector-mixed)/torch.sqrt(1+4*vector))/h**2
            gradient, = torch.autograd.grad(energy.sum(), s)
            return torch.stack([gradient[1], -gradient[0]]).detach().numpy().ravel()
        end = 1.35
        solved = solve_ivp(rhs, (1., end), initial.ravel(), method="DOP853",
                           rtol=2e-10, atol=2e-11, t_eval=[end])
        assert solved.success
        target = gowdy(end, z)[1]
        return np.max(abs(solved.y[:, -1].reshape(initial.shape)-target), axis=(1, 2))
    errors = np.array([integrate(n, .5) for n in (12, 24, 48)])
    bare = integrate(24, 0.)
    assert np.max(errors[1:]/errors[:-1]) < .32 and min(bare/errors[1]) > 10
    print(f"Gowdy history errors in rods and momenta on 12, 24, 48 sites {errors}")
    print(f"Same wave under the bare onsite clock on 24 sites {bare}")


def quantum_slice_test():
    # Two symmetric logarithmic metric coordinates at one mobile cell: (a,b,b).
    # Keep the neighbors and the two smearing profiles as actual lattice controls.
    size, count, gap = 7, 14, 800.
    h = 2*np.pi/count
    ladder = np.diag(np.sqrt(np.arange(1, size)), 1)
    location, basis = eigh((ladder+ladder.T)/np.sqrt(2))
    momentum = 1j*basis.T @ (ladder.T-ladder) @ basis/np.sqrt(2)
    packet = np.kron(basis[0], basis[0])
    unit = np.eye(size)
    dim = len(packet)

    expected = 4*(1-np.cos(h))/h**2
    errors = []
    for quantum in (.025, .00625, .0015625):
        location_scaled = location*np.sqrt(quantum)
        a, b = np.meshgrid(location_scaled, location_scaled, indexing="ij")
        a, b = a.ravel(), b.ravel()
        volume = np.diag(h*np.exp(a/2+b))
        pa = np.sqrt(quantum)*np.kron(momentum, unit)
        pb = np.sqrt(quantum)*np.kron(unit, momentum)
        kinetic = pa @ np.linalg.solve(volume, pa)+pb @ np.linalg.solve(volume, pb)/2
        current = 1j*(kinetic @ volume-volume @ kinetic)/quantum
        vn = np.diag(clamped_spatial(a, b, 1., 1., h))
        vm = np.diag(clamped_spatial(a, b, 0., np.cos(h)-1, h))
        coordinates = [np.diag(np.exp(a)), np.diag(np.exp(b))]
        observed = []
        for gain in (0., np.sqrt(.5)):
            coupling = np.sqrt(gap)*gain*current
            atom = np.block([[kinetic, coupling], [coupling, kinetic+gap*volume]])
            _, subspace = eigh(atom, subset_by_index=(0, dim-1))
            u, _, vh = np.linalg.svd(subspace[:dim])
            lift = subspace @ (u @ vh).conj().T

            def compress(operator):
                return lift.conj().T @ operator @ lift

            first = compress(atom+np.kron(np.eye(2), vn))
            second = compress(np.kron(np.eye(2), vm))
            comm = first @ second-second @ first
            for coord in coordinates:
                rod = compress(np.kron(np.eye(2), coord))
                observed.append((packet @ (comm @ rod-rod @ comm) @ packet).real/quantum**2)
        errors.append(np.max(abs(np.array(observed)-np.array([0., expected, -expected, 0.]))))
        print(f"Finite two-clock commutator, quantum {quantum}: bare (xx,yy), calibrated (xx,yy) {np.array(observed)}")
    assert errors[-1] < .32*errors[1] < .32**2*errors[0] and errors[-1] < .045


if __name__ == "__main__":
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(3)
    finite_register()
    quantum_slice_test()
    well_and_brackets()
    momentum_action_test()
    scalar_noise_floor()
    gowdy_history()
