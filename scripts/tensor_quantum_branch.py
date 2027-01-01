"""Checks for the gauge-fixed tensor constraints and the finite-spin fluctuation limit."""

import numpy as np
import sympy as sp
from scipy import sparse
from scipy.linalg import solve_banded
from scipy.sparse.linalg import spsolve
from scipy.stats import binom

from tensor_quartic_exchange import CALIBRATION, amplitude, physical_amplitude


def check_constraint_witness():
    z, coupling, eps = sp.symbols("z lambda epsilon", real=True)
    e = sp.diag(1, -1, 0) / sp.sqrt(2)
    h = sp.diag(-sp.Rational(1, 2), -sp.Rational(1, 2), 1)
    q = eps * z * e
    y = eps * e + coupling * eps**2 * z * h
    phi = -coupling * eps**2 * z**2 / 4 - coupling**3 * eps**4 * z**4 / 32
    grad = q.diff(z)
    current = sp.simplify(sp.trace(y * grad))
    assert q.trace() == y.trace() == 0
    assert grad[:, 2] == sp.zeros(3, 1)
    assert y * q == q * y
    assert y.diff(z)[:, 2] == sp.Matrix([0, 0, coupling * current])
    assert sp.expand(-phi.diff(z, 2) - coupling * sp.trace(y*y + grad*grad) / 4) == 0
    lapse = sp.Function("N")(z)
    other = z * lapse
    weight = lapse * other.diff(z) - other * lapse.diff(z)
    assert sp.expand(weight * current - eps**2 * lapse**2) == 0
    print("All gauge-fixed rows vanish. Scalar bracket density = lambda^2 epsilon^2 N^2 / 4.")


def check_vacuum_packet_energy():
    """Solve the positive conformal equation on a slab with two periodic transverse axes."""
    sites = 127
    h = 1/(sites+1)
    z = h*np.arange(1, sites+1)
    # P = amplitude * sin(pi z) diag(1,-1,0)/sqrt(2) is transverse and traceless.
    profile = np.sin(np.pi*z)**2
    laplacian = np.vstack([-np.ones(sites), 2*np.ones(sites), -np.ones(sites)]) / h**2

    def newton_potential(source):
        return solve_banded((1, 1), laplacian, source)

    target = 259/8
    print("Vacuum packet, (Einstein energy - spin energy) / integral(T A^2), limit =", target)
    old_error = None
    for amplitude_value in (0.4, 0.2, 0.1, 0.05, 0.025):
        source = amplitude_value**2 * profile
        first = newton_potential(source)
        potential = first.copy()
        for _ in range(100):
            improved = newton_potential(source * (1+potential)**-7)
            if np.max(np.abs(improved-potential)) < 2e-16:
                potential = improved
                break
            potential = improved
        else:
            raise AssertionError("Conformal scalar residual did not converge")
        defect = np.expm1(-7*np.log1p(potential)) + 7*first - (49/4)*first**2
        ratio = (source @ defect) / (2*(source @ first**2))
        error = abs(ratio-target)
        if old_error is not None:
            assert error < 0.3 * old_error
        old_error = error
        print(f"  amplitude={amplitude_value:.3f}   ratio={ratio:.8f}")
    assert error < 0.05


def check_conformal_spinor():
    # Clifford multiplication by e_j = i sigma_j. The frame derivative of
    # exp(-f) chi_0 has the matrix below for metric exp(2f) delta.
    identity = sp.eye(2)
    clifford = [sp.I*sp.Matrix([[0, 1], [1, 0]]),
                sp.I*sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.I*sp.diag(1, -1)]
    gradient = sp.symbols("v0:3", real=True)
    vector = sum((g*c for g, c in zip(gradient, clifford)), sp.zeros(2))
    derivatives = [-(3*g*identity + c*vector)/2 for g, c in zip(gradient, clifford)]
    assert sp.simplify(sum((c*d for c, d in zip(clifford, derivatives)), sp.zeros(2))) == sp.zeros(2)
    norm = sum((d.H*d for d in derivatives), sp.zeros(2))
    assert sp.simplify(norm - sp.Rational(3, 2)*sum(g**2 for g in gradient)*identity) == sp.zeros(2)
    print("Harmonic conformal spinor: Clifford contraction zero; gradient factor 3/2 for f=2 log(psi).")


def check_spinor_minimum():
    """Eliminate the interior spinor with its boundary components held at one."""
    print("Conformal slab, errors in minimized spinor energy and minimizing spinor")
    old = None
    for intervals in (16, 32, 64, 128):
        h = 1/intervals
        z = np.linspace(0, 1, intervals+1)
        source = (0.7*np.sin(np.pi*z))**2
        laplacian = np.vstack([-np.ones(intervals-1), 2*np.ones(intervals-1),
                               -np.ones(intervals-1)]) / h**2
        psi = np.ones_like(z)
        for _ in range(100):
            updated = 1 + solve_banded((1, 1), laplacian, source[1:-1]*psi[1:-1]**-7)
            change = np.max(abs(updated-psi[1:-1]))
            psi[1:-1] = updated
            if change < 1e-14:
                break
        else:
            raise AssertionError("Slab metric solve did not converge")
        quadrature = h*np.ones_like(z)
        quadrature[[0, -1]] *= 0.5
        links = ((psi[1:]+psi[:-1])/2)**2/h
        potential = quadrature*(2*np.gradient(psi, h, edge_order=2)**2 + 2*source*psi**-6)
        # Interior block A* A and the two fixed boundary samples. The
        # minimizing spinor is solved from the matrix, independently of psi^-2.
        interior = np.zeros((3, intervals-1))
        interior[1] = links[:-1]+links[1:]+potential[1:-1]
        interior[0, 1:] = interior[2, :-1] = -links[1:-1]
        boundary = np.zeros(intervals-1)
        boundary[0], boundary[-1] = links[0], links[-1]
        spinor = np.ones_like(z)
        spinor[1:-1] = solve_banded((1, 1), interior, boundary)
        energy = links @ np.diff(spinor)**2 + potential @ spinor**2
        flux = 2*quadrature @ (source*psi**-7)
        errors = np.array([abs(energy-flux), np.max(abs(spinor-psi**-2))])
        print(f"  intervals={intervals:3d}   energy={errors[0]:.8g}   spinor={errors[1]:.8g}")
        if old is not None:
            assert np.all(errors < 0.35*old)
        old = errors


def check_spin_operator_minimum():
    """Two noncommuting residual rows on the full symmetric one-flavor spin block."""
    x, p, mu = 0.4, 0.55, 0.25
    target = x*x + (x+p)**2 - (-x + p*(x+p))**2 / (1+p*p+mu)
    print("Operator Schur complement, coherent energy versus scalar minimum =", target)
    previous = None
    for m in (4, 8, 16, 32, 64):
        capacity = m*m
        levels = np.arange(1, capacity+1)
        lower = sparse.diags(np.sqrt(levels*(1-(levels-1)/capacity)), offsets=1, format="csr")
        xr = (lower+lower.T) / np.sqrt(2*m)
        pr = (lower-lower.T) / (1j*np.sqrt(2*m))
        second_row = xr + pr
        prob = (m/capacity)*(x*x+p*p)/(1+np.sqrt(1-2*(m/capacity)*(x*x+p*p)))
        n = np.arange(capacity+1)
        state = np.sqrt(binom.pmf(n, capacity, prob)) * np.exp(1j*n*np.angle(x+1j*p))
        state /= np.linalg.norm(state)
        normal_matrix = (1+mu)*sparse.eye(capacity+1) + pr @ pr
        cross = -xr + pr @ second_row
        minimizer = -spsolve(normal_matrix.tocsc(), cross @ state)
        energy = (np.linalg.norm(minimizer-xr @ state)**2
                  + np.linalg.norm(pr @ minimizer+second_row @ state)**2
                  + mu*np.linalg.norm(minimizer)**2)
        reduced = xr @ (xr @ state) + second_row @ (second_row @ state) + cross.getH() @ minimizer
        assert abs(energy-np.vdot(state, reduced)) < 1e-11
        error = abs(energy-target)
        print(f"  m={m:2d}  spin dimension={capacity+1:5d}  energy={energy:.9f}")
        if previous is not None:
            assert error < 0.75*previous
        previous = error


def check_normal_exchange():
    b, omega = sp.symbols("b omega", nonzero=True, real=True)
    penalty = b * sp.diag(2, 3)
    slow = sp.Matrix([[5, sp.I * omega], [-sp.I * omega, 7]])
    inverse = (penalty + slow).inv()
    residual = penalty - penalty * inverse * penalty
    assert sp.simplify(residual - (slow - slow * inverse * slow)) == sp.zeros(2)
    assert residual.applyfunc(lambda x: sp.limit(x, b, sp.oo)) == slow
    legs = (1, 1, 1, 1)
    real, imag = physical_amplitude(amplitude(*CALIBRATION[0], legs))
    assert abs(real) == 16 and imag == 0
    print("Normal exchange cancels the growing contact. Right-angle reduced magnitude = 16.")


def geometric_bracket(size, eta=0.5, curvature_square=0.0):
    """Canonical lapse bracket on smooth off-shell diagonal metrics depending on z."""
    step = 2 * np.pi / size
    z = step * np.arange(size)
    logs = np.array([0.12*np.cos(z), 0.08*np.sin(2*z), 0.13*np.sin(z)])
    momenta = np.array([0.3+0.2*np.sin(z), 0.4*np.cos(z), 0.1+0.33*np.cos(2*z)])
    lapse, other = 1+0.2*np.sin(z), np.cos(z)+0.3*np.sin(2*z)

    def first(t):
        return (np.roll(t, -1) - np.roll(t, 1)) / (2*step)

    def second(t):
        return (np.roll(t, -1) - 2*t + np.roll(t, 1)) / step**2

    def density(fields):
        u, v, w = fields
        du, dv = first(u), first(v)
        ricci = -2*np.exp(-2*w) * (second(u+v) + du**2 + dv**2 + du*dv - first(w)*(du+dv))
        volume = np.exp(u+v+w)
        kinetic = (np.sum(momenta**2, axis=0) - eta * np.sum(momenta, axis=0)**2) / (4*volume)
        return kinetic - volume*(ricci + curvature_square*ricci**2)

    # At each site the canonical momentum is step * momenta. The derivative
    # of the integrated generator with respect to it has no quadrature factor.
    velocity = (momenta - eta*np.sum(momenta, axis=0)) / (2*np.exp(logs.sum(axis=0)))
    poisson = 0.0
    for component, site in np.ndindex(logs.shape):
        fields = logs.astype(complex)
        fields[component, site] += 1e-25j
        variation = density(fields).imag / 1e-25
        poisson += step * velocity[component, site] * (
            (lapse @ variation) * other[site] - (other @ variation) * lapse[site])
    shift = np.exp(-2*logs[2]) * (lapse*first(other) - other*first(lapse))
    lie_log = np.array([shift*first(field) for field in logs])
    lie_log[2] += first(shift)
    diffeomorphism = step * np.sum(momenta * lie_log)
    return poisson, diffeomorphism


def check_geometric_bracket():
    print("Geometric replacement, |{H,H}-D| on curved off-shell data")
    print("   sites           ADM       eta=0.3        R+0.2 R^2")
    previous = None
    for size in (24, 48, 96, 192):
        errors = []
        for eta, curvature_square in ((0.5, 0), (0.3, 0), (0.5, 0.2)):
            poisson, target = geometric_bracket(size, eta, curvature_square)
            assert abs(target) > 0.01
            errors.append(abs(poisson - target))
        print(f"{size:8d}    {errors[0]:10.6g}    {errors[1]:10.6g}    {errors[2]:12.6g}")
        if previous is not None:
            assert errors[0] < 0.28 * previous[0]
        previous = errors
    assert errors[0] < min(errors[1:]) / 100


def check_nonlinear_spin_flow():
    """Exact product-state matrix element after full one-block evolution by m P^3/3."""
    x, p, time = 0.3, 0.65, 0.9
    expected = x + time * p**2
    print("One-block nonlinear flow, <X(t)> versus x + t p^2 =", expected)
    previous = None
    for m in (8, 16, 32, 64):
        capacity = m**3
        scale = np.sqrt(2/(capacity*m))
        rx, ry = np.sqrt(2*m/capacity) * np.array([x, p])
        rz = np.sqrt(1-rx**2-ry**2)
        count = np.arange(capacity)
        # For a raising operator about the y axis, the two single-cell
        # eigenvalues differ by one. The other R-1 cells have a binomial law.
        rest = count - (capacity-1)/2
        phase = time*m*scale**3*(rest**2 + 1/12)
        weights = binom.pmf(count, capacity-1, (1+ry)/2)
        assert abs(weights.sum() - 1) < 2e-10
        spin = (scale*capacity/2) * ((rz+1j*rx) * (weights @ np.exp(1j*phase))).imag
        error = abs(spin-expected)
        print(f"  m={m:2d}  R={capacity:6d}  <X(t)>={spin:.9f}  error={error:.8f}")
        if previous is not None:
            assert error < 0.65 * previous
        previous = error


def finite_spin_residual(m, cutoff):
    """One scalar-source square; every matrix product on the probe stays below cutoff."""
    size = cutoff + 1
    eye = sparse.eye(size, format="csr")
    lower = sparse.diags(np.sqrt(np.arange(1, size)), offsets=1, format="csr")
    tangent = sparse.kron(lower, eye, format="csr")
    normal = sparse.kron(eye, lower, format="csr")
    occupation = np.add.outer(np.arange(size), np.arange(size)).ravel()
    saturation = sparse.diags(np.sqrt(np.maximum(0, 1 - occupation / m**2)))
    g, b = 1 / np.sqrt(m), np.sqrt(m)

    def coordinates(a):
        return (a + a.T) / np.sqrt(2), (a - a.T) / (1j * np.sqrt(2))

    q, p = coordinates(tangent)
    qn, _ = coordinates(normal)
    source = (p @ p + 4 * q @ q) / 4
    cubic = -(qn @ source + source @ qn)
    state = np.zeros(size**2)
    state[2 * size] = 1
    n_normal = np.tile(np.arange(size), size)
    correction = np.divide(cubic @ state, 2 * n_normal, out=np.zeros_like(state, dtype=complex),
                           where=n_normal != 0)
    qr, pr = coordinates(saturation @ tangent)
    qnr, pnr = coordinates(saturation @ normal)
    slow = (pr @ pr + qr @ qr) / 2
    row = qnr - g * (pr @ pr + 4 * qr @ qr) / 4
    generator = slow + b * (row @ row + pnr @ pnr)

    def defect(v):
        return np.linalg.norm(generator @ v - (b + 2.5) * v)

    return np.array([defect(state), defect(state - g * correction)])


def check_dressing():
    print("Two-flavor scalar-source square, b=sqrt(m), R=m^2")
    print("       m       bare residual     dressed residual    sqrt(m) * dressed")
    for m in (16, 256, 4096, 65536):
        bare, dressed = finite_spin_residual(m, 10)
        assert np.allclose([bare, dressed], finite_spin_residual(m, 13), rtol=2e-11, atol=1e-12)
        assert 4 < bare < 9 and dressed < 65 / np.sqrt(m)
        print(f"{m:8d}     {bare:13.8f}     {dressed:15.8f}     {np.sqrt(m)*dressed:12.6f}")


if __name__ == "__main__":
    check_constraint_witness()
    check_vacuum_packet_energy()
    check_conformal_spinor()
    check_spinor_minimum()
    check_spin_operator_minimum()
    check_normal_exchange()
    check_geometric_bracket()
    check_nonlinear_spin_flow()
    check_dressing()
