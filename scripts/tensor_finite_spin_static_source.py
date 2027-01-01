"""Static sources in native collective lowering constraints at finite capacity."""
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

from fast_penalty_dynamics_audit import thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def lowest(matrix):
    v0 = np.random.default_rng(148).normal(size=matrix.shape[0])
    val, vec = eigsh(matrix, k=1, which="SA", v0=v0, tol=3e-11)
    assert np.linalg.norm(matrix @ vec[:, 0] - val[0]*vec[:, 0]) < 1e-6
    return val[0]


def thin_carrier(capacity):
    rows = thin_carrier_constraint()
    states, lowering = finite_operators(12, 6, capacity, 2*capacity)
    eye = sp.eye(len(states), format="csr")
    zero = 0 * eye
    def combination(weights, matrices):
        return sum((w * mat for w, mat in zip(weights, matrices) if w), zero)
    q = [(a + a.T) / np.sqrt(2) for a in lowering]
    ip = [(a - a.T) / np.sqrt(2) for a in lowering]
    r = .4
    slow = sum((r/2*(x@x) - .5*(y@y) for x, y in zip(q, ip)), zero)
    for i in range(6):
        difference = q[i] - q[i+6]
        slow += difference @ difference
    numbers = np.asarray([(sum(n[:6]), sum(n[6:])) for n in states])
    slow += sp.diags((r*(5*numbers/(2*capacity)+numbers**3/capacity**2)).sum(axis=1))
    # Zero-mean real standing profiles in the local Frobenius chart.
    wave = np.array([1., -1.]) / np.sqrt(2)
    qn = np.kron(wave, [-.16, 0, -.16, 0, 0, 0])
    pn = np.kron(wave, [0, 0, 0, 0, .19, 0])
    drive = np.kron(wave, [.54, .36, .18, 0, 0, 0])
    projection = np.eye(12) - la.pinv(rows) @ rows
    np.testing.assert_allclose(projection @ (qn+1j*pn), 0, atol=1e-13)
    eta = rows @ (qn+1j*pn) / np.sqrt(2)
    constraints = [combination(row, lowering) for row in rows]
    base = slow + capacity**2 * sum((a.T@a for a in constraints), zero)
    source = base + combination(drive, q) + (capacity**2*np.vdot(eta, eta).real)*eye
    for z, a in zip(eta, constraints):
        source = source - capacity**2*(z*a.T + z.conjugate()*a)
    shifted = [a-z*eye for a, z in zip(constraints, eta)]
    vector = np.random.default_rng(735).normal(size=len(states))
    vector /= np.linalg.norm(vector)
    direct = (vector @ (slow + combination(drive, q)) @ vector
              + capacity**2 * sum(np.linalg.norm(a@vector)**2 for a in shifted))
    np.testing.assert_allclose(np.vdot(vector,source@vector), direct, atol=2e-12)
    measured = lowest(source) - lowest(base)
    stiffness = np.kron([[r+2, -2], [-2, r+2]], np.eye(6))
    tangential = projection @ drive
    target = (pn@pn+qn@stiffness@qn)/2 + drive@qn - tangential@la.solve(stiffness,tangential)/2
    print(f"Full 1x2x1 six-channel spin: R={capacity}, dim={len(states)}, "
          f"energy shift {measured:.8f}, limiting shift {target:.8f}")
    return abs(measured-target)


def one_mode():
    # An exactly soluble-to-diagonalize single active collective channel, including
    # the original isotropic guard with the five spectator channels kept empty.
    qn, pn, drive = -.38, .26, .41
    z = (qn+1j*pn)/np.sqrt(2)
    target = abs(z)**2 + drive*qn
    errors = []
    for capacity in (8, 32, 128, 256):
        n = np.arange(capacity+1, dtype=float)
        b = np.sqrt(n[1:]*(1-(n[1:]-1)/capacity))
        # For isotropic slow wave and the native guard the occupation-dependent
        # slow energy is n - n²/R + n³/R². Its vacuum constant cancels.
        slow = n - n**2/capacity + n**3/capacity**2
        diag = slow + capacity**2 * (np.r_[0., b**2] + abs(z)**2)
        off = abs((drive/np.sqrt(2)-capacity**2*z.conjugate())*b)
        val = la.eigvalsh_tridiagonal(diag, off, select="i", select_range=(0,0))[0]
        errors.append(abs(val-target))
        print(f"One collective channel: R={capacity}, shift {val:.8f}, limit {target:.8f}")
    assert errors[-1] < errors[0] / 12


def cyclic_displacement():
    """Exact rotating-frame propagator of a native collective lowering mode."""
    radius, angular_speed = .45, 1.3
    period = 2*np.pi/angular_speed
    geometric_phase = -2*np.pi*radius**2
    dynamical_phase = -period*radius**2
    predicted = np.exp(1j*(dynamical_phase+geometric_phase))
    errors = []
    for capacity in (16, 64, 256):
        n = np.arange(capacity+1, dtype=float)
        b = np.sqrt(n[1:]*(1-(n[1:]-1)/capacity))
        slow = n-n**2/capacity+n**3/capacity**2
        diag = slow+capacity**2*(np.r_[0., b**2]+radius**2)
        off = -capacity**2 * radius * b
        _, vacuum = la.eigh_tridiagonal(diag, off, select="i", select_range=(0,0))
        initial = vacuum[:,0]
        # H(t)=exp(iνNt)H(0)exp(−iνNt); exp(iνNT) is exactly the identity.
        energies, vectors = la.eigh_tridiagonal(diag+angular_speed*n, off)
        final = vectors @ (np.exp(-1j*period*energies) * (vectors.T @ initial))
        errors.append(np.linalg.norm(final - predicted*initial))
        omitted = np.linalg.norm(final - np.exp(1j*dynamical_phase)*initial)
        print(f"Native cyclic displacement: R={capacity}, norm error {errors[-1]:.7f}, "
              f"error omitting Berry phase {omitted:.7f}")
    assert errors[-1] < errors[0] / 10
    assert omitted > 1.


if __name__ == "__main__":
    for cap in (1, 2, 3):
        thin_carrier(cap)
    one_mode()
    cyclic_displacement()
