"""Curved spatial pinching, positive-particle heat coefficients and physical-time inertia."""
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh


PAULI = (np.array([[0, 1], [1, 0]]),
         np.array([[0, -1j], [1j, 0]]),
         np.diag([1, -1]))


def curved_operators(amplitude, sizes=(3, 3, 5)):
    """Unit-density slice ds²=e^(2f)dx²+e^(-2f)dy²+dz² with f=amplitude*sin(z)."""
    sites = int(np.prod(sizes))
    z = np.indices(sizes)[2].reshape(-1)*2*np.pi/sizes[2]
    coframe = (np.exp(-amplitude*np.sin(z)), np.exp(amplitude*np.sin(z)),
               np.ones(sites))
    spin = np.zeros((2*sites, 2*sites), dtype=complex)
    scalar = np.zeros((sites, sites))
    for axis, n in enumerate(sizes):
        shift = np.roll(np.eye(n), -1, axis=0)
        factors = [np.eye(size) for size in sizes]
        factors[axis] = (shift-shift.T)*n/(4j*np.pi)
        momentum = np.kron(np.kron(factors[0], factors[1]), factors[2])
        velocity = coframe[axis]
        spin += np.kron(PAULI[axis], (velocity[:, None]+velocity[None, :])*momentum/2)
        scalar += (momentum.conj().T@(velocity[:, None]**2*momentum)).real
    return spin, scalar


def split_check(first, second, mass):
    a, ka = first
    b, kb = second
    coupling = mass*np.eye(len(a))
    full = eigvalsh(np.block([[a, coupling], [coupling, -b]]))
    # The finite Weyl matrices are traceless. Fill all negative levels.
    boson = sum(np.sqrt(eigvalsh(k)+mass**2).sum() for k in (ka, kb))
    direct = boson + full[full < 0].sum()
    spin_trace = sum(np.hypot(eigvalsh(d), mass).sum() for d in (a, b))
    separate = boson-spin_trace/2
    lock = (spin_trace-np.abs(full).sum())/2
    lower = mass**2*np.linalg.norm(a-b, 'fro')**2/(8*np.max(np.abs(full))**3)
    np.testing.assert_allclose(direct, separate+lock, atol=2e-12, rtol=0)
    assert lock >= lower-1e-12
    return separate, lock, lower


def main():
    a, b = curved_operators(.17), curved_operators(-.08)
    for mass in (1., np.sqrt(3.)):
        common, zero, bound = split_check(a, a, mass)
        assert abs(zero) < 1e-12 and bound == 0
        separate, lock, lower = split_check(a, b, mass)
        print(f"m={mass:.6f} common E={common:+.7f}, relative lock={lock:.7f}, "
              f"lower bound={lower:.7f}, split base={separate:+.7f}")

    # Columns are real scalar, massive Dirac and massive Proca multiplicities.
    counts = np.array([[4, 1, 0], [0, 6, 8], [4, 1, 0]])
    np.testing.assert_allclose(counts@np.array([.5, -2., 1.5]), 0)
    weights = counts@np.array([1/12, 1/6, -1/4])
    np.testing.assert_allclose(weights, [.5, -1., .5])
    x = np.arange(1, 4)
    assert abs(weights.sum()) < 1e-14 and abs(weights@x) < 1e-14
    proper_time = quad(lambda s: .5*np.exp(-s)*(-np.expm1(-s)/s)**2, 0, np.inf)[0]
    coefficient = proper_time/(4*np.pi)**2
    np.testing.assert_allclose(proper_time, weights@(x*np.log(x)), atol=1e-12)
    print(f"Covariantly matched Einstein coefficient / M² = {coefficient:.10f}")

    def scalar_inertia(cutoff, mass):
        def density(k):
            omega = np.hypot(k, mass)
            return k**2*(3-(k/omega)**2)**2/(16*np.pi**2*omega)
        return quad(density, 0, cutoff)[0]

    for cutoff in (10., 100., 1000.):
        inertia = 4*sum(scalar_inertia(cutoff, mass) for mass in (1., np.sqrt(3.)))
        print(f"cutoff={cutoff:g}, eight-scalar inertia / cutoff² = "
              f"{inertia/cutoff**2:.8f}")
    np.testing.assert_allclose(inertia/cutoff**2, 1/np.pi**2, rtol=3e-5)


if __name__ == "__main__":
    main()
