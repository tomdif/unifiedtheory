"""Homogeneous Hodge vacuum inertia and the two-reading lapse constraint."""
import numpy as np
from scipy import sparse
from scipy.integrate import quad
from scipy.sparse.linalg import eigsh


MULTIPLICITY = 3*np.array([1, 3, 3, 1])
MASS_SQUARED = np.arange(1, 5)


def spectral_mode(k, m):
    omega = np.hypot(k, m)
    h = np.array([[-m, k], [k, m]])
    force = np.array([[0., -k], [-k, 0.]])
    levels, vectors = np.linalg.eigh(h)
    matrix_element = vectors[:, 1] @ force @ vectors[:, 0]
    fermion = 2*abs(matrix_element)**2/(levels[1]-levels[0])**3
    # Q^2 connects the ground oscillator only to level two.
    pair_element = -k*k*np.sqrt(2)/(2*omega)
    boson_pair = 4*pair_element**2/(2*omega)**3
    np.testing.assert_allclose(boson_pair+fermion, k*k/(4*omega**3))


def spherical_inertia(cutoff):
    mass = np.sqrt(MASS_SQUARED)
    omega = np.hypot(cutoff, mass)
    primitive = cutoff*omega/2+mass**2*cutoff/omega-1.5*mass**2*np.arcsinh(cutoff/mass)
    return MULTIPLICITY @ primitive/(8*np.pi**2)


def analytic_tests():
    for m in np.sqrt(MASS_SQUARED):
        for k in (0., .2, 1.4, 9.):
            spectral_mode(k, m)
    for cutoff in (2., 13., 300.):
        numerical = quad(lambda p: np.sum(MULTIPLICITY*p**4/(MASS_SQUARED+p*p)**1.5)
                          /(8*np.pi**2), 0., cutoff)[0]
        np.testing.assert_allclose(numerical, spherical_inertia(cutoff), rtol=2e-12)
    leading = 3/(2*np.pi**2)
    log_coeff = -45/(4*np.pi**2)
    def subleading(cutoff):
        return spherical_inertia(cutoff)-leading*cutoff**2
    measured = (subleading(2.e3)-subleading(1.e3))/np.log(2.)
    np.testing.assert_allclose(measured, log_coeff, rtol=8e-6)
    heat_integral = quad(lambda t: np.exp(-t)*(-np.expm1(-t))**3/t**2, 0., np.inf)[0]
    np.testing.assert_allclose(heat_integral, 9*np.log(3)-14*np.log(2))
    print(f'spherical positive-inertia log slope {measured:.8f}, predicted {log_coeff:.8f}')


def oscillator_matrix(reference, frequency, cutoff):
    number = sparse.diags(np.arange(cutoff)+.5)
    lowering = sparse.diags(np.sqrt(np.arange(1, cutoff)), offsets=1)
    pair = lowering @ lowering
    return ((reference**2+frequency**2)/(2*reference)*number
            +(frequency**2-reference**2)/(4*reference)*(pair+pair.T))


def constraint_test():
    m, k1, k2, tau = .8, .5, 2.1, .7
    o1, o2 = np.hypot(m, k1), np.hypot(m, k2)
    s = 2*np.sqrt(o1*o2)/(o1+o2)*np.sqrt((1+(m*m+k1*k2)/(o1*o2))/2)
    gap = min(o1, o2)
    bound = (tau+gap-np.sqrt((tau-gap)**2+2*tau*gap*(1+s)))/2
    assert bound > 0
    measured = []
    for cutoff in (12, 16, 20):
        eye = sparse.eye(cutoff, format="csr")
        halves = []
        for k, omega in [(k1,o1),(k2,o2)]:
            b = oscillator_matrix(o1, omega, cutoff)
            oscillator = sparse.kron(b, eye)+sparse.kron(eye, b)
            fermion = sparse.csr_matrix([[-m, k], [k, m]])
            halves.append(sparse.kron(oscillator, sparse.eye(2))
                          +sparse.kron(sparse.eye(cutoff**2), fermion))
        kinetic = tau/2*sparse.csr_matrix([[1., -1.], [-1., 1.]])
        constraint = sparse.kron(kinetic, sparse.eye(2*cutoff**2))+sparse.block_diag(halves)
        initial = np.random.default_rng(502).normal(size=constraint.shape[0])
        measured.append(eigsh(constraint, k=1, which='SA', return_eigenvectors=False,
                              v0=initial, tol=2e-12)[0])
    assert min(measured) > bound
    assert 0 < measured[-2]-measured[-1] < 1e-5
    print('two-site constraint: exact lower bound', round(bound, 8),
          'Galerkin eigenvalues', np.round(measured, 8))


if __name__ == '__main__':
    analytic_tests()
    constraint_test()
