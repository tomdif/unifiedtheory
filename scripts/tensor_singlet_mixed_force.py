"""Real oscillator acceleration and filtered hopping stress in a filled triangle."""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator, eigsh


HOP = -np.array([[0., .8, .68], [.8, 0., 1.05], [.68, 1.05, 0.]])
BETA = np.array([1.3, .7, .15])
MASSES = np.array([1.2, 1.5, .9])
PRODUCT = 1.6
OMEGA = PRODUCT/MASSES
FILTER = np.array([.93, .21, 0.])
FILTER /= np.linalg.norm(FILTER)


def bare_slope():
    eigenvalues, states = eigh(HOP)
    assert eigenvalues[0] < 0 < eigenvalues[1]
    mode = states[:, 0]
    weighted = HOP*(BETA[:, None]+BETA[None, :])/2
    p_mode = FILTER*np.dot(FILTER, mode)
    return np.dot(p_mode-mode*np.dot(mode, p_mode), weighted @ mode)


def oscillator_data(cutoff):
    upper = np.diag(np.sqrt(np.arange(1, cutoff)/(2*PRODUCT)), k=1)
    position, basis = eigh(upper + upper.T)
    # The usual harmonic oscillator compressed to its first cutoff levels.
    oscillator = (basis.T*(np.arange(cutoff)+.5)) @ basis
    return np.stack(np.meshgrid(position, position, position, indexing="ij"), axis=-1), (
        oscillator, basis[0])


def exact_responses(cutoff, coupling, finite_difference=False, frequency_scale=1.):
    position, (oscillator, gaussian) = oscillator_data(cutoff)
    shape = position.shape
    dimension = position.size
    scale = 1-coupling*np.tanh(position)
    slope = BETA/np.cosh(position)**2
    masses, frequencies = MASSES/frequency_scale, OMEGA*frequency_scale
    q = (position @ (BETA*masses))[..., None]
    restoring = (position @ (BETA*masses*frequencies**2))[..., None]

    def hamiltonian(psi):
        out = scale*((scale*psi) @ HOP)
        for i in range(3):
            contracted = np.tensordot(oscillator, psi, axes=(1, i))
            out += frequencies[i]*np.moveaxis(contracted, 0, i)
        return out

    def physical_force(psi):
        return coupling*(slope*((scale*psi) @ HOP) + scale*((slope*psi) @ HOP))

    op = LinearOperator((dimension, dimension),
                        matvec=lambda v: hamiltonian(v.reshape(shape)).ravel(), dtype=float)
    guess = np.einsum("i,j,k,l->ijkl", gaussian, gaussian, gaussian, eigh(HOP)[1][:, 0])
    es, vs = eigsh(op, k=1, which="SA", v0=guess.ravel(), tol=2e-13)
    energy, ground = es[0], vs[:, 0].reshape(shape)

    def shifted(psi):
        return hamiltonian(psi)-energy*psi

    def inner(a, b):
        return np.vdot(a, b).real

    assert np.linalg.norm(shifted(ground)) < 4e-10
    filtered = ((ground @ FILTER)[..., None])*FILTER
    tangent = filtered - inner(ground, filtered)*ground
    # Exactly the derivative at eta=0 for exp(eta n_f/2) and normalization.
    potential_result = inner(tangent, physical_force(ground))
    acceleration = -inner(tangent, shifted(shifted(q*ground)))
    restoring_result = inner(tangent, restoring*ground)
    nested_result = acceleration + restoring_result
    if finite_difference:
        def reading(eta):
            state = ground + np.expm1(eta/2)*filtered
            state = state/np.linalg.norm(state)
            first = shifted(state)
            return (2*inner(first, q*first)-2*inner(shifted(first), q*state)
                    + inner(state, restoring*state))
        delta = 4e-4
        central = (reading(delta)-reading(-delta))/(2*delta)
        assert abs(central-nested_result) < 2e-8
    return np.array([potential_result, nested_result, acceleration, restoring_result])


def main():
    bare = bare_slope()
    coefficient = quad(lambda u: np.sqrt(PRODUCT/np.pi)*np.exp(-PRODUCT*u*u)
                       / np.cosh(u)**2, -10, 10, epsabs=1e-14)[0]
    # traceless real three-site one-body h: two-particle dGamma(h) is
    # unitarily equivalent to -h^T. Uniform perturbation is controlled
    # in every Fock sector, including unoccupied and fully occupied.
    eigenvalues = eigh(HOP, eigvals_only=True)
    gap = min(-eigenvalues[0], eigenvalues[1], min(OMEGA))
    assert 2*(2*.08+.08**2)*max(abs(eigenvalues)) < gap
    print(f"Uncoupled weighted hopping slope {bare:.10f}; oscillator c={coefficient:.10f}")
    fixed_coupling = .08
    for cutoff in (6, 10, 16):
        vals = exact_responses(cutoff, fixed_coupling, finite_difference=(cutoff == 10))
        vals /= 2*fixed_coupling*coefficient
        print(f"oscillator cutoff {cutoff:2d}: potential force {vals[0]:+.10f}, "
              f"nested force {vals[1]:+.10f}, difference {vals[1]-vals[0]:+.2e}")
    assert abs(vals[1]-vals[0]) < 2e-6
    results = []
    for coupling in (.08, .04, .02):
        vals = exact_responses(16, coupling) / (2*coupling*coefficient)
        results.append(vals[1])
        print(f"lambda {coupling:.2f}: acceleration {vals[2]:+.10f}, "
              f"restoring {vals[3]:+.10f}, sum {vals[1]:+.10f}")
    errors = abs(np.array(results)-bare)
    assert errors[-1] < 8e-5 and np.all(errors[1:] < .32*errors[:-1])
    reverse = exact_responses(10, -.08) / (-2*.08*coefficient)
    forward = exact_responses(10, .08) / (2*.08*coefficient)
    np.testing.assert_allclose(reverse, forward, atol=2.e-9)
    # A distinct limit allows fixed matter-oscillator coupling. Taking
    # OMEGA up and MASSES down keeps the Hermite coordinate grid and c fixed.
    fixed = .6
    matter_bound = (1+fixed)**2*max(abs(eigenvalues))
    # Schur complement at energies below the bare sea trial value.
    correction = matter_bound**2/(64*min(OMEGA)-matter_bound-eigenvalues[0])
    assert correction < min(-eigenvalues[0], eigenvalues[1])
    errors = []
    for scale in (64, 128, 256):
        vals = exact_responses(16, fixed, frequency_scale=scale)/(2*fixed*coefficient)
        errors.append(abs(vals[1]-bare))
        print(f"lambda {fixed:.1f}, frequency scale {scale:3d}: nested force {vals[1]:+.10f}")
    assert np.all(np.array(errors[1:]) < .58*np.array(errors[:-1]))


if __name__ == "__main__":
    main()
