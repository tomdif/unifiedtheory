"""Endpoint alias and coherent two-layer comparison for the vacuum impulse Hamiltonian."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh_tridiagonal, expm

from tensor_spin_interval_readout import PAULI


def propagate(generator, initial, max_step):
    def derivative(t, flat):
        return (-1j*generator(t) @ flat.reshape(initial.shape)).ravel()

    solution = solve_ivp(derivative, (0., 1.), initial.astype(complex).ravel(),
                         method="DOP853", rtol=3e-12, atol=2e-14, max_step=max_step)
    assert solution.success
    return solution.y[:, -1].reshape(initial.shape)


def transfer(first, second, mixing, max_step):
    dimension = len(first(0.))
    identity = np.eye(dimension)
    coupling = mixing*identity
    initial = np.vstack((identity, np.zeros_like(identity)))

    def generator(t):
        return np.block([[first(t), coupling], [coupling, second(t)]])

    columns = propagate(generator, initial, max_step)
    assert np.max(abs(columns.conj().T @ columns - identity)) < 1e-11
    return np.linalg.norm(columns[dimension:], "fro")**2/dimension


def check():
    axis = np.array([.47, -.69, .24])
    hop = np.einsum("i,ijk->jk", axis, PAULI)
    baseline = lambda t: hop
    mixing = .68
    ceiling = np.sin(mixing)**2
    assert abs(transfer(baseline, baseline, mixing, 1/16)-ceiling) < 4e-13
    losses = []
    errors = []
    for cycles in [1, 2, 4, 8]:
        def wavy(t):
            return (1+.4*np.sin(2*np.pi*cycles*t)**3)*hop

        step = 1/(12*cycles)
        end = propagate(wavy, np.eye(2), step)
        errors.append(np.max(abs(end-expm(-1j*hop))))
        losses.append(ceiling-transfer(wavy, baseline, mixing, step))
    assert max(errors) < 2e-11 and min(losses) > 1e-7
    print("Uncoupled endpoint errors", np.array(errors))
    print("Coherent transfer deficits for 1, 2, 4, 8 hidden cycles", np.array(losses))

    # Specify genuinely noncommuting histories with identical uncoupled endpoints.
    # second(t) generates V(t)=W(t)U(t); W(0)=W(1)=I.
    def first(t):
        return hop + .3*t*PAULI[0]

    def second(t):
        angle = .43*np.sin(np.pi*t)**2
        rate = .43*np.pi*np.sin(2*np.pi*t)
        rotation = np.cos(angle)*np.eye(2) - 1j*np.sin(angle)*PAULI[1]
        return rate*PAULI[1] + rotation @ first(t) @ rotation.conj().T

    u = propagate(first, np.eye(2), 1/24)
    v = propagate(second, np.eye(2), 1/24)
    assert np.linalg.norm(u-v) < 2e-12
    deficit = ceiling-transfer(first, second, mixing, 1/24)
    assert deficit > 1e-3 and abs(ceiling-transfer(second, second, mixing, 1/24)) < 1e-12
    print(f"Noncommuting endpoint discrepancy {np.linalg.norm(u-v):.3g}, transfer deficit {deficit:.8f}")

    # Independent quadrature of the zero-coupling loss from the path V(t)^*U(t).
    nodes, weights = np.polynomial.legendre.leggauss(40)
    t = (1+nodes)/2
    angles = .43*np.sin(np.pi*t)**2
    # Here a new pair is chosen with first=0 and second=W's generator.
    overlap = (weights/2) @ np.exp(1j*angles)
    variance = 1-abs(overlap)**2
    small = .002
    observed = 1-transfer(lambda t: 0*hop, lambda t: .43*np.pi*np.sin(2*np.pi*t)*PAULI[1],
                          small, 1/24)/small**2
    assert abs(variance-observed) < 2e-6
    print(f"Weak-coupling path variance {variance:.8f}, transfer estimate {observed:.8f}")


def register_sum_rule():
    """Compare the exact spectral first moment with the microscopic transfer budget."""
    residue, frequency = .8, 1.3
    canonical, bounded = [], []
    for step in (.25, .125, .0625):
        q = np.arange(-round(6/step), round(6/step)+1)*step
        potential = frequency**2*q*q/(2*residue)
        for hop, observed in [(1., bounded), (residue/(2*step**2), canonical)]:
            energies, vectors = eigh_tridiagonal(potential+2*hop, -hop*np.ones(len(q)-1))
            vacuum = vectors[:, 0]
            amplitudes = vectors.T @ (q*vacuum)
            first_moment = (energies-energies[0]) @ abs(amplitudes)**2
            transfer = 2*hop*step**2*(vacuum[:-1] @ vacuum[1:])
            np.testing.assert_allclose(2*first_moment, transfer, atol=1e-12)
            assert transfer <= 2*hop*step**2+1e-12
            observed.append(2*first_moment)
    assert bounded[-1] < .008 and abs(canonical[-1]-residue) < .002
    print("Double spectral moments with bounded transfer", np.array(bounded))
    print("Double spectral moments with canonical transfer", np.array(canonical))


if __name__ == "__main__":
    check()
    register_sum_rule()
