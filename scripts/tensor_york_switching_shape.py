"""Test when geometry-controlled scalar clocks fail as a homogeneous shape starts moving."""
import numpy as np

from tensor_york_quantum_coframe import ScalarClocks


def clock_charges(spring):
    clocks = ScalarClocks(3, spring)
    index = clocks.index[(1,1,0)]
    charges = []
    for axis in np.eye(3, dtype=int)[:2]:
        plus, minus = clocks.fourier_clock(axis), clocks.fourier_clock(-axis)
        # [cos,sin]/i = [exp(ix),exp(-ix)]/2 on these field-mode matrices.
        charges.append(((plus @ minus - minus @ plus)[index,index]/2).real)
    return np.array(charges)


def main():
    springs = np.array([[.5,2.,1.],[2.,.5,1.]])
    by_shape = np.array([clock_charges(spring) for spring in springs])
    np.testing.assert_allclose(by_shape, springs[:,:2], atol=1e-12)
    print("two zero-mean clock-loop charges by quantum shape sector", by_shape.tolist())

    # Independent position-space matrix element on normalized one-particle
    # states. Only the difference of gradient bilinears matters for the flip.
    # The two orderings of the quantum fields cancel the energy's overall 1/2.
    k = np.array([1., 2.])
    frequency = np.sqrt(1+k**2)
    x = np.arange(19)*2*np.pi/19
    modes = np.exp(1j*x[:,None]*k)/np.sqrt(2*frequency)
    derivatives = 1j*k*modes
    cosine_stiffness = derivatives.conj().T @ (np.cos(x)[:,None]*derivatives)/len(x)
    perturbed = np.zeros((4,4), dtype=complex)
    for sector, spring in enumerate(springs):
        block = slice(2*sector,2*sector+2)
        perturbed[block,block] = spring[0]*cosine_stiffness
    # Set the shape transition gain to one. The uniform material Hamiltonian
    # and all omitted common cosine energies have zero contribution to this
    # shape-changing commutator block, including through modes outside the test window.
    transition = np.kron(np.array([[1.,-1.],[-1.,1.]]), np.eye(2))
    mixed = (transition @ perturbed-perturbed @ transition)/1j
    amplitude = abs(mixed[3,0])
    expected = 3/(4*10**.25)
    np.testing.assert_allclose(amplitude, expected, atol=1e-14)
    print(f"uniform/cosine clock loop flips shape and mode, "
          f"amplitude {amplitude:.10f}; conditional spatial translation 0")


if __name__ == "__main__":
    main()
