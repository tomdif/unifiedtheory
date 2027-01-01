"""Check the lapse commutator of the Weyl hopping with an inhomogeneous triad."""
import numpy as np
from tensor_weyl_ball_modular import PAULI


def measure(size):
    spacing = 2*np.pi/size
    x, y = np.meshgrid(spacing*np.arange(size), spacing*np.arange(size), indexing="ij")
    frame = np.broadcast_to(np.eye(3), (size, size, 3, 3)).copy()
    # frame[..., i, :] is the Pauli vector on coordinate link i.
    frame[..., 0, 0] += .19*np.sin(x+y)
    frame[..., 0, 2] += .14*np.cos(y)
    frame[..., 1, 0] += .11*np.sin(x-y)
    frame[..., 1, 1] += .07*np.sin(2*x)
    frame[..., 2, 1] += .08*np.cos(y)
    matrices = np.einsum("...ic,cst->...ist", frame, PAULI)
    metric = np.einsum("...ic,...jc->...ij", frame, frame)
    N = 1+.26*np.sin(x)+.17*np.cos(y)
    M = .83+.31*np.sin(x+y)-.12*np.cos(2*y)
    psi = np.stack((np.exp(1j*(x+2*y)), (.5+.3j)*np.exp(1j*(2*x-y))), axis=-1)
    kz = 1

    def spectral(values, axis):
        if axis == 2:
            return np.zeros_like(values)
        modes = np.fft.fftfreq(size, d=1/size).reshape(
            tuple(size if c == axis else 1 for c in range(values.ndim)))
        derivative = np.fft.ifft(1j*modes*np.fft.fft(values, axis=axis), axis=axis)
        return derivative if np.iscomplexobj(values) else derivative.real

    def central(spinor, axis):
        if axis == 2:
            return 1j*np.sin(kz*spacing)/spacing*spinor
        return (np.roll(spinor, -1, axis)-np.roll(spinor, 1, axis))/(2*spacing)

    def apply(matrix, vector):
        return np.einsum("...st,...t->...s", matrix, vector)

    def hopping(vector):
        result = np.zeros_like(vector)
        for i in range(3):
            A = matrices[..., i, :, :]
            result += apply(A, central(vector, i))+central(apply(A, vector), i)
        return -.5j*result

    def lapse(profile, vector):
        return (profile[..., None]*hopping(vector)+hopping(profile[..., None]*vector))/2

    measured = lapse(N, lapse(M, psi))-lapse(M, lapse(N, psi))
    dN = np.stack([spectral(N, i) for i in range(3)], axis=-1)
    dM = np.stack([spectral(M, i) for i in range(3)], axis=-1)
    covector = N[..., None]*dM-M[..., None]*dN
    velocity = np.einsum("...ij,...j->...i", metric, covector)
    target = -.5*sum(spectral(velocity[..., i], i) for i in range(3))[..., None]*psi
    target -= sum(velocity[..., i, None]*(spectral(psi, i) if i<2 else 1j*kz*psi)
                  for i in range(3))
    def to_pauli(v):
        return np.einsum("...i,...ic->...c", v, frame)
    rotation = np.cross(to_pauli(dN), to_pauli(dM))
    for i in range(3):
        for j in range(3):
            rotation += covector[..., j, None]*np.cross(
                frame[..., i, :], spectral(frame[..., j, :], i))
    spin = -.5j*apply(np.einsum("...c,cst->...st", rotation, PAULI), psi)
    full_error = np.max(abs(measured-target-spin))
    omitted_rotation_error = np.max(abs(measured-target))
    print(f"L={size:3d}  full error {full_error:.8g}  omitted spin {omitted_rotation_error:.8g}")
    return full_error, omitted_rotation_error


if __name__ == "__main__":
    results = [measure(n) for n in (24, 48, 96, 192, 384)]
    assert all(3.6 < old[0]/new[0] < 4.1 for old, new in zip(results, results[1:]))
    assert results[-1][0] < .004 and results[-1][1] > .04
