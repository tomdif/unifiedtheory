"""Independent entropy and hopping-energy derivatives for a local occupation filter."""

import numpy as np
from scipy.fft import fftn, ifftn, next_fast_len

from tensor_weyl_ball_modular import PAULI, vacuum_symbol_fourier


def compressed_sign(radius, length, points, inside):
    # Zero padding makes the small-grid convolution exact on the digital ball.
    # Only displacements of length at most 2R in each direction can contribute.
    coefficients = []
    for matrix in vacuum_symbol_fourier(length):
        kernel = matrix[np.ix_(points % length, points % length, points % length)]
        kernel *= np.exp(1j*np.pi/length*points[:, None, None])
        valid = abs(points) <= 2*radius
        kernel *= valid[:, None, None]*valid[None, :, None]*valid[None, None, :]
        coefficients.append(fftn(kernel))
    sx, sy, sz = coefficients

    def apply(spinor):
        padded = np.zeros((2, *inside.shape), complex)
        padded[:, inside] = spinor
        up, down = fftn(padded, axes=(1, 2, 3))
        top = ifftn(sz*up + (sx-1j*sy)*down)
        bottom = ifftn((sx+1j*sy)*up - sz*down)
        return np.stack([top[inside], bottom[inside]])

    return apply


def check_filter(radius, length, order):
    side = next_fast_len(4*radius+1)
    points = np.rint(np.fft.fftfreq(side)*side).astype(int)
    x, y, z = points[:, None, None], points[None, :, None], points[None, None, :]
    squared_radius = x*x+y*y+z*z
    inside = squared_radius <= radius**2
    packet = squared_radius < (.85*radius)**2
    envelope = np.zeros(inside.shape, complex)
    envelope[packet] = np.exp(-1/(1-squared_radius[packet]/(.85*radius)**2))
    envelope *= np.exp(2j*x/radius)
    envelope /= np.linalg.norm(envelope)
    whole_mode = np.stack([envelope, envelope])/np.sqrt(2)
    hopping_mode = np.zeros_like(whole_mode)
    for direction, pauli in enumerate(PAULI):
        axis = direction+1
        derivative = (np.roll(whole_mode, -1, axis=axis) -
                      np.roll(whole_mode, 1, axis=axis))/(2j)
        hopping_mode += np.einsum('ij,jxyz->ixyz', pauli, derivative)
    assert np.linalg.norm(hopping_mode[:, ~inside]) < 1e-13
    mode, hopping_mode = whole_mode[:, inside], hopping_mode[:, inside]
    signed = compressed_sign(radius, length, points, inside)
    sign_mode = signed(mode)
    sign_hopping = signed(hopping_mode)
    weight = np.pi*(radius**2-squared_radius[inside])/radius
    energy_slope = np.sum(weight*(mode.conj()*hopping_mode-sign_mode.conj()*sign_hopping)).real/4

    # g((1-x)/2)=T_1(x)/6 - sum_{odd j>=3} 2 T_j(x)/(j(j²-4)).
    # On [-1,1] the discarded absolute coefficient sum is exactly 1/(2n(n+2)).
    assert order > 0 and order % 2 == 1
    previous, current = mode, sign_mode
    entropy_slope = np.vdot(mode, current).real/6
    for j in range(2, order+1):
        previous, current = current, 2*signed(current)-previous
        if j % 2:
            entropy_slope -= 2*np.vdot(mode, current).real/(j*(j*j-4))
    truncation_bound = 1/(2*order*(order+2))
    return entropy_slope, energy_slope, truncation_bound


if __name__ == '__main__':
    for radius, side in ((8, 96), (12, 144), (16, 160), (20, 192), (24, 192)):
        entropy, energy, error = check_filter(radius, side, 101)
        print(f'radius {radius}, torus {side}, entropy {entropy:.9f} ± {error:.2g}, '
              f'independent weighted energy {energy:.9f}')
        assert entropy > error and energy > 0
        if radius >= 12:
            assert abs(entropy-energy) < .00035+error
