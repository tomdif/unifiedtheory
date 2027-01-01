"""Spin-wave energy, compact tensor kicks, and a compensated exterior mass reading."""

from math import comb

import numpy as np
from scipy.linalg import null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


def check_native_projector():
    symbols, _ = stencil_symbols()
    symbol = symbol_functions(symbols)
    rng = np.random.default_rng(4843)
    worst = 0.
    for k in rng.uniform(-2.8, 2.8, (30, 3)):
        _, _, c, gram = symbol(k)
        kernel = null_space(c)
        v = 2*np.sin(k/2)
        ell = v@v
        ident = np.eye(6)
        local = (gram-2*ell*ident) @ (gram-4*ell*ident) @ (gram-2*ell**2*ident)
        projector = -local/(16*ell**4)
        trace = np.r_[np.exp(1j*k), np.zeros(3)]
        error = max(np.linalg.norm(projector-kernel@kernel.conj().T),
                    np.linalg.norm(projector@trace))
        worst = max(worst,error)
        expected_xx = .5*((v[1:]@v[1:])/ell)**2
        np.testing.assert_allclose(np.linalg.norm(projector[:,0])**2, expected_xx, atol=3e-13)
        inverse_trace = np.linalg.pinv(c.conj().T) @ trace
        np.testing.assert_allclose(np.vdot(inverse_trace, inverse_trace).real,
                                   1/(4*ell) + 1/ell**2, rtol=1e-12)
    assert worst < 3e-12
    print(f"native stencil: projector and compensated-trace residual {worst:.2g}")


def soft_frequency_bound(width, length, convolutions=12):
    # Separable B-spline envelope; the TT projection squared contributes
    # ell^6 (ell_y+ell_z)^2. Polynomial moments avoid a three-dimensional FFT.
    momenta = 2*np.pi*np.fft.fftfreq(length)
    ell = (2*np.sin(momenta/2))**2
    box = np.sinc(width*momenta/(2*np.pi))/np.sinc(momenta/(2*np.pi))
    weight = box**(2*convolutions)
    moments = [np.dot(weight,ell**n) for n in range(10)]
    def contracted(n):
        value = 0.
        for i in range(n+1):
            # Expand (ell_x+(ell_y+ell_z))^n before the extra transverse factor.
            power = n-i+2
            transverse = sum(comb(power,j)*moments[j]*moments[power-j]
                             for j in range(power+1))
            value += comb(n,i)*moments[i]*transverse
        return value
    return np.sqrt(length**-4 + contracted(7)/contracted(6))


def check_localized_energy():
    rates = []
    for width in (4, 8, 16, 32, 64):
        length = 16*width**2
        assert 12*(width-1)+16 < length/2
        rates.append(soft_frequency_bound(width,length))
    assert 1.9 < rates[-2]/rates[-1] < 2.1
    print(f"compact momentum kick of energy 1/2: energy variance bounded by "
          f"{rates[0]/2:.5f} -> {rates[-1]/2:.5f} as width goes from 4 to 64")


def check_exterior_trace():
    signals, variances = [], []
    for radius in (20, 40, 80, 160, 320):
        side = radius//10
        grid = np.arange(-side,side+1)
        dx,dy,dz = np.ix_(grid,grid,grid)
        s1 = np.sqrt((radius+dx)**2 + dy**2 + dz**2)
        s2 = np.sqrt((2*radius+dx)**2 + dy**2 + dz**2)
        # Linear conformal metric trace for G M = 1. The native normal
        # oscillator variance is half the squared Frobenius smearing.
        signals.append(6*radius*np.mean(1/s1-1/s2))
        variances.append(3*radius**2/(len(grid)**3))
    assert 2.99 < signals[-1] < 3.01 and variances[-1] < variances[0]/8
    print(f"exterior boxes: GR signal for unit GM {signals[-1]:.6f}, "
          f"reference normal variance {variances[0]:.4f} -> {variances[-1]:.4f}")


if __name__ == "__main__":
    check_native_projector()
    check_localized_energy()
    check_exterior_trace()
