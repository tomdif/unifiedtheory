"""Compare a spatial coframe curl to the microscopic spin constraint symbol."""
import itertools

import numpy as np
from scipy.linalg import null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions

CYCLIC = ((1,2), (2,0), (0,1))
COMPONENTS = ((0,0), (1,1), (2,2), (0,1), (1,2), (2,0))
AXES = np.eye(3, dtype=int)
COFRAME = (AXES[:,None,:]+AXES[None,:,:]) % 2
ROTATION = 1-COFRAME


def curl(field, source, target, h):
    result = np.empty_like(field)
    for a, (b,c) in enumerate(CYCLIC):
        for j in range(3):
            def difference(axis, row):
                start, end = source[row,j], target[a,j]
                np.testing.assert_array_equal(abs(end-start), AXES[axis])
                f = field[...,row,j]
                if end[axis]:
                    return (np.roll(f,-1,axis)-f)/h
                return (f-np.roll(f,1,axis))/h
            result[...,a,j] = difference(b,c)-difference(c,b)
    return result


def test():
    n = 8
    h = 2*np.pi/n
    rng = np.random.default_rng(548)
    first, second = rng.normal(size=(2,n,n,n,3,3))
    inner_error = abs(np.vdot(curl(first, COFRAME, ROTATION, h),second)
                      -np.vdot(first,curl(second, ROTATION, COFRAME, h)))
    assert inner_error<1e-11
    symbol = symbol_functions(stencil_symbols()[0])
    coords = np.moveaxis(np.indices((n,n,n)), 0, -1)
    def plane(k, offsets, tensor):
        return tensor*np.exp(1j*(coords[...,None,None,:]+offsets/2)@k)
    worst = 0.
    for m in [(1,2,-3), (0,0,n//2), (n//2,n//2,n//2)]:
        k = h*np.array(m)
        d = 2*np.sin(k/2)/h
        constraint = symbol(k)[2]
        basis = null_space(constraint)
        assert basis.shape == (6,2)
        for col in basis.T:
            tensor = np.zeros((3,3), dtype=complex)
            for z,(i,j) in zip(col, COMPONENTS):
                v = z*np.exp(-.5j*(k[i]+k[j]))/(1 if i==j else np.sqrt(2))
                tensor[i,j] = tensor[j,i] = v
            np.testing.assert_allclose(tensor@d, 0, atol=1e-14)
            np.testing.assert_allclose(tensor.trace(), 0, atol=1e-14)
            original = plane(k,COFRAME,tensor)
            rotated = curl(original,COFRAME,ROTATION,h)
            expected = 1j*np.cross(d, tensor.T).T
            np.testing.assert_allclose(rotated,plane(k,ROTATION,expected),atol=2e-14)
            twice = curl(rotated,ROTATION,COFRAME,h)
            worst = max(worst, np.max(abs(twice-d.dot(d)*original)))
    assert worst<2e-13
    centered_zero = edge_zero = 0
    for m in itertools.product(range(n),repeat=3):
        k = h*np.array(m)
        centered_zero += np.linalg.norm(np.sin(k))<1.e-12
        edge_zero += np.linalg.norm(2*np.sin(k/2))<1.e-12
    assert (centered_zero,edge_zero)==(8,1)
    print(f'curl adjoint residual {inner_error:.3g}, microscopic TT double curl residual {worst:.3g}, '
          f'centered and staggered zero momenta {centered_zero} and {edge_zero}')


if __name__ == '__main__':
    test()
