"""Flat-height forest stiffness on the actual pinned, continuous-time strip."""

import numpy as np
from scipy.fft import dct
from scipy.linalg import eigh_tridiagonal, eigvalsh_tridiagonal


def continuum_time_terms(count, stiffness, compare_determinant=False):
    spacing = 1/count
    x = spacing*np.arange(count+1)
    # C³ compactly supported profile, including both boundary pins.
    profile = np.maximum(1-((x-.5)/.37)**2, 0)**4
    difference = np.diff(profile)
    energy = stiffness/spacing * np.sum(difference**2)
    laplacian = (2*profile[1:-1] - profile[:-2] - profile[2:])/spacing**2
    modes = np.arange(1, count)
    roots = 2*np.sin(np.pi*modes/(2*count))
    # <phi_m,h phi_n> = cosine_{m-n}(h) - cosine_{m+n}(h).
    cosine = dct(np.pad(laplacian, 1), type=1)/(2*count)
    first_term = 0.
    second_term = 0.
    variance_derivative = difference[1:]**2 + difference[:-1]**2
    for start in range(0, count-1, 64):
        selected = modes[start:start+64, None]
        basis2 = (2/count)*np.sin(np.pi*selected*modes/count)**2
        equal_time_diagonal = (basis2/roots).sum(axis=1)/(2*stiffness)
        first_term += (stiffness/spacing)*np.dot(equal_time_diagonal,
                                                  variance_derivative[start:start+64])
        total = selected+modes
        table = cosine[abs(selected-modes)] - cosine[np.minimum(total, 2*count-total)]
        w = roots[start:start+64, None]
        second_term += spacing**3/2*np.sum(table**2/(w*roots*(w+roots)))
    covariance = first_term - second_term
    if compare_determinant:
        # Separate full log-determinant check. Exact temporal Fourier integration
        # gives Tr sqrt(L_D+v(P))/a per Euclidean time, modulo affine terms.
        def root_trace(t):
            changed = np.expm1(t*(profile[:-2]-profile[1:-1]))
            changed += np.expm1(t*(profile[2:]-profile[1:-1]))
            eigenvalues = eigvalsh_tridiagonal(2+changed, -np.ones(count-2))
            return np.sum(np.sqrt(eigenvalues)-roots)/spacing

        step = .01
        def curvature(h):
            return (root_trace(h)+root_trace(-h)-2*root_trace(0))/h**2
        direct = (4*curvature(step/2)-curvature(step))/3
        np.testing.assert_allclose(direct, covariance, atol=2e-5)
        print(f"N={count}, direct log-det trace Hessian {direct:.7f}, "
              f"Green identity {covariance:.7f}")
    return covariance/energy, second_term/energy


def nonflat_static_ratio(count, stiffness):
    spacing = 1/count
    x = spacing*np.arange(count+1)
    height = .65*np.sin(np.pi*x) - .33*np.sin(4*np.pi*x)
    test = np.maximum(1-((x-.5)/.37)**2, 0)**4
    dl = test[:-2]-test[1:-1]
    dr = test[2:]-test[1:-1]
    left = np.exp(height[:-2]-height[1:-1])
    right = np.exp(height[2:]-height[1:-1])
    eigen, vectors = eigh_tridiagonal(left+right, -np.ones(count-2))
    frequencies = np.sqrt(eigen)
    derivative = vectors.T @ ((left*dl + right*dr)[:, None]*vectors)
    second_diagonal = (left*dl**2 + right*dr**2) @ (vectors**2)
    product = frequencies[:, None]*frequencies[None, :]
    summed = frequencies[:, None]+frequencies[None, :]
    # Spectral Hessian of Tr sqrt(L_D+v), including the finite diagonal limit.
    curvature = (np.sum(second_diagonal/frequencies)
                 - np.sum(derivative**2/(product*summed))) / (2*spacing)
    bare = stiffness/spacing * np.sum(np.diff(test)**2)
    return curvature/bare


if __name__ == "__main__":
    inertia = 1.3
    previous = None
    for n in (32,64,128,256,512,1024,2048):
        ratio, correction = continuum_time_terms(n, inertia, compare_determinant=n<=64)
        if previous is not None:
            slope = (ratio-previous)/np.log(2.)
            print(f"N={n}, forest/bare {ratio:.7f}, logarithmic slope {slope:.7f}, "
                  f"summable correction/bare {correction:.7f}")
        previous = ratio
    np.testing.assert_allclose(slope, 1/(np.pi*inertia), rtol=2e-3)
    ratios = [nonflat_static_ratio(n, inertia) for n in (128,256,512)]
    nonflat_slopes = np.diff(ratios)/np.log(2)
    print("smooth nonflat background slopes", *(f"{s:.7f}" for s in nonflat_slopes))
    np.testing.assert_allclose(nonflat_slopes[-1], 1/(np.pi*inertia), rtol=5e-3)
