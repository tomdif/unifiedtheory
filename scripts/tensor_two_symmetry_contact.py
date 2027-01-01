"""On-shell local gravity vertices that vanish identically on two-symmetry metrics."""
from math import factorial

import sympy as sp
import numpy as np


def mean_monomial(cosine_power, sine_power):
    if cosine_power%2 or sine_power%2:
        return sp.Integer(0)
    a, b = cosine_power//2, sine_power//2
    return sp.Rational(factorial(2*a)*factorial(2*b),
                       4**(a+b)*factorial(a)*factorial(b)*factorial(a+b))


def main():
    cs = sp.symbols("x y z", real=True)
    sn = sp.symbols("sx sy sz", real=True)
    covectors = sp.Matrix([[1,-1,0],[1,0,-1],[1,1,0]])
    gram = covectors*sp.diag(-1,1,1)*covectors.T
    assert gram.det() == -4

    def derivative(poly, j):
        return cs[j]*poly.diff(sn[j])-sn[j]*poly.diff(cs[j])

    def det_of_gradients(polys):
        jac = sp.Matrix([[derivative(poly,j) for j in range(3)] for poly in polys])
        return sp.expand(jac.det())

    def norm_means_by_wave_count(jac):
        density = sp.Poly(gram.det()*jac**2, *cs, *sn)
        parts = {}
        for p,coef in density.terms():
            powers = tuple(p[j]+p[3+j] for j in range(3))
            mean = sp.prod(mean_monomial(p[j],p[3+j]) for j in range(3))
            parts[powers] = parts.get(powers,0)+coef*mean
        return {key:value for key,value in parts.items() if value}

    # For each direction n the complex TT polarization m m^T is transverse
    # and tracefree, and n cross m = -i m fixes its magnetic Weyl tensor.
    electric_plus_i_magnetic = sp.zeros(3)
    for j, (nx,ny,amplitude) in enumerate(((1,0,1),(0,1,sp.I),(-1,0,1+sp.I))):
        n = sp.Matrix([nx,ny,0])
        m = sp.Matrix([-ny,nx,sp.I])
        assert m.dot(m)==0 and n.dot(m)==0 and n.cross(m)==-sp.I*m
        electric_plus_i_magnetic += amplitude*cs[j]*m*m.T
    quadratic = sp.expand(sp.trace(electric_plus_i_magnetic**2))
    i, j = sp.re(quadratic), sp.im(quadratic)
    k = sp.re(sp.expand(sp.trace(electric_plus_i_magnetic**3)))
    jac14 = det_of_gradients((i,j,k))
    avg14 = sum(norm_means_by_wave_count(jac14).values())
    assert avg14 == -729

    # The leading part of the covariant box acting on I uses the flat Gram.
    box_i = sum(gram[a,b]*derivative(derivative(i,b),a)
                for a in range(3) for b in range(3))
    jac12 = det_of_gradients((i,j,box_i))
    individual12 = norm_means_by_wave_count(jac12)
    avg12 = sum(individual12.values())
    assert avg12 == -335040
    assert individual12[(4,4,4)] == -3200
    print("Three phase covectors, Gram determinant", gram.det())
    print("Normalized 14-graviton on-shell density average", avg14)
    print("Normalized 12-graviton on-shell density average", avg12)
    print("12-point coefficients by number of legs in each wave", sorted(individual12.items()))
    check_fourier((int(avg14),int(avg12)))


def check_fourier(exact_means):
    """Independent spectral differentiation on the phase torus, using TT matrices."""
    count = 24
    angles = 2*np.pi*np.arange(count)/count
    coords = np.meshgrid(angles,angles,angles,indexing="ij",sparse=True)
    weyl = np.zeros((count,count,count,3,3),dtype=complex)
    for phase,(nx,ny,value) in zip(coords,((1,0,1),(0,1,1j),(-1,0,1+1j))):
        vector = np.array([-ny,nx,1j])
        weyl += (value*np.cos(phase))[...,None,None]*np.outer(vector,vector)
    second = np.trace(weyl@weyl,axis1=-2,axis2=-1)
    third = np.trace(weyl@weyl@weyl,axis1=-2,axis2=-1)
    wave_numbers = np.meshgrid(*[np.fft.fftfreq(count)*count]*3,indexing="ij",sparse=True)

    def gradient(values):
        spectrum = np.fft.fftn(values)
        return np.stack([np.fft.ifftn(1j*k*spectrum).real for k in wave_numbers],axis=-1)

    k1,k2,k3 = wave_numbers
    box_symbol = (k1+k2+k3)**2-(k3-k1)**2-k2**2
    box_i = np.fft.ifftn(box_symbol*np.fft.fftn(second.real)).real
    for last, expected in zip((third.real,box_i),exact_means):
        jac = np.stack([gradient(a) for a in (second.real,second.imag,last)],axis=-2)
        estimate = -4*np.mean(np.linalg.det(jac)**2)
        np.testing.assert_allclose(estimate,expected,rtol=1e-12)
        print(f"Direct TT matrix and spectral differentiation check {estimate:.8f}")


if __name__ == "__main__":
    main()
