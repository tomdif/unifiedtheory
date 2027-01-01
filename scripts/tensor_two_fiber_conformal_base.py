"""Independent conformal-base and fiber-area response of the normalized scalar determinant."""

import numpy as np
from scipy.integrate import quad


def real_space_test():
    nt, nz, a, m = 4, 5, .83, 1.2
    t, z = np.indices((nt, nz))
    size = nt*nz
    adjacency = np.zeros((size, size))
    for axis in (0, 1):
        sites = np.arange(size).reshape(nt, nz)
        for sign in (-1, 1):
            adjacency[sites.ravel(), np.roll(sites, sign, axis=axis).ravel()] += 1
    base_symbol = 4 - 2*np.cos(2*np.pi*t/nt) - 2*np.cos(2*np.pi*z/nz)
    wave = np.sqrt(2) * np.cos(2*np.pi*z.ravel()/nz)
    flat = np.ones(size)
    worst = 0.
    for px, py in ((.95,.37), (1.71,-.74), (.22,.91)):
        def density(profile, values):
            alpha, rho, shear = np.outer(values, profile)
            energy2 = m*m + px**2 * np.exp(-alpha-2*shear) + py**2 * np.exp(-alpha+2*shear)
            diagonal = 4 + a*a * np.exp(2*rho) * energy2
            return (np.linalg.slogdet(np.diag(diagonal)-adjacency)[1] - np.sum(np.log(diagonal))) / (2*size*a*a)
        def difference(direction):
            h = .005
            def second(profile, step):
                zero = np.zeros(3)
                return (density(profile, step*direction) - 2*density(profile, zero) +
                        density(profile, -step*direction)) / step**2
            def improved(profile):
                return (4*second(profile, h/2)-second(profile, h))/3
            return improved(wave)-improved(flat)
        verts = a*a*np.array([-(px**2+py**2), 2*(m*m+px**2+py**2), -2*(px**2-py**2)])
        green = 1 / (base_symbol + a*a*(m*m+px**2+py**2))
        factor = np.mean((green-np.roll(green, 1, axis=1))**2)/(4*a*a)
        for direction in (np.array([1,0,0]), np.array([0,1,0]), np.array([2,1,0]), np.array([1,-1,2])):
            expected = factor*(verts @ direction)**2
            worst = max(worst, abs(difference(direction)-expected))
    assert worst < 3e-9
    print(f'finite precision log-det Hessian versus Gram kernel {worst:.3g}')


def base_integrals(m, a, area):
    x = m*m*a*a
    l = 2*np.pi*(np.arange(192)+.5)/192
    b = x + 4 - 2*np.cos(l[:,None]) - 2*np.cos(l[None,:])
    numerator = np.sin(l[None,:])**2
    j1, j2, j3 = [np.mean(numerator/b**i) for i in range(1,4)]
    i = area*j1/(6*np.pi*a*a)
    mixed = -i*(1+x*j2/(2*j1))
    pure = 2*i*(1+x*j2/j1+x*x*j3/j1)
    matrix = np.array([[i/2, mixed], [mixed, pure]])
    assert np.linalg.eigvalsh(matrix)[0] > 0 and -3 < 2*mixed/i < -2
    np.testing.assert_allclose(np.array([2, 1]) @ matrix @ [2, 1], 2*i*x*x*j3/j1)
    # Direct radial integration before reducing the vertices to the three J_n.
    for u,v in ((1,0), (0,1), (1,1), (2,1)):
        def integrand(t):
            vertex = -u*t + 2*v*(x+t)
            return area*np.mean(numerator*vertex**2/(t+b)**4)/(4*np.pi*a*a)
        direct = quad(integrand, 0, np.inf, epsabs=1e-11)[0]
        np.testing.assert_allclose(direct, np.array([u,v]) @ matrix @ [u,v], atol=1e-10)
    print(f'area/base divided by Einstein-from-shape {(-2*mixed/i):.9f}, pure base/shear {pure/i:.9f}')


if __name__ == '__main__':
    real_space_test()
    base_integrals(1.2, .83, 1.)
