"""Graviton/ghost spectral reduction and a massless vacuum-weight comparison."""

from itertools import combinations

import numpy as np
from scipy.integrate import quad


def check_curvature_operators():
    forms = []
    for sign in (1,-1):
        chiral = []
        for a in range(3):
            f = np.zeros((4,4),dtype=int)
            b,c = 1+(a+1)%3,1+(a+2)%3
            f[0,1+a],f[1+a,0] = 1,-1
            f[b,c],f[c,b] = sign,-sign
            chiral.append(f)
        forms.append(np.array(chiral))
    active,parallel = forms
    products = np.array([a@j for a in active for j in parallel])
    assert np.all(products==products.transpose(0,2,1))
    assert np.array_equal(np.einsum('nij,mij->nm',products,products),4*np.eye(9,dtype=int))
    basis = [np.diag([1,-1,0]),np.diag([0,1,-1])]
    for i,j in combinations(range(3),2):
        w = np.zeros((3,3),dtype=int)
        w[i,j] = w[j,i] = 1
        basis.append(w)
    for w in basis:
        curvature = np.einsum('AB,Aia,Bjb->iajb',w,active,active)
        assert np.all(np.einsum('iaja->ij',curvature)==0)
        def term(tensor):
            return -2*np.einsum('iajb,ab->ij',curvature,tensor)
        for j in parallel:
            assert np.all(term(j)==0)
            for a in active:
                assert np.array_equal(term(a@j),term(a)@j)
    print('All five chiral Weyl components intertwine all nine tracefree tensor polarizations, exactly.')


def theta_minus_one(coefficients):
    # Terms past the cutoff are below exp(-75), also under the quadrature.
    count = int(np.ceil(np.sqrt(75/np.min(coefficients))))
    n2 = np.arange(1,count+1)**2
    tails = 2*np.sum(np.exp(-coefficients[:,None]*n2),axis=1)
    return np.expm1(np.log1p(tails).sum())


def heat_difference(t,first,second):
    if t<0.06:
        # Equal volumes cancel the dual zero-vector term explicitly.
        return (theta_minus_one(first**2/(4*t))-theta_minus_one(second**2/(4*t)))/(4*np.pi*t)**2
    return theta_minus_one(4*np.pi**2*t/first**2)-theta_minus_one(4*np.pi**2*t/second**2)


def continuum_weight(first,second,mass=None):
    def integrand(log_time):
        t = np.exp(log_time)
        factor = 1 if mass is None else (-np.expm1(-t*mass**2))**3
        return factor*heat_difference(t,first,second)
    return quad(integrand,-12,3,epsabs=3e-12,points=[np.log(0.06)])[0]


def grid_logdet(shape):
    # Product over the last circle by the Chebyshev identity; zero is omitted.
    other = [4*np.sin(np.pi*np.arange(n)/n)**2 for n in shape[:-1]]
    transverse = sum(np.ix_(*other))
    x = shape[-1]*np.arcsinh(np.sqrt(transverse.ravel()[1:])/2)
    return 2*np.log(shape[-1])+2*np.sum(x+np.log(-np.expm1(-2*x)))


def quantized_gaussian():
    a = np.array([[1.6,-0.3],[-0.3,1.1]])
    b = np.array([[1.1,-0.25],[-0.25,1.35]])
    target = np.linalg.det(b)/np.linalg.det(a)
    grid = np.linspace(-8,8,161)
    points = np.stack(np.broadcast_arrays(*np.ix_(grid,grid)),axis=-1)
    def one_copy(operator):
        return np.exp(-np.einsum('...i,ij,...j->...',points,operator,points)/2).sum()
    ratio = (one_copy(a)/one_copy(b))**2
    assert abs(ratio-target)<1e-12
    print(f'Two real local finite spin fields, Gaussian ratio {ratio:.12f}.')


if __name__=='__main__':
    check_curvature_operators()
    quantized_gaussian()
    first,second = np.array([2.,1.,1.,0.5]),np.ones(4)
    target = continuum_weight(first,second)
    print(f'Equal-volume tori, continuum log graviton vacuum-weight ratio {target:.10f}.')
    for mass in (4,8,16,32,64):
        weight = continuum_weight(first,second,mass)
        print(f'Positive-mass determinant ratios, regulator mass {mass:2d}: {weight:.10f}.')
    assert abs(weight-target)<1e-8
    previous = np.inf
    for n in (12,24,48,96):
        value = grid_logdet(tuple((n*second).astype(int)))-grid_logdet(tuple((n*first).astype(int)))
        error = abs(value-target)
        assert error<0.35*previous
        previous = error
        print(f'Nearest-neighbor massless measure, {n}^4 sites, log ratio {value:.9f}, error {error:.3g}.')
