"""Measure the finite Weyl-cubed ambiguity on an Eguchi-Hanson vacuum."""

from functools import lru_cache

import numpy as np
import sympy as sp

from tensor_interval_curvature import PAIRS, curvature, exterior_metric


def exact_instanton():
    r,a = sp.symbols('r a',positive=True)
    f = 1-(a/r)**4
    def radial_section(scale):
        return sp.simplify(-sp.sqrt(f)*sp.diff(sp.sqrt(f)*sp.diff(scale,r),r)/scale)
    lambdas = [2*radial_section(r/2)]*2+[2*radial_section(r*sp.sqrt(f)/2)]
    assert lambdas==[-4*a**4/r**6]*2+[8*a**4/r**6]
    cubic = sum(x**3 for x in lambdas)
    result = sp.integrate(sp.pi**2*r**3*cubic,(r,a,sp.oo))
    assert result==192*sp.pi**2/(7*a**2)
    print('Eguchi-Hanson integral of tr(W^3):',result)


def metric(r,theta):
    f = 1-r**(-4)
    scale = r*r/4
    cosine = np.cos(theta)
    g = np.diag([1/f,scale,scale*(np.sin(theta)**2+f*cosine**2),scale*f])
    g[2,3] = g[3,2] = scale*f*cosine
    return g


def rounded_intervals(h,r0,theta0):
    # The other two coordinates are Killing directions. Exact same cubic
    # midpoint rule as for a generic 4D metric, with only two varying axes.
    @lru_cache(None)
    def sample(i,j):
        spacing = h**4/128
        return np.rint(metric(r0+h*i,theta0+h*j)/spacing)*spacing
    @lru_cache(None)
    def jet(i,j):
        def kernel(index):
            offsets = np.arange(-1,3)-0.5*(index%2)
            return np.linalg.solve(np.vander(offsets,4,increasing=True).T,np.diag([1,1/h,2/h**2,0]))
        u,v = kernel(i),kernel(j)
        samples = np.array([[sample(i//2+a,j//2+b) for b in range(-1,3)] for a in range(-1,3)])
        def get(a,b):
            return np.einsum('i,j,ijmn->mn',u[:,a],v[:,b],samples)
        return get(0,0),np.array([get(1,0),get(0,1)]),np.array([[get(2,0),get(1,1)],[get(1,1),get(0,2)]])
    def interval(first,second):
        left,right = np.broadcast_arrays(first,second)
        output = np.empty(left.shape[:-1])
        for idx in np.ndindex(output.shape):
            z = right[idx]-left[idx]
            midpoint = np.rint((left[idx]+right[idx])[:2]/h).astype(int)
            g,d,dd = jet(*midpoint)
            dz = np.einsum('a,aij->ij',z[:2],d)
            c = dz@z
            c[:2] -= np.einsum('aij,i,j->a',d,z,z)/2
            second_term = np.einsum('a,b,abij,i,j->',z[:2],z[:2],dd,z,z)
            output[idx] = z@g@z+second_term/24-c@np.linalg.solve(g,c)/12
        return output
    return interval


def weyl_cube(C,g):
    riemann = np.zeros((4,4,4,4))
    for a,(i,j) in enumerate(PAIRS):
        for b,(k,l) in enumerate(PAIRS):
            riemann[i,j,k,l] = riemann[j,i,l,k] = C[a,b]
            riemann[j,i,k,l] = riemann[i,j,l,k] = -C[a,b]
    inverse = np.linalg.inv(g)
    ric = np.einsum('ik,ijkl->jl',inverse,riemann)
    schouten = (ric-g*np.sum(inverse*ric)/6)/2
    traces = np.array([[g[i,k]*schouten[j,l]-g[i,l]*schouten[j,k]-g[j,k]*schouten[i,l]+g[j,l]*schouten[i,k]
                        for k,l in PAIRS] for i,j in PAIRS])
    operator = exterior_metric(inverse)@(C-traces)
    return np.trace(operator@operator@operator)


if __name__=='__main__':
    exact_instanton()
    r = 1.45
    target = 384/r**18
    previous = np.inf
    for h in (1/24,1/48,1/96):
        _,C,g = curvature(h,rounded_intervals(h,r,1.1))
        value = weyl_cube(C,g)
        error = abs(value/target-1)
        assert error<0.4*previous
        previous = error
        print(f'h={h:.6f}, curved metric registers tr(W^3) {value:.9f}, exact {target:.9f}.')
