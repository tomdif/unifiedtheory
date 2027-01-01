"""Signed clock inertia and spatial curvature from a filled positive-gap probe."""

from itertools import product

import numpy as np
from numpy.polynomial.hermite import hermgauss
from scipy.integrate import quad
from scipy.linalg import eigh, eigvalsh
from scipy.special import roots_legendre


def metric_moments():
    rng = np.random.default_rng(641)
    nodes, weights = hermgauss(4)
    indices = np.array(list(product(range(4), repeat=3))).T
    probabilities = weights[indices].prod(axis=0)/np.pi**1.5
    basis = []
    for i,j in zip(*np.triu_indices(3)):
        mat = np.zeros((3,3))
        mat[i,j] = mat[j,i] = 1
        basis.append(mat)
    errors = []
    for _ in range(7):
        b = rng.normal(size=(3,3))
        q = b@b.T+np.eye(3)*.9
        vol = np.sqrt(np.linalg.det(q))
        vals, axes = eigh(q)
        y = axes@(nodes[indices]/np.sqrt(vals)[:,None])
        moment = 2*vol*(y*probabilities)@y.T
        np.testing.assert_allclose(moment,vol*np.linalg.inv(q),atol=1e-13)

        def inertia(change,k):
            H = np.linalg.solve(q,change)
            dr = np.sqrt(vol)*np.trace(H)/4
            score = np.trace(H)/4-.5*np.sum(y*(change@y),axis=0)
            return 2*(probabilities@((dr+np.sqrt(vol)*score)**2))-2*k*dr**2
        v = rng.normal(size=3)
        rank_one = np.outer(v,v)
        initial = inertia(rank_one,0.)
        ratio = initial/(initial-inertia(rank_one,1.))
        np.testing.assert_allclose(ratio,3,atol=5e-14)
        for i,first in enumerate(basis):
            for second in basis[i:]:
                measured = (inertia(first+second,ratio)-inertia(first-second,ratio))/4
                h,k = np.linalg.solve(q,first),np.linalg.solve(q,second)
                target = vol*(np.trace(h@k)-np.trace(h)*np.trace(k))/4
                errors.append(abs(measured-target))
    print(f"Probe diffusion tensor and 21 clock inertia entries: maximum inertia error {max(errors):.3g}")
    assert max(errors)<5e-13


def fast_ground():
    # Real finite-range positive spatial probe and a nonconstant positive lapse.
    n = 13
    x = np.arange(n)*2*np.pi/n
    grad = np.roll(np.eye(n),-1,axis=0)-np.eye(n)
    mass = 1.2+.2*np.sin(x)
    stiffness = 1.1+.25*np.cos(2*x)
    operator = (grad.T*stiffness)@grad/np.sqrt(np.outer(mass,mass))
    shifted = np.eye(n)*1.3**2+operator
    square = shifted@shifted
    lapse = .85+.31*np.sin(3*x)
    upper = square*np.sqrt(np.outer(lapse,lapse))
    gamma = .7
    target = -gamma**2*np.trace(lapse[:,None]*np.linalg.inv(square))
    errors = []
    for rate in (5,20,80,320,1280):
        off = np.sqrt(rate)*gamma*np.diag(lapse)
        matrix = np.block([[rate*upper,off],[off,np.zeros_like(off)]])
        levels = eigvalsh(matrix)
        assert levels[n-1]<0<levels[n]
        errors.append(abs(levels[:n].sum()-target))
    assert np.all(np.array(errors[1:])<np.array(errors[:-1])*.28)
    print(f"Nonuniform lapse, actual occupied-band ground energies: errors {np.array(errors)}")


def common_fast_ground():
    size = 11
    x = np.arange(size)*2*np.pi/size
    grad = np.roll(np.eye(size),-1,axis=0)-np.eye(size)
    volume = .95+.18*np.cos(x)
    lap = (grad.T*(1.23+.22*np.sin(2*x)))@grad/np.sqrt(np.outer(volume,volume))
    a = np.eye(size)*1.2**2+lap
    eps, eta = .5, .8
    b = np.column_stack([a,eps*np.eye(size)])
    projector = np.eye(2*size)-b.T@np.linalg.solve(b@b.T,b)
    occupation = eps**2*np.linalg.inv(a@a+eps**2*np.eye(size))
    np.testing.assert_allclose(occupation,projector[:size,:size],atol=1e-14)
    lapses = [1+.3*np.cos(x),1+.33*np.sin(2*x)]
    result = []
    for n in [*lapses,lapses[0]+lapses[1]]:
        fast = (b.T*n)@b
        slow = np.diag(np.r_[-eta*n,np.zeros(size)])
        expected = -eta*n@np.diag(occupation)
        errors = []
        for rate in (1,10,100):
            levels = eigvalsh(rate*fast+slow)
            assert levels[size-1]<0<levels[size]
            errors.append(abs(levels[:size].sum()-expected))
        assert np.all(np.array(errors[1:])<np.array(errors[:-1])*.14)
        result.append(expected)
    np.testing.assert_allclose(result[2],result[0]+result[1],atol=1e-13)
    print(f"Common occupied band at variable lapse: linear limiting shift {result[2]:.9f}; "
          f"finite-gap errors {np.array(errors)}")


def sphere():
    mass = 1.7
    recovered = []
    for radius in (4,8,16,32,64):
        z = np.sqrt((mass*radius)**2-1)
        # Sum of n²/(n²+z²)², from the partial fraction expansion of coth.
        density = radius/(8*np.pi*z*np.tanh(np.pi*z))-radius/(8*np.sinh(np.pi*z)**2)
        flat = 1/(8*np.pi*mass)
        scalar = 6/radius**2
        recovered.append((density-flat)/scalar*(96*np.pi*mass**3))
        if radius==4:
            direct = sum(n*n/(n*n+z*z)**2 for n in range(1,20001))
            # Integral-test tail of this decreasing series.
            approx = radius*(direct+1/20000)/(2*np.pi**2)
            np.testing.assert_allclose(approx,density,atol=5e-10,rtol=0)
    assert abs(recovered[-1]-1)<1e-4
    print("Round 3-sphere curvature coefficient relative to prediction:",np.array(recovered))


def local_lapse():
    mass = 1.2
    dirs, weights = roots_legendre(32)
    recovered = []
    for k in (.5,.25,.125,.0625):
        def radial(p):
            a = mass**2+p**2
            p2 = p**2+2*p*k*dirs+k*k
            b = mass**2+p2
            vertex = p**2+p2+k*k/2
            return p**2/(4*np.pi**2)*np.dot(weights,vertex*(1/(a*a*b)+1/(a*b*b)))
        value = quad(radial,0,np.inf,epsabs=1e-13,epsrel=1e-12)[0]
        formula = (1/(4*np.pi*mass)+np.arctan(k/(2*mass))/(2*np.pi*k)
                   +(k*k/2-2*mass**2)/(4*np.pi*mass*(4*mass**2+k*k)))
        np.testing.assert_allclose(value,formula,rtol=2e-13)
        recovered.append((value-3/(8*np.pi*mass))*(24*np.pi*mass**3)/k**2)
    assert abs(recovered[-1]-1)<.002
    print("Inhomogeneous conformal metric, local curvature coefficient:",np.array(recovered))


def finite_mesh_lapse_bracket():
    # 3D torus with coordinate length 2π. Two lapse modes in x, with nonconstant
    # trace momentum. Use the actual forward-difference Gram, including the
    # derivative of its two volume mass factors. y,z momentum sums are exact.
    def response(grid, mass, transfer):
        spacing = 2*np.pi/grid
        modes = np.arange(grid)
        derivative = (np.exp(1j*spacing*modes)-1)/spacing
        transverse = abs(derivative[:,None])**2+abs(derivative[None,:])**2
        total = 0.
        for i,g in enumerate(derivative):
            shifted = derivative[(i+transfer)%grid]
            first,second = transverse+abs(g)**2,transverse+abs(shifted)**2
            vertex = 1.5*(first+second)-transverse-(shifted.conjugate()*g).real
            a,b = mass**2+first,mass**2+second
            total += np.sum(vertex*(1/(a*a*b)+1/(a*b*b)))
        return total/(2*np.pi)**3
    def continuum(mass,k):
        return (1/(4*np.pi*mass)+np.arctan(k/(2*mass))/(2*np.pi*k)
                +(k*k/2-2*mass**2)/(4*np.pi*mass*(4*mass**2+k*k)))
    for mass in (2.,4.):
        # Smearings cos(x), cos(2x), momentum π^ij = δ^ij cos(3x).
        answer = -12*np.pi*mass**3*(continuum(mass,2)-continuum(mass,1))
        values = [-12*np.pi*mass**3*(response(grid,mass,2)-response(grid,mass,1))
                  for grid in (32,64,128)]
        assert abs(values[-1]-answer)<abs(values[0]-answer)
        print(f"3D lapse bracket at M={mass:g}: grid sequence {values}, continuum band "
              f"{answer:.7f}, Einstein limit −1.5")
    limit = -12*np.pi*36**3*(continuum(36,2)-continuum(36,1))
    assert abs(limit+1.5)<.003


if __name__=="__main__":
    metric_moments()
    fast_ground()
    common_fast_ground()
    sphere()
    local_lapse()
    finite_mesh_lapse_bracket()
