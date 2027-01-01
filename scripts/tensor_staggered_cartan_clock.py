"""Test the variable-lapse Cartan contact on the two physical spin-wave polarizations."""

import numpy as np
import sympy as sp

from tensor_staggered_spin_curl import COFRAME, ROTATION, curl


def helicity(direction, sign):
    unit = direction/np.linalg.norm(direction)
    seed = np.eye(3)[np.argmin(abs(unit))]
    v = np.cross(unit,seed)
    v /= np.linalg.norm(v)
    ray = (v+1j*sign*np.cross(unit,v))/np.sqrt(2)
    return np.outer(ray,ray)


def check_spatial_shift():
    k = np.array([1.,2.,-1.])
    r = np.array([2.,-1.,1.])
    p = k+r
    curl_product = []
    coframe = []
    metric = []
    for s in (-1,1):
        h = helicity(k,s)
        for t in (-1,1):
            probe = helicity(p,t)
            bracket = (s*np.linalg.norm(k))*(t*np.linalg.norm(p)-s*np.linalg.norm(k))*h
            # The Hamiltonian bracket on Q is N curl(curl h) − curl(N curl h).
            measured = -np.vdot(probe,bracket)
            advective = -np.dot(r,k)*h
            index_term = -np.outer(r,r)@h
            one = np.vdot(probe,advective+index_term)
            two = np.vdot(probe,advective+index_term+index_term.T)
            curl_product.append(measured)
            coframe.append(one)
            metric.append(two)
    np.testing.assert_allclose(curl_product, coframe, atol=2e-14)
    mismatch = np.linalg.norm(np.subtract(curl_product,metric))
    assert mismatch > .1
    print('Oblique two-helicity bracket: coframe Lie derivative error and metric Lie derivative difference',
          np.linalg.norm(np.subtract(curl_product,coframe)),mismatch)


def check_subcell_matrix():
    n = 6
    a = 2*np.pi/n
    r = np.array([1,0,0])
    k = np.array([-3,2,1])
    p = k-r
    points = np.moveaxis(np.indices((n,n,n)),0,-1)[...,None,None,:]
    def phase(k,positions):
        return np.exp(1j*a*((points+positions/2)@k))
    first,second = [2*np.sin(a*m/2)/a for m in (k,p)]
    for s in (-1,1):
        h = phase(k,COFRAME)*helicity(first,s)
        first_curl = curl(h,COFRAME,ROTATION,a)
        for t in (-1,1):
            v = phase(p,COFRAME)*helicity(second,t)
            second_curl = curl(v,COFRAME,ROTATION,a)
            kin = np.vdot(h,phase(r,COFRAME)*v)/n**3
            pot = np.vdot(first_curl,phase(r,ROTATION)*second_curl)/n**3
            np.testing.assert_allclose(pot,s*t*np.linalg.norm(first)*np.linalg.norm(second)*kin,atol=5e-14)
    print('True half-cell lapse phases give the helicity product across a Brillouin boundary.')


def check_two_lapse_translation():
    k = sp.Matrix([0,0,2])
    r = sp.Matrix([1,0,1])
    def cross(v):
        x,y,z = v
        return sp.I*sp.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
    def intermediates(u, h):
        field = cross(u)*cross(k)*h
        screen = sp.eye(3)-u*u.T/u.dot(u)
        assert u.T*field==sp.zeros(1,3) and field.trace()==0
        both = screen*field*screen
        tt = (both+both.T)/2
        gauge = field*(sp.eye(3)-screen)
        return field,tt,gauge
    for h in (sp.diag(1,-1,0),sp.Matrix([[0,1,0],[1,0,0],[0,0,0]])):
        plus = intermediates(k+r,h)
        minus = intermediates(k-r,h)
        values = [(h.T*(first-second)).trace()/(h.T*h).trace()
                  for first,second in zip(plus,minus)]
        assert values==[4,sp.Rational(21,5),-sp.Rational(1,5)]
    print('Exact constant translation, TT-only result, omitted longitudinal shear',values)


def check_transverse_shift_tail():
    transfer = np.array([0,0,1])
    direction = np.array([1,2,1])
    u = np.array([1.,0,0])
    data = []
    for size in (16,32,64,128):
        k = size*direction
        p = k-transfer
        first = helicity(k,1)
        second = helicity(p,-1)
        insertion = np.cross(u,second.T).T
        coefficient = 2*np.sqrt(np.linalg.norm(k)*np.linalg.norm(p))*abs(np.vdot(first,insertion))
        data.append(size**2*coefficient)
    np.testing.assert_allclose(data[-1],data[-2],rtol=.015)
    assert data[-1]>.01
    print('Transverse coframe displacement, n² times an opposite-helicity coefficient',data)


def check_hodge_sum():
    n = 5
    a = .4
    random = np.random.default_rng(338)
    h = random.normal(size=(n,n,n,3,3))
    h = (h+h.swapaxes(-1,-2))/2
    source = curl(h,COFRAME,ROTATION,a)
    # div h lives with the vector parameter at parity e_a.
    divergence = np.zeros((n,n,n,3))
    for i in range(3):
        for j in range(3):
            component = h[...,i,j]
            if i==j:
                divergence[...,j] += (np.roll(component,-1,axis=i)-component)/a
            else:
                divergence[...,j] += (component-np.roll(component,1,axis=i))/a
    old = sum(np.linalg.norm(np.roll(h,-1,axis=i)-h)**2 for i in range(3))/a**2
    new = np.linalg.norm(source)**2+np.linalg.norm(divergence)**2
    np.testing.assert_allclose(old,new,rtol=2e-15)


def bracket_norm(size, lattice):
    r = np.array([0,0,1])
    if lattice:
        axis = np.rint(np.fft.fftfreq(size)*size).astype(int)
        a = 2*np.pi/size
        mu = size**-2/a
    else:
        axis = np.arange(-size,size+1)
        mu = 0.
    squared = 0.
    for x in axis:
        y,z = np.meshgrid(axis,axis,indexing='ij')
        k = np.stack((np.full_like(y,x),y,z),axis=-1).reshape(-1,3)
        p = k-r
        keep = np.any(k!=0,axis=-1)&np.any(p!=0,axis=-1)
        if not lattice:
            keep &= (np.sum(k*k,axis=-1)<=size**2)&(np.sum(p*p,axis=-1)<=size**2)
        k,p = k[keep],p[keep]
        if lattice:
            k,p = 2*np.sin(a*k/2)/a,2*np.sin(a*p/2)/a
        u,v = np.linalg.norm(k,axis=-1),np.linalg.norm(p,axis=-1)
        wk,wp = np.sqrt(u*u+mu*mu),np.sqrt(v*v+mu*mu)
        # The rank-two helicity overlap is the square of the vector overlap.
        opposite = (np.sum((k-p)**2,axis=-1)-(u-v)**2)/(4*u*v)
        equal = 1-opposite
        small = -mu**2*(u-v)**2/(wk*wp+u*v+mu*mu)
        large = small-2*u*v
        graph = (wk+wp)**2/(wk*wp)
        squared += np.sum(graph*(small**2*equal**4 + large**2*opposite**4))/4
    return squared


if __name__ == '__main__':
    check_spatial_shift()
    check_two_lapse_translation()
    check_transverse_shift_tail()
    check_subcell_matrix()
    check_hodge_sum()
    sizes = (12,24,48,96)
    spherical = np.array([bracket_norm(n,False) for n in sizes])
    native = [bracket_norm(n,True) for n in (13,25,45,65)]
    coefficient = 8*np.pi/315
    np.testing.assert_allclose(96*(spherical[-1]-spherical[-2]),coefficient,rtol=.04)
    limit = spherical[-1]+coefficient/96
    # The torus has period 2π; all figures apply to the nonzero TT mode sector.
    print('Continuum spherical squared norms:',spherical, 'extrapolation',limit)
    print('Staggered 13³,25³,45³,65³ squared norms:',native)
    assert abs(native[-1]-limit) < abs(native[-2]-limit) < abs(native[0]-limit)
