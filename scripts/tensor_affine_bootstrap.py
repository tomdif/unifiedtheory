"""Exact lapse/shift Hessian and chiral three-wave test for affine metric actions."""

from itertools import permutations

import sympy as sp
import numpy as np


# Pair the six slots of (d g) (d g) with inverse metrics in the five ways.
PAIRINGS = (((0,3),(1,4),(2,5)), ((0,4),(1,3),(2,5)), ((0,3),(1,2),(4,5)),
            ((0,1),(3,4),(2,5)), ((1,2),(3,4),(0,5)))
ETA = sp.diag(-1,1,1,1)


def dot(a,b):
    return (a.T*ETA*b)[0]


def waves():
    data = ((1,0),(1,1),(-2,-1))
    momenta,eps = [],[]
    for a,b in data:
        a,b = sp.Integer(a),sp.Integer(b)
        momenta.append(sp.Matrix([a,b,-sp.I*b,a])/2)
        eps.append(sp.Matrix([0,a-b*b/a,sp.I*(a+b*b/a),-2*b]))
    assert sum(momenta,sp.zeros(4,1))==sp.zeros(4,1)
    assert all(dot(k,k)==dot(v,v)==dot(k,v)==0 for k,v in zip(momenta,eps))
    return momenta,eps


def cubic_columns(momenta,eps):
    result = []
    for matching in PAIRINGS:
        total = 0
        for a,b,c in permutations(range(3)):
            slots = (momenta[b],eps[b],eps[b],momenta[c],eps[c],eps[c])
            for index,(i,j) in enumerate(matching):
                # Two Fourier derivatives and the linear inverse metric each
                # contribute a minus. The determinant variation has zero trace.
                product = dot(slots[i],eps[a])*dot(eps[a],slots[j])
                for other,(h,k) in enumerate(matching):
                    if other!=index:
                        product *= dot(slots[h],slots[k])
                total += product
        result.append(sp.expand(total))
    return result


def check_flat_coordinate_orbit():
    # In the instantaneous orthonormal frame these are the nonzero entries
    # of the Hessian of the coordinate map, pulled back on its two lower slots.
    d,r,s,v = sp.symbols('d r s v')
    Hess = {(0,0,0):d,(2,0,0):r,(2,0,1):s,(2,1,0):s,(2,1,1):v}
    def jet(i,j,k):
        return Hess.get((k,i,j),0)+Hess.get((j,i,k),0)
    ix = range(3)
    I2 = sum(jet(i,j,k)*jet(j,i,k) for i in ix for j in ix for k in ix)
    I4 = sum(sum(jet(i,i,k) for i in ix)**2 for k in ix)
    assert sp.expand(I2-I4-2*(s*s-r*v))==0
    a,b,c = sp.Rational(3,5),sp.Rational(1,3),sp.Rational(2,5)
    exact = b*c*(1-1/sp.sqrt(1-a*a))/a
    assert exact==-sp.Rational(1,18)
    print('Exactly flat real coordinate orbit: normalized action of I2-I4 is',exact)
    return float(exact)


def orbit_metric(x,y):
    size = len(x)
    w = 1+0.6*np.cos(x)
    u = -0.4*np.cos(x+y)
    v = np.cos(y)/3+u
    jac = np.broadcast_to(np.eye(3),(size,3,3)).copy()
    jac[:,0,0],jac[:,2,0],jac[:,2,1] = w,u,v
    return jac.transpose(0,2,1)@jac


def discrete_orbit(n):
    # Static data independent of z. A linear metric interpolant on periodic
    # triangles suffices to integrate the 4D action per longitudinal volume.
    h = 2*np.pi/n
    x,y = (v.ravel() for v in np.indices((n,n))*h)
    g00,g10,g01,g11 = [orbit_metric(x+i*h,y+j*h) for i,j in ((0,0),(1,0),(0,1),(1,1))]
    total = np.zeros(2)
    triangles = ((g00+g10+g11,g10-g00,g11-g10),(g00+g01+g11,g11-g01,g01-g00))
    for metric_sum,dx,dy in triangles:
        g = metric_sum/3
        inv = np.linalg.inv(g)
        q = np.stack([dx,dy,np.zeros_like(dx)],axis=1)/h
        raised = np.einsum('nai,nbj,nck,nijk->nabc',inv,inv,inv,q,optimize=True)
        qtrace = np.einsum('nij,nkij->nk',inv,q)
        ttrace = np.einsum('nij,nijk->nk',inv,q)
        def inner(v,w):
            return np.einsum('ni,nij,nj->n',v,inv,w)
        I1 = np.einsum('nijk,nijk->n',q,raised)
        I2 = np.einsum('nijk,njik->n',q,raised)
        I4 = inner(ttrace,ttrace)
        geom = (-I1+2*I2+inner(qtrace,qtrace)-2*inner(qtrace,ttrace))/4
        total += np.mean(np.sqrt(np.linalg.det(g))*np.stack((geom,I2-I4)),axis=1)/2
    return total


def check():
    c = sp.symbols('c1:6')
    c1,c2,c3,c4,c5 = c
    # Coefficients of |dot h_0i|^2, dot h_00^2, and dot h_00 dot h_ii.
    rows = [2*c1+c2+c4,-c1-c2-c3-c4-c5,2*c3+c5]
    momenta,eps = waves()
    cubic = cubic_columns(momenta,eps)
    assert cubic==[-12,-6,0,0,0]
    equations = rows+[sum(a*b for a,b in zip(c,cubic))]
    mat = sp.linear_eq_to_matrix(equations,c)[0]
    kernel = mat.nullspace()
    assert len(kernel)==1
    coeff = kernel[0]*(-sp.Rational(1,4)/kernel[0][0])
    assert list(coeff)==[sp.Rational(-1,4),sp.Rational(1,2),sp.Rational(1,4),0,sp.Rational(-1,2)]
    print('Exact all-minus cubic of the five metric invariants:',cubic)
    print('Lapse/shift degeneracy plus forbidden cubic: rank',mat.rank(),'and normalized coefficients',list(coeff))
    target = check_flat_coordinate_orbit()
    previous = None
    for n in (16,32,64,128):
        grav,alternative = discrete_orbit(n)
        error = abs(alternative-target)
        if previous is not None:
            assert error<0.32*previous
        previous = error
        assert abs(grav)<5/n**2
        print(f'Flat orbit, {n:3d} cells per direction: Einstein {grav:.8f}, alternative {alternative:.8f}.')


if __name__=='__main__':
    check()
