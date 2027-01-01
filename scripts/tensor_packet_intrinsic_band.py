"""Ground-ray overlaps and the common tangent transfer band of a Lorentz packet cell."""

from itertools import combinations

import numpy as np
from scipy.linalg import eigvalsh, expm
from scipy.special import eval_laguerre, roots_laguerre

from tensor_lorentz_packet_transport import (
    IDENTITY, PAULI, left_matrix, port_energy, real_coordinates, rod,
)


def descriptor(u, v, link):
    transform = left_matrix(link)
    inverse = np.linalg.inv(transform)
    return (inverse.T @ inverse, transform @ real_coordinates(rod(u)),
            inverse.T @ real_coordinates(1j * rod(v, dual=True)))


def tagged_overlap(left, right, w):
    A, q, p = left
    B, s, t = right
    C = A + B
    center = np.linalg.solve(C, A @ q + B @ s)
    shift = t - p
    log_abs = (4 * np.log(2) - np.linalg.slogdet(C)[1] / 2
               - ((center-q) @ A @ (center-q) + (center-s) @ B @ (center-s)
                  + shift @ np.linalg.solve(C, shift)) / 2)
    return 1 + w * np.expm1(log_abs + 1j * (shift @ center))


def port(u, v, loop, a):
    base = descriptor(u, v, IDENTITY)
    if np.array_equal(loop, IDENTITY):
        return [(1, base)]
    carried = descriptor(u, v, loop)
    c = tagged_overlap(base, carried, a*a)
    energy = port_energy(u, v, loop, a)
    t = 1 / (2*a*(a**-4-energy))
    norm = np.sqrt(1 + t*t*max(0, 1-abs(c)**2))
    return [((1-1j*t*c)/norm, base), (1j*t/norm, carried)]


def basis():
    diag = np.diag
    result = [np.eye(3)/np.sqrt(3), diag([1,-1,0])/np.sqrt(2),
              diag([1,1,-2])/np.sqrt(6)]
    for i, j in combinations(range(3), 2):
        s = np.zeros((3,3))
        s[i,j] = s[j,i] = 1/np.sqrt(2)
        result.append(s)
    return np.array(result)


def ground(x, a):
    h, k = (np.einsum('i,ijk->jk', v, basis()) for v in np.split(x, 2))
    triad = np.column_stack([np.zeros(3), np.eye(3)+h])
    e0 = np.array([1.,0,0,0])
    links = [expm(a*np.einsum('i,ijk->jk', row, PAULI)/2) for row in k]
    packets = []
    for i, j, l in [(0,1,2), (1,2,0), (2,0,1)]:
        packets.append([(1,descriptor(triad[j], triad[l], links[i]))])
        packets.append([(1,descriptor(triad[j], triad[l], IDENTITY))])
        loop = links[j] @ links[l] @ np.linalg.inv(links[j]) @ np.linalg.inv(links[l])
        packets.append(port(e0, triad[i], loop, a))
    return packets


def overlap(left, right, a):
    factors = [sum(np.conj(c)*d*tagged_overlap(b,e,a*a)
                   for c,b in l for d,e in r) for l,r in zip(left,right)]
    return np.prod(factors)


def predicted_forms(a):
    w = a*a
    g = np.diag([5*w]*6 + [w*a*a*(2.5-w)]*3 + [1.5*w*a*a]*3)
    flux = np.diag(w*a*np.array([-2,1,1,1,1,1]))
    F = np.block([[np.zeros((6,6)),flux],[-flux,np.zeros((6,6))]])
    return g, F


def measured_forms(a, step):
    origin = ground(np.zeros(12),a)
    directions = [(ground(v*step,a), ground(-v*step,a)) for v in np.eye(12)]
    linear = np.array([(overlap(origin,p,a)-overlap(origin,m,a))/(2*step)
                       for p,m in directions])
    Q = np.empty((12,12),complex)
    for i,(p,m) in enumerate(directions):
        for j,(r,s) in enumerate(directions[i:],i):
            deriv = (overlap(p,r,a)-overlap(p,s,a)-overlap(m,r,a)+overlap(m,s,a))/(4*step**2)
            Q[i,j] = deriv - linear[i].conjugate()*linear[j]
            Q[j,i] = Q[i,j].conjugate()
    return Q.real,-2*Q.imag


def check():
    a = .4
    g,F = predicted_forms(a)
    measured_g, measured_F = measured_forms(a, .0006)
    np.testing.assert_allclose(measured_g,g,atol=2e-6)
    np.testing.assert_allclose(measured_F,F,atol=2e-6)
    strengths = eigvalsh(1j*measured_F, measured_g)[6:]
    print('Metric and curvature max errors', np.max(abs(measured_g-g)),np.max(abs(measured_F-F)))
    print('Six measured flux strengths', strengths)

    x = np.array([.6,-.4,.1,.2,0,-.25, .3,.2,0,.1,0,-.2])
    y = np.array([.2,.1,.1,0,.5,-.1, -.3,.2,.4,-.2,.1,0])
    origin = ground(np.zeros(12),a)
    target = np.array([(x-y)@g@(x-y), -x@F@y/2])
    for K in [16,256,4096,65536]:
        l,r = [ground(v/np.sqrt(K),a) for v in (x,y)]
        lr = overlap(l,r,a)
        triple = overlap(origin,l,a)*lr*overlap(r,origin,a)
        observed = K*np.array([-2*np.log(abs(lr)), np.angle(triple)])
        print('Copies',K,'fidelity and triangle phase',observed,'predicted', target)
    np.testing.assert_allclose(observed,target,atol=.00015)

    # Integrate the transfer against each normalized radial Landau mode at the origin.
    nodes, weights = roots_laguerre(64)
    for f in strengths:
        rate = (2+f)/4
        levels = np.array([np.pi/rate*(weights @ eval_laguerre(n,f*nodes/(2*rate)))
                           for n in range(5)])
        ratio = (2-f)/(2+f)
        np.testing.assert_allclose(levels, levels[0]*ratio**np.arange(5),atol=8e-14)
    g0,F0 = predicted_forms(.0001)
    f0 = eigvalsh(1j*F0,g0)[6]
    print('Tangent transfer normalized gap as a tends to zero',2*f0/(2+f0))

    # Compare vacuum rays at fixed, distinct homogeneous boost on a unit box.
    for cells in [8,16,32,64]:
        a = 1/cells
        k = np.zeros(12)
        k[9] = .7
        ref = ground(np.zeros(12),a)
        loss = -cells**3*np.log(abs(overlap(ref,ground(k,a),a)))
        print('Cells per axis',cells,'whole-box negative log fidelity / a',loss/a)
    np.testing.assert_allclose(loss/a,.75*.7**2,rtol=.001)


def check_homogeneous_constraint():
    from scipy.integrate import quad
    from numpy.polynomial.hermite import hermgauss

    # The clock intensity (copy count times physical homogeneous volume) is one.
    g_rod = 5
    g_boost = np.array([2.5]*3 + [1.5]*3)
    flux = np.array([2,1,1,1,1,1])
    variance = np.sqrt(g_rod/g_boost)/(2*flux)
    signs = np.array([1]+[-.5]*5)
    shift = signs @ variance
    floor = 2*np.sum((signs*variance)**2)
    np.testing.assert_allclose(floor,2)
    centers = np.array([.8,.3,-.4,.5,.2,-.3])
    # Four quadrature nodes per direction integrate the degree-four clock exactly.
    z,gauss_weights = hermgauss(4)
    coords = np.meshgrid(*(x+np.sqrt(2*v)*z for x,v in zip(centers,variance)),
                         indexing='ij')
    weights = np.prod(np.meshgrid(*([gauss_weights/np.sqrt(np.pi)]*6),indexing='ij'),axis=0)
    samples = sum(s*x**2 for s,x in zip(signs,coords))
    first,second = [np.sum(weights*samples**n) for n in [1,2]]
    np.testing.assert_allclose(first,signs @ centers**2 + shift)
    np.testing.assert_allclose(second-first**2,floor+4*((signs*centers)**2 @ variance))
    print('Homogeneous signed shift, irreducible premeasurement floor',shift,floor)

    # The rigging inner product for a unit-norm six-dimensional Gaussian test.
    def compare_norms(offset):
        def shell_density(r):
            omega = np.sqrt(r*r/2-offset)
            return (8/(3*np.pi))*r**4*np.exp(-r*r-omega**2)/omega
        shell = quad(shell_density,0,np.inf,epsabs=2e-12)[0]
        def char(t):
            return (1-1j*t)**(-.5)*(1+.5j*t)**(-2.5)
        cosine = quad(lambda t:char(t).real,0,np.inf,weight='cos',wvar=abs(offset),
                      epsabs=1e-11)[0]
        sine = quad(lambda t:char(t).imag,0,np.inf,weight='sin',wvar=abs(offset),
                    epsabs=1e-11)[0]
        time_average = (cosine-np.sign(offset)*sine)/np.pi
        np.testing.assert_allclose(time_average,shell,atol=5e-11)
        print('Physical norm squared from the two shells and the time average',shell,time_average)
        return shell

    compare_norms(shift)
    # One wave-vector pair, two helicities per direction. Opposite excitations
    # give zero total spatial momentum. Include the ordinary oscillator zero point.
    a,length = .05,np.sqrt(3)
    vacuum_energy = 4*.5*length
    excited_energy = vacuum_energy+2*length
    vacuum_norm = compare_norms(shift-a*vacuum_energy)
    pair_norm = compare_norms(shift-a*excited_energy)
    assert 0 < pair_norm < vacuum_norm
    print('Squared homogeneous trace displacement for a counterpropagating pair',
          a*(excited_energy-vacuum_energy))


if __name__ == '__main__':
    check()
    check_homogeneous_constraint()
