"""Read the shear time metric and spatial stiffness from the same symmetric coframe."""

from itertools import combinations

import numpy as np

from tensor_lorentz_packet_transport import IDENTITY, parity
from tensor_lorentz_three_clock import (
    axial, coefficients, connection, fast_levels, fourier, group, inv, partials,
    spatial_geometry, transpose,
)

BASIS = np.array([[[1.,0],[0,-1]],[[0,1.],[1.,0]]])/np.sqrt(2)


def coframe(labels):
    S = np.einsum('...a,aij->...ij',labels,BASIS)
    r = np.linalg.norm(labels,axis=-1)/(2*np.sqrt(2))
    e = np.broadcast_to(np.eye(3),(*r.shape,3,3)).copy()
    e[...,:2,:2] = (np.cosh(r)[...,None,None]*np.eye(2)
                     +np.sinc(r/(1j*np.pi)).real[...,None,None]*S/2)
    return e


def rotational_energy(e,cells):
    a = 2*np.pi/cells
    q = e@transpose(e)
    gamma = spatial_geometry(q,np.zeros_like(q))[-1]
    rotation = transpose(np.linalg.inv(e)[...,None,:,:]@(gamma@e[...,None,:,:]-partials(e)))
    omega = connection(np.zeros_like(e),axial(rotation))
    def shift(x,i,d):
        return fourier(x,i,lambda k:np.exp(1j*k*d))
    log = [a*shift(omega[...,i,:,:],i,a/2) for i in range(3)]
    link = [group(v) for v in log]
    total = 0.
    for i,j in combinations(range(3),2):
        k = 3-i-j
        W = link[i]@group(shift(log[j],i,a))@inv(group(shift(log[i],j,a)))@inv(link[j])
        sign = parity((0,k+1,i+1,j+1))
        total += np.mean(fast_levels(sign*IDENTITY,-coefficients(e[...,k,:]),W,a))
    return -total/a**3


def normalized_time_metric(y,direction):
    # Curvature of the exact tagged rod overlap, divided by its blank value.
    d = 1e-4
    diff = coframe(y+d*direction/2)-coframe(y-d*direction/2)
    row2 = np.sum(diff**2,axis=-1)
    a = .17
    def tag(x):
        return np.log1p(a*a*np.expm1(x))
    log_return = (sum(2*tag(-(row2[(i+1)%3]+row2[(i+2)%3])/2) for i in range(3))
                  +sum(tag(-v/2) for v in row2))
    return -8*log_return/(5*a*a*d*d)


def check():
    # exp(S) has transverse metric eigenvalues 2 and 1/2.
    y0 = np.array([np.sqrt(2)*np.log(2),0])
    z = np.sqrt(2)*np.cos(2*np.pi*np.arange(17)/17)[None,None,:,None]
    directions = np.eye(2)
    measured_time = np.array([normalized_time_metric(y0,v) for v in directions])
    expected_speeds2 = np.array([4/5,9/8])
    for cells in [32,64,128,256]:
        results = []
        for v,g in zip(directions,measured_time):
            def energy(s):
                return rotational_energy(coframe(y0+s*z*v),cells)
            d = .002
            hessian = (energy(d)+energy(-d)-2*energy(0))/d**2
            results.append(4*hessian/g)
        print('Cells/axis',cells,'two squared velocities',results,'predicted',expected_speeds2)
    np.testing.assert_allclose(results,expected_speeds2,atol=.0003)



def symmetric_function(S,function):
    vals,vecs = np.linalg.eigh(S)
    return (vecs*function(vals)[...,None,:])@transpose(vecs)


def mark_distance(S,T):
    # Minus the log Born return of two real normalized three-dimensional Gaussians.
    return (np.linalg.slogdet((S+T)/2)[1]
            -(np.linalg.slogdet(S)[1]+np.linalg.slogdet(T)[1])/2)


def check_three_dimensional_frame():
    from tensor_packet_intrinsic_band import basis

    h0 = np.array([[.31,-.28,.19],[-.28,-.12,.08],[.19,.08,-.19]])
    root = symmetric_function(h0/2,np.exp)
    q0 = root@root
    d = .001
    modes = basis()[1:]
    def shape(v):
        return root@symmetric_function(v,np.exp)@root
    gram = np.zeros((5,5))
    for i,U in enumerate(modes):
        for j,V in enumerate(modes):
            gram[i,j] = (mark_distance(q0,shape(d*(U+V)))
                         -mark_distance(q0,shape(d*(U-V))))*2/d**2
    np.testing.assert_allclose(gram,np.eye(5),atol=3e-7)
    k = np.array([1.,-1.,1.])
    raised = np.linalg.solve(root,k)
    target = raised@raised
    axis = raised/np.sqrt(target)
    a1 = np.cross(axis,[0,0,1])
    a1 /= np.linalg.norm(a1)
    a2 = np.cross(axis,a1)
    tt = [(np.outer(a1,a1)-np.outer(a2,a2))/np.sqrt(2),
          (np.outer(a1,a2)+np.outer(a2,a1))/np.sqrt(2)]
    grid = np.arange(9)*2*np.pi/9
    x = np.stack(np.meshgrid(grid,grid,grid,indexing='ij'),axis=-1)
    standing = np.sqrt(2)*np.cos(x@k)
    for cells in [48,96,192]:
        def energy(v):
            S = shape(standing[...,None,None]*v)
            return rotational_energy(symmetric_function(S,np.sqrt),cells)
        A = np.array(tt)*.001
        hess = np.array([[(energy(v+w)+energy(-v-w)-energy(v-w)-energy(w-v))
                          /(4*.001**2) for v in A] for w in A])
        freqs2 = 4*np.linalg.eigvalsh(hess)
        print('Framed time and actual spatial ports, cells/axis',cells,
              'two squared frequencies',freqs2,'inverse-metric target',target)
    np.testing.assert_allclose(freqs2,target,rtol=.001)


def check_shape_transfer():
    from scipy.special import roots_legendre,logsumexp

    nodes,weights = roots_legendre(100)
    for copies in (16,64,256,1024):
        x = (nodes+1)*14/np.sqrt(copies)
        X,Y = np.meshgrid(x,x,indexing='ij')
        u = np.array([(2*X+Y)/3,(Y-X)/3,-(X+2*Y)/3])
        log_density = -copies*np.sum(np.log(np.cosh(u/2)),axis=0)
        for gap in (X,Y,X+Y):
            log_density += np.log(np.sinh(gap/2))
        log_density += np.log(np.outer(weights,weights))
        density = np.exp(log_density-logsumexp(log_density))
        scaled_second = copies*np.sum(density*np.sum(u*u,axis=0))/5
        print('Frame transfer copies',copies,'scaled variance per shape direction',scaled_second)
    assert abs(scaled_second-4)<.012



def check_oriented_volume():
    from tensor_lorentz_three_clock import Ports
    from scipy.integrate import quad

    for counts in [16,128,1024]:
        def weight(z):
            return np.exp(-6*counts*np.log(np.cosh(z/(3*np.sqrt(counts)))))
        norm = quad(weight,-12,12)[0]
        twice_rate = quad(lambda z:z*z*weight(z),-12,12)[0]/norm
        print('Paired volume marks',counts,'diffusion coefficient',twice_rate/2)
    assert abs(twice_rate/2-.75)<.001
    logq = np.array([[.61,-.28,.19],[-.28,.18,.08],[.19,.08,.11]])
    q = symmetric_function(logq,np.exp)
    invroot = np.linalg.inv(symmetric_function(logq/2,np.exp))
    vol = np.sqrt(np.linalg.det(q))
    P = np.array([[.19,.12,-.13],[.12,.06,.23],[-.13,.23,-.25]])
    for P0,tau in [(P,0.),(0*P,.72),(P,.72)]:
        pi = invroot@(P0+.5*tau*np.eye(3))@invroot
        expected = 2*np.sum(P0**2)-.75*tau*tau
        readings = []
        for cells in [256,512,1024,2048,4096]:
            obs = Ports(q[None,None,None],pi[None,None,None],cells)
            measured = -vol*obs.energies(np.ones((1,1,1)),np.zeros((1,1,1,3)))
            readings.append(measured)
        extrapolated = 2*readings[-1]-readings[-2]
        print('Densitized boost reading and first-order extrapolation',measured,
              extrapolated,'relative-clock target',expected)
        assert abs(readings[-1]-expected) < .2*abs(readings[0]-expected)
        np.testing.assert_allclose(extrapolated,expected,atol=1e-5)


if __name__ == '__main__':
    check()
    check_three_dimensional_frame()
    check_shape_transfer()
    check_oriented_volume()
