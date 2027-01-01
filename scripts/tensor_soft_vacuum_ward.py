"""Vacuum spectral weight of the first-order lattice soft-charge defect."""
from itertools import product
from math import comb, factorial

import numpy as np
from numpy.polynomial.legendre import leggauss

from tensor_soft_collision_ward import certify, symbols


def local_deficit(px, a, radius):
    # Compute p−f_R(ap)/a without subtracting nearly equal numbers.
    u, w = leggauss(16)
    theta = a*px
    avg = (np.sin(theta[...,None]*(u+1)/4)**(2*radius)) @ (w/2)
    return 4**radius/comb(2*radius,radius)*px*avg


def low_frequency_weight(side, radius):
    # Period 2pi so physical momentum is an integer. All admissible transfers
    # here are ordinary: four times the maximum component is below the side.
    length, mass, cutoff = 2*np.pi, .6, 5.7
    a = length/side
    bound = int(np.floor(np.pi*(cutoff-3*mass)/2))
    assert 4*bound < side
    index = np.array(list(product(range(-bound,bound+1),repeat=3)))
    e,_ = symbols(index,a,certify(radius),mass)
    keep = e < cutoff-3*mass
    index, e = index[keep],e[keep]
    error = local_deficit(index[:,0],a,radius)
    groups = {}
    for i,p in enumerate(index):
        for j in np.flatnonzero(e[i]+e < cutoff-2*mass):
            key = tuple(p+index[j])
            groups.setdefault(key,[]).append((e[i]+e[j],error[i]+error[j],1/(4*e[i]*e[j])))
    groups = {key:np.array(values).T for key,values in groups.items()}
    val = 0.
    for key, (e1,d1,w1) in groups.items():
        e2,d2,w2 = groups[tuple(-v for v in key)]
        total = (e1[:,None]+e2)/cutoff
        window = np.zeros_like(total)
        valid = total<1
        window[valid] = np.exp(-2/(1-total[valid]**2))
        val += np.sum((w1[:,None]*w2)*(d1[:,None]+d2)**2*window)
    return np.sqrt(val/(factorial(4)*length**9))


def alias_patch(a,radius):
    # Integrate one finite dimensionless patch of positive measure. Four
    # particles are created with total crystal momentum zero modulo 2pi.
    rng = np.random.default_rng(511)
    theta = np.empty((10000,4,3))
    theta[:,:3,:] = rng.uniform(-.03,.03,(len(theta),3,3))
    theta[:,:3,0] += np.pi/2
    total = theta[:,:3,:].sum(axis=1)
    theta[:,3,:] = (-total+np.pi)%(2*np.pi)-np.pi
    np.testing.assert_allclose(theta.sum(axis=1)/np.pi,
                               np.broadcast_to([2.,0.,0.],(len(theta),3)),atol=1e-14)
    # omega=aE, free momentum charge a*d; normalized sharp-time integral
    # scales as a^-7. Report the dimensionless integrand within the patch.
    omega, current = symbols(theta,1.,certify(radius),mass=a*.6)
    scaled = current[:,:,0].sum(axis=1)**2/np.prod(2*omega,axis=1)
    assert scaled.min() > .08
    return scaled.mean()


def spectral_filter(gap, bandwidth, n, power):
    ratio = np.asarray(gap)/bandwidth
    angle = np.arcsin(ratio)
    return (np.sinc(n*angle/np.pi)/np.sinc(angle/np.pi))**(2*power)


def polynomial_charge():
    # Test the polynomial nested-commutator realization, not just a scalar filter.
    # For N=2, the Fejer polynomial in x=(gap/bandwidth)^2 is 1-x.
    levels = np.array([0.,2.15,2.15,3.8,5.])
    charges = np.array([0., .65, -.24, -.15, 1.3])
    h0, q0 = np.diag(levels), np.diag(charges)
    rng = np.random.default_rng(433)
    rnd = rng.normal(size=(len(levels),)*2)+1j*rng.normal(size=(len(levels),)*2)
    h1 = (rnd+rnd.conj().T)/2
    def ad(mat):
        return h0@mat-mat@h0
    bandwidth, power = 6.,3
    raw = h1@q0-q0@h1
    q1 = np.zeros_like(raw)
    mat = ad(raw)
    for j in range(1,power+1):
        q1 += (-1)**j*comb(power,j)*mat/bandwidth**(2*j)
        mat = ad(ad(mat))
    delta = levels[:,None]-levels
    target = spectral_filter(delta,bandwidth,2,power)*raw
    np.testing.assert_allclose(raw+ad(q1),target,atol=3e-14)
    np.testing.assert_allclose(q1,q1.conj().T,atol=2e-14)
    np.testing.assert_allclose(target[1,2],raw[1,2])
    # Check first-order matrix elements on the perturbed vacuum directly.
    state1 = np.r_[0.,-h1[1:,0]/levels[1:]]
    np.testing.assert_allclose((q1[:,0]+q0@state1)[1:],target[1:,0]/levels[1:],atol=1e-14)
    gfun = np.zeros_like(delta)
    wfilter = spectral_filter(delta,bandwidth,2,power)
    np.divide(1-wfilter,delta,out=gfun,where=delta!=0)
    s2 = .5*(h1@(gfun*h1)-(gfun*h1)@h1)
    c2 = h1@q1-q1@h1
    np.testing.assert_allclose(c2[1,2],(charges[1]-charges[2])*s2[1,2],atol=1e-14)
    print("Polynomial charge, resonance at both orders, and state correction agree.")


def passband_patch(n, radius=1):
    # Nine independent integration variables shrink like 1/N. The returned
    # integral weight includes N^(4R+7), with a held outside; nonzero normal
    # quartets witness the sharp power. am=N^(-4/3) makes aN tend to zero.
    rng = np.random.default_rng(132)
    u = np.empty((1500,4,3))
    u[:,:3,:] = rng.uniform(-.05,.05,(len(u),3,3))
    u[:,:3,0] += .46
    u[:,3,:] = -u[:,:3,:].sum(axis=1)
    theta = u/n
    omega,_ = symbols(theta,1.,certify(radius),mass=n**(-4/3))
    rho = omega.sum(axis=1)
    scaled_charge = n**(2*radius+1)*np.sum(local_deficit(theta[:,:,0],1.,radius),axis=1)
    filt = spectral_filter(rho,16.,n,radius+2)
    weight = scaled_charge**2*filt**2/np.prod(2*n*omega,axis=1)
    assert weight.min()>1e-4 and filt.min()>.5
    return weight.mean()


if __name__ == "__main__":
    for radius in (1,2,4):
        sides = (48,96,192)
        values = np.array([low_frequency_weight(side,radius) for side in sides])
        rate = np.log2(values[-2]/values[-1])
        assert abs(rate - 2*radius) < .045
        print(f"Range {radius}, fixed-window norm/sqrt(volume): "
              f"{values[0]:.8g}, {values[1]:.8g}, {values[2]:.8g}; power {rate:.5f}")
    for radius in (1,4,12):
        value = alias_patch(.002,radius)
        print(f"Range {radius}, sharp-time scaled integrand on four-particle alias patch {value:.7f}")
    polynomial_charge()
    results = [passband_patch(n) for n in (64,256,1024,4096)]
    print("Scaled normal low-pass patch weights:",*(f"{v:.7f}" for v in results))
    assert abs(results[-1]/results[-2]-1)<.07
