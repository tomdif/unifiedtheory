"""Actual tagged-pin means, signed rod volumes, and coherent tag residuals."""
from fractions import Fraction
from itertools import permutations, product

import numpy as np
import scipy.linalg as la
from scipy.special import roots_hermitenorm, roots_legendre

from tensor_lorentz_packet_transport import IDENTITY, packet_increment


def native_coordinate():
    nodes, weights = roots_hermitenorm(16)
    weights /= weights.sum()
    for center in (-1.4,.3,1.):
        for count in (1,4,23):
            measured = center+nodes/(2*np.sqrt(count))
            ratio = (weights@measured**3)/(weights@measured)
            np.testing.assert_allclose(ratio, center**2+3/(4*count), atol=2e-14)
        # The actual overlap from the active Hilbert space has already performed
        # the Gaussian integration; no extra Born-center mixture enters here.
        angle = .51
        hol = np.diag(np.exp(np.array([-1j,1j])*angle/2))
        actual = 1+packet_increment(np.array([center,0,0,0]), np.array([0,0,0,1]), hol)
        own = np.exp(-(1+center**2)*(1-np.cos(angle/2))-2j*center*np.sin(angle/2))
        np.testing.assert_allclose(actual,own,atol=2e-14)
    print("Native active time-coordinate ratio equals N²+3/(4m); true Gaussian return checked.")


def determinant_moments():
    import sympy as sy
    sig2 = sy.Symbol("sig2")
    means = sy.symbols("u v w")
    perms = list(permutations(range(3)))

    def sign(p):
        return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])

    def row(i,j,k,l):
        x,y,z = (means[i]*int(o==i) for o in (j,k,l))
        return x*y*z+sig2*(x*int(k==l)+y*int(j==l)+z*int(j==k))

    total = 0
    for p,q,r in product(perms,repeat=3):
        total += sign(p)*sign(q)*sign(r)*sy.prod(row(i,p[i],q[i],r[i]) for i in range(3))
    ratio = (sy.prod(means)**2
             +3*sig2*sum(means[j]**2*means[(j+1)%3]**2 for j in range(3))
             +12*sig2**2*sum(m*m for m in means)+60*sig2**3)
    assert sy.expand(total-ratio*sy.prod(means)) == 0
    print("Exact 216-term Gaussian determinant identity verified.")


def orientation_bias():
    # Haar SO(3) diagonal from Euler angles alpha,beta,gamma.  The improper
    # component is its negative; compare both unnormalized angular integrals.
    angles = 2*np.pi*np.arange(64)/64
    cc = np.outer(np.cos(angles),np.cos(angles))
    ss = np.outer(np.sin(angles),np.sin(angles))
    cs,weights = roots_legendre(36)
    for singular in ((.2,.8,2.3), (1.,2.,3.), (.05,.34,.7)):
        s1,s2,s3 = singular
        inside = cs[:,None,None]*(s1*cc-s2*ss+s3)+(s2*cc-s1*ss)
        orient = np.sum(weights*np.sinh(inside).mean(axis=(1,2)))
        total = np.sum(weights*np.cosh(inside).mean(axis=(1,2)))
        bias = orient/total
        # The order-three determinant representation supplies det(Sigma)/3!
        # in normalized O(3) Haar. The denominator is at most exp(sum Sigma).
        assert 1>bias>=np.prod(singular)*np.exp(-sum(singular))/6
        print(f"Conditional proper/improper orientation bias for {singular}: {bias:.8f}")


def signed_preparation():
    p = (Fraction(74,87),Fraction(13,87))
    tags = (1,-2)
    def moment(function):
        return sum(v*function(b) for b,v in zip(tags,p))
    mean = moment(lambda b:b)
    assert mean == Fraction(16,29)
    assert moment(lambda b:b**3)/mean==Fraction(-5,8)
    excess = lambda b: 5*b+8*b**3
    assert moment(excess)==0
    state = np.sqrt(np.asarray(p,dtype=float))
    physical = np.diag([excess(b) for b in tags])
    uncancelled = la.norm((IDENTITY-np.outer(state,state))@physical@state)/float(mean)
    assert uncancelled>=5
    for lapse in (Fraction(1,2), Fraction(1), Fraction(3,2)):
        ratio = moment(lambda b:excess(lapse*b))/(lapse*mean)
        assert ratio==5*(1-lapse*lapse)
    print(f"Orthogonal two-rate mixture: mean {mean}, exact m3/m1=-5/8; "
          f"calibrated off-line excess norm {uncancelled:.8f}")


if __name__ == "__main__":
    native_coordinate()
    determinant_moments()
    orientation_bias()
    signed_preparation()
