"""Read the TT curvature stiffness from the measured occupation of a massive vacuum band."""
from math import atan, pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def measured(mass,k,nodes=100):
    # Continuum spatial-density limit of the occupied-band trace, with its physical
    # mass kept finite. Degenerate eigenvalues are allowed in the divided difference.
    points, weights = leggauss(nodes)
    radius = mass*(1+points)/(1-points)
    radial_weight = weights*2*mass/(1-points)**2 * radius**2
    r = radius[:,None]
    cosine = points[None,:]
    perp2 = r*r*(1-cosine*cosine)
    a = mass**2+r*r
    b = a+k*k+2*k*r*cosine
    fprime = -2/a**3
    divided = 2*(a*a+a*b+b*b)/(a**3*b**3)
    # TT strain diag(1,-1,0) cos(kz). Angular mean of (p_x²-p_y²)² is perp2²/2.
    diag = fprime*perp2/2
    offdiag = divided*perp2**2/4
    return 48*pi*mass**3*(radial_weight @ (diag+offdiag) @ weights)/(4*pi**2)


def main():
    for mass,k in ((1.,.5),(1.,2.),(1.,5.),(4.,2.),(16.,2.)):
        z = (k/mass)**2
        ratio = 12/z*(1-2*atan(sqrt(z)/2)/sqrt(z))
        low_frequency = -k*k/4
        value = measured(mass,k)
        print(f"mass {mass:g}, k {k:g}: occupied-band stiffness {value:.9f}, "
              f"fraction of Einstein spatial response {ratio:.8f}")
        np.testing.assert_allclose(value,ratio*low_frequency,rtol=1e-9)
    # Distinguish the volume-subtracted curvature force from a flat occupancy fit.
    assert measured(16.,2.) < measured(4.,2.) < measured(1.,2.) < 0
    for energy in (.1,1.,5.):
        eps=.025
        a=1+energy
        _, vecs = np.linalg.eigh([[a*a,a*eps],[a*eps,eps*eps]])
        np.testing.assert_allclose(abs(vecs[0,0])**2/eps**2,1/(a*a+eps*eps))


if __name__=="__main__":
    main()
