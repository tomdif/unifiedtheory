"""Intrinsic short geodesics on the time-symmetric spatial Schwarzschild slice."""

from math import asin, cos, sin, sqrt

from scipy.integrate import quad
from scipy.optimize import brentq


def half_geodesic(r_min, angle, geom_mass):
    # r = r_min / cos(theta) removes the turning-point root.
    def radial_factor(theta):
        return 1/sqrt(1-2*geom_mass*cos(theta)/r_min)
    phi = quad(radial_factor, 0, angle, epsabs=1e-14)[0]
    length = quad(lambda t: r_min*radial_factor(t)/cos(t)**2, 0, angle,
                  epsabs=1e-14)[0]
    return phi, length


def quartet_defect(radius, step, mass):
    angle = brentq(lambda t: half_geodesic(radius,t,mass)[1]-step,0,.3,
                   xtol=1e-15)
    phi, _ = half_geodesic(radius,angle,mass)
    r_end = radius/cos(angle)
    separation = 2*asin(sin(phi)/sqrt(2))
    turning = brentq(lambda t: half_geodesic(r_end*cos(t),t,mass)[0]-separation/2,
                     0,angle,xtol=1e-15)
    _, length = half_geodesic(r_end*cos(turning),turning,mass)
    return 8*step**2-4*(2*length)**2


if __name__ == "__main__":
    geom_mass, radius = .9, 4.
    expected = 4/3*(2*geom_mass/radius**3)
    estimates = [quartet_defect(radius,h,geom_mass)/h**4 for h in (.2,.1,.05,.025)]
    assert all(0 < x for x in estimates) and abs(estimates[-1]-expected) < 2e-6
    assert abs(quartet_defect(radius,.1,0)) < 1e-14
    print(f"positive four-point defect / h^4: {estimates[0]:.9f} -> {estimates[-1]:.9f}; "
          f"sectional-curvature coefficient {expected:.9f}")
