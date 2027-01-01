"""Check the four-uniform recoupling packet and localized Fourier projection."""

import numpy as np
from scipy.integrate import quad


def spline(x):
    t = np.abs(x)
    return np.where(t <= .5, 1 - 6*t*t + 6*t**3, 2*np.maximum(0., 1-t)**3)


def packet_overlap(angle, length):
    return (np.sinc(length*angle/(2*np.pi))/np.sinc(angle/(2*np.pi)))**4


def check_packet():
    for length in (3, 12, 59):
        weights = np.ones(length)/length
        probs = np.convolve(np.convolve(weights,weights),np.convolve(weights,weights))
        offsets = np.arange(len(probs))-2*(length-1)
        angle = np.linspace(-2.,2.,41)
        np.testing.assert_allclose(probs @ np.exp(1j*offsets[:,None]*angle),
                                   packet_overlap(angle,length),atol=2e-15)
    for angle in (.3,6.,20.):
        density = 4/3  # converts the peak-one spline into a unit-mass density
        integral = 2*quad(lambda t: density*spline(t)*np.cos(t*angle),0,1,points=[.5])[0]
        np.testing.assert_allclose(integral,np.sinc(angle/(4*np.pi))**4,atol=2e-14)


def check_projection():
    # Two independent spin labels, irrational length tangent, three redundant
    # joins, and phases on either side of the length stationarity equation.
    normal = np.array([1.,np.sqrt(2)])
    tangent = np.array([-normal[1],normal[0]])
    joins = np.array([1., .7, -.5])
    widths = np.array([.8, .7, .6])
    tilt = .20
    def projected(momentum):
        def outer(y):
            def inner(z):
                u = (momentum - joins[1]*y-joins[2]*z)/joins[0]
                return spline(u/widths[0])*spline(z/widths[2])
            cuts = [(momentum-joins[1]*y-b*widths[0])/joins[2] for b in (-1,-.5,0,.5,1)]
            cuts += [-widths[2]/2,0,widths[2]/2]
            value = quad(inner,-widths[2],widths[2],points=[p for p in cuts if abs(p)<widths[2]])[0]
            return spline(y/widths[1])*value
        return quad(outer,-widths[1],widths[1],points=[-widths[1]/2,0,widths[1]/2])[0]
    target = projected(tilt)/projected(0.)
    for spread in (12.,32.,64.):
        labels = np.arange(-int(6*spread),int(6*spread)+1)
        z0,z1 = np.meshgrid(labels+.317,labels-.419,indexing='ij')
        weight = np.exp(-(z0*z0+z1*z1)/(2*spread**2))
        n = normal[0]*z0+normal[1]*z1
        t = tangent[0]*z0+tangent[1]*z1
        for w,d in zip(widths,joins):
            weight *= np.sinc(w*d*n/(4*np.pi))**4
        value = abs(np.sum(weight*np.exp(1j*tilt*n))/weight.sum())
        off = abs(np.sum(weight*np.exp(1j*(tilt*n+.2*t)))/weight.sum())
        print(f'  label width {spread:g}, stationary {value:.8f}, off-stationary {off:.3g}')
        if spread==64:
            assert abs(value-target)<.0004 and off<1e-7
    print(f'  limiting projected spline ratio {target:.8f}')
    for side in (4,8,16,32):
        # Independent joins are the case where the density is an exact product.
        local_deficit = .5/side**2
        result = np.exp(side**4*np.log1p(-6*local_deficit**2+6*local_deficit**3))
        print(f'  {side**4} independent joins, curvature-scaled factor {result:.8f}')
    assert abs(result-np.exp(-1.5))<.001


if __name__ == '__main__':
    check_packet()
    check_projection()
