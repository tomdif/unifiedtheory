"""Mass dependence of half-space charge variance for the original sine Dirac band."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.interpolate import CubicSpline, RectBivariateSpline


def half_chain(mu, offset=0.):
    # The projector has spin trace four. Each Clifford component in P has factor 1/2.
    power = int(np.ceil(np.log2(max(256., 48./mu))))
    size = 2**power
    p = 2*np.pi*np.arange(size)/size
    sine = np.sin(p)+offset
    inv = 1/np.hypot(mu, sine)
    coeff = np.fft.rfft(np.stack((sine*inv, mu*inv)))
    r = np.arange(1, size//2)
    return np.sum(r*np.sum((abs(coeff[:, 1:-1])/size)**2, axis=0))


def integrated_slopes(v):
    vx, vy, vz = v
    masses = np.array([.032, .016, .008, .004])
    logs = np.linspace(np.log(.0035/vx), np.log(1.1*np.hypot(vy,vz)/vx), 390)
    interpolate = CubicSpline(logs, [half_chain(np.exp(z)) for z in logs])
    # Integrate the full square p_y,p_z in [0,pi/2]^2. Cluster radial nodes at the cones.
    radial, wr = leggauss(75)
    h = (1+radial)/2
    angles, wa = leggauss(20)
    slopes = []
    for m in masses:
        total = 0.
        for quadrant in (0,1):
            for phi, weight in zip((angles+1)*np.pi/8+quadrant*np.pi/4, wa*np.pi/8):
                end = (np.pi/2)/max(np.cos(phi), np.sin(phi))
                r = end*h**2
                jac = end*h*r
                square = (vy*np.sin(r*np.cos(phi)))**2+(vz*np.sin(r*np.sin(phi)))**2
                low = .5*np.log(square+m*m)-np.log(vx)
                high = .5*np.log(square+4*m*m)-np.log(vx)
                assert logs[0] <= low.min() and high.max() <= logs[-1]
                total += weight*np.sum(wr*jac*(interpolate(high)-interpolate(low)))
        slopes.append(total*(4/np.pi**2)/(3*m*m))
    observed = -np.diff(slopes)/np.log(2)
    target = 2/(np.pi**3*vy*vz)
    print(f"v={v}: mass-log area coefficients {observed}, target {target:.8f}")
    assert abs(observed[-1]/target-1) < .006
    return observed[-1]


def three_masses_skew():
    # The first row gives axial offsets. Both rows below it mix the tangential momenta.
    frame = np.array([[1.13,.33,-.24], [0.,.93,.17], [0.,-.14,1.17]])
    normal_speed = frame[0, 0]
    tangential = frame[1:, 1:]
    target = 2/(np.pi**3*abs(np.linalg.det(tangential)))
    log_mu = np.linspace(np.log(.0034), np.log(1.7), 240)
    shifts = np.linspace(0., .52, 19)
    values = [[half_chain(np.exp(z), b) for b in shifts] for z in log_mu]
    variance = RectBivariateSpline(log_mu, shifts, values)
    radial, wr = leggauss(80)
    h = (radial+1)/2
    directions, wa = leggauss(20)
    for m in (.016, .008, .004):
        estimate = 0.
        for sign in (1., -1.):
            for sector in (0,1):
                angles = (directions+1)*np.pi/8+sector*np.pi/4
                for phi, weight in zip(angles, wa*np.pi/8):
                    end = np.pi/(2*max(np.cos(phi),np.sin(phi)))
                    r = end*h**2
                    wave = np.stack((np.sin(r*np.cos(phi)),sign*np.sin(r*np.sin(phi))))
                    offset = np.abs(frame[0, 1:] @ wave)/normal_speed
                    transverse2 = np.sum((tangential @ wave)**2, axis=0)
                    combination = np.zeros_like(r)
                    for scale, coefficient in ((4,1), (2,-5), (1,4)):
                        z = .5*np.log(transverse2+(m*scale)**2)-np.log(normal_speed)
                        assert log_mu[0] < min(z) and max(z) < log_mu[-1] and max(offset) < shifts[-1]
                        combination += coefficient*variance.ev(z, offset)
                    estimate += weight*np.sum(wr*end*h*r*combination)
        estimate *= 2/(np.pi**2*12*m**2*np.log(2))
        print(f"Fully skew frame, am={m:g}: three-mass estimate {estimate:.8f}, target {target:.8f}")
    assert abs(estimate/target-1)<.008


if __name__ == "__main__":
    mus = np.array([.08, .04, .02, .01, .005, .0025, .00125])
    slopes = np.diff([half_chain(m) for m in mus])/np.log(2)
    print("Four-component half-chain log slopes", slopes, "target", 2/np.pi**2)
    assert abs(slopes[-1]-2/np.pi**2)<.0001
    one = integrated_slopes((1., .93, 1.17))
    anisotropic = integrated_slopes((1.4, .74, 1.48))
    assert abs(one/anisotropic-(.74*1.48)/(.93*1.17))<.007
    three_masses_skew()
