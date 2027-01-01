"""An onsite rotating Dirac mass. Check static gradient compensation and its temporal cost."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import block_diag, expm
from scipy.integrate import quad

from tensor_dirac_density_gradient import dirac_matrices


ax, ay, az, beta = dirac_matrices()
eta = ax @ ay @ az @ beta
eye = np.eye(4)


def test_finite_ring():
    n = 12
    mass, g = .8, .74
    q = 4*np.pi/n
    momentum = 2*np.pi*np.arange(n)/n
    hopping = np.zeros((4*n,4*n),complex)
    for i in range(n):
        j = (i+1)%n
        left, right = slice(4*i,4*i+4),slice(4*j,4*j+4)
        hopping[left,right] = ax/(2j)
        hopping[right,left] = -ax/(2j)
        hopping[left,left] = .31*ay
    def matrix(amplitude):
        h = amplitude*np.cos(np.arange(n)*q)
        masses = [mass*(beta*np.cos(g*x)+eta*np.sin(g*x)) for x in h]
        return hopping + block_diag(*masses)
    def energy(h):
        levels = np.linalg.eigvalsh(matrix(h))
        return levels[levels<0].sum()/n
    # h=eps cos(qx) has sum |h_q|²=eps²/2.
    eps = .001
    measured = (energy(eps)+energy(-eps)-2*energy(0))/eps**2
    dminus = np.sin(momentum)
    dplus = np.sin(momentum+q)
    eminus = np.sqrt(dminus**2+.31**2+mass**2)
    eplus = np.sqrt(dplus**2+.31**2+mass**2)
    predicted = (mass*g)**2*np.mean((dplus-dminus)**2/(2*eplus*eminus*(eplus+eminus)))
    np.testing.assert_allclose(measured,predicted,rtol=4e-6)
    connection = .5j*g*eta@beta
    U = expm(-1j*connection*.22)
    np.testing.assert_allclose(U@beta@U.conj().T,
                               beta*np.cos(g*.22)+eta*np.sin(g*.22),atol=2e-14)
    # In the rotating orbital basis only gradients remain in the linear drive.
    rng = np.random.default_rng(912)
    for pm, pp in rng.uniform(-2,2,(5,2)):
        dm = ax*np.sin(pm)+ay*.31+mass*beta
        dp = ax*np.sin(pp)+ay*.31+mass*beta
        effective = mass*g*eta - 1j*(dp@connection-connection@dm)
        np.testing.assert_allclose(effective,-1j*(np.sin(pp)-np.sin(pm))*ax@connection,atol=2e-14)
    print(f"Finite ring, exact static cost {predicted:.9f}; energy difference {measured:.9f}")


def continuum_checks():
    mass, t = 1.75, .8
    coupling = np.sqrt(2/3)*t/mass
    vx,vy,vz = 1.12,.87,.93
    jac = vx*vy*vz
    norm = vz**2/(2*np.pi**2*jac)
    def fs(k,mu):
        # Keep the mass-vertex magnitude fixed while varying the spectator mass.
        return norm*(mass*coupling)**2*k*k/(4*(k*k+mu*mu)**1.5)
    smaller,larger = .9,2.1
    delta = quad(lambda k: fs(k,smaller)-fs(k,larger),0,np.inf,epsabs=1e-12)[0]
    expected = t*t*vz**2/(12*np.pi**2*jac)*np.log(larger/smaller)
    np.testing.assert_allclose(delta,expected,rtol=2e-12)

    # Momentum in isotropic rescaled coordinates, physical transfer along z.
    x,weights = leggauss(20)
    q = .49
    for k in (64.,256.,1024.,4096.):
        kinetic = 0.
        for angle,weight in zip(x,weights):
            normal = np.array([np.sqrt(1-angle**2),0.,angle])
            shifts = []
            for sign in (-1.,1.):
                d = k*normal + sign*np.array([0.,0.,vz*q/2])
                H = ax*d[0]+ay*d[1]+az*d[2]+beta*mass
                e = np.sqrt(d@d+mass**2)
                shifts.append((H,e))
            (dm,em),(dp,ep) = shifts
            pneg,ppos = (eye-dm/em)/2,(eye+dp/ep)/2
            vertex = -1j*vz*q*az@(.5j*coupling*eta@beta)
            square = np.linalg.norm(ppos@vertex@pneg)**2
            kinetic += weight/2 * square/(ep+em)**3
        kinetic *= k**3/(2*np.pi**2*jac*q*q)
    prediction = coupling**2*vz**2/(48*np.pi**2*jac)
    np.testing.assert_allclose(kinetic,prediction,rtol=5e-6)
    print(f"Finite stiffness contrast {delta:.9f}; mixed time-space logarithm {kinetic:.9f} "
          f"(predicted {prediction:.9f})")


def check_noncommuting_density():
    # The flavor density exchanges two distinct cone speeds: it commutes with
    # each sign projector while failing to commute with each nonzero hopping.
    v1, v2, t, q = .7, 1.5, .8, .44
    polar, weight = leggauss(32)
    for radius in (4., 16., 64., 256.):
        x = radius*np.sqrt(1-polar**2)
        z = radius*polar
        e1, e2 = np.hypot(x,z+q/2), np.hypot(x,z-q/2)
        # Two occupied-to-empty spin overlaps; rationalize their difference
        # from zero for a stable finite-transfer result.
        cross_sq = x*x*q*q
        dot = x*x+(z+q/2)*(z-q/2)
        spin_overlap = cross_sq/(e1*e2*(e1*e2+dot))
        density = t*t*spin_overlap*(1/(v1*e1+v2*e2)+1/(v2*e1+v1*e2))
        measured = radius**3*(weight@density)/(4*np.pi**2*q*q)
    predicted = t*t/(3*np.pi**2*(v1+v2))
    np.testing.assert_allclose(measured,predicted,rtol=2e-6)
    print(f"Density exchanging two velocities, static slope {-measured:.9f} "
          f"(predicted {-predicted:.9f})")


if __name__ == "__main__":
    test_finite_ring()
    continuum_checks()
    check_noncommuting_density()
