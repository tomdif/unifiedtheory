"""Spatial and lapse responses of the massive two-band curvature detector in 3D."""

from math import atan, pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def momentum_quadrature(order):
    """Axially symmetric integral d³p/(2π)³ on the whole momentum space."""
    nodes, weights = leggauss(order)
    radius = ((1 + nodes) / (1 - nodes))[:, None]
    jacobian = 2 / (1 - nodes)**2
    measure = (weights * jacobian)[:, None] * radius**2 * weights[None, :] / (4*pi**2)
    return radius, nodes[None, :], measure


def transfer(x):
    if x == 0:
        return 1.
    return 1.5 / x**2 * (atan(x)/x - 1/(1+x**2))


def curvature_response():
    # Directly differentiate Tr N(A+m²)^−2 on flat half-densities.
    # General metric vertices split the longitudinal and transverse entries.
    p, mu, measure = momentum_quadrature(120)
    g = 1 / (1+p**2)
    volume = 1/(16*pi)
    measured = {}
    for k in (.25, 1., 2., 4.):
        along = p*mu
        shifted = 1 / (1+p**2+2*k*along+k**2)
        variation = g*shifted*(g+shifted)
        longitudinal = np.sum(measure*variation*(along*(along+k)+k**2/4))
        transverse = np.sum(measure*variation*(p**2*(1-mu**2)/2+k**2/4))
        gain = (transverse-volume)*96*pi/k**2
        np.testing.assert_allclose(longitudinal, volume, atol=3e-13)
        np.testing.assert_allclose(gain, transfer(k/2), atol=2e-11)
        measured[k] = gain
        print(f"|k|/m={k:g}, spatial curvature gain {gain:.9f}")

    # Unit Fourier modes k=(1,0,0), l=(0,2,0).
    # e,z are both transverse to k+l. Every symmetrized gradient has zero TT contraction.
    k = np.array([1., 0., 0.])
    ell = np.array([0., 2., 0.])
    e = np.array([2., -1., 0.])/sqrt(5)
    z = np.array([0., 0., 1.])
    tt = np.outer(e, e) - np.outer(z, z)
    np.testing.assert_allclose(tt @ (k+ell), 0., atol=1e-14)
    result = tt @ (measured[1.]*np.outer(k,k) - measured[2.]*np.outer(ell,ell))
    leakage = np.trace(result)
    np.testing.assert_allclose(leakage, .8*(transfer(.5)-transfer(1.)), atol=1e-12)
    print(f"Transverse-traceless component of the normalized two-lapse strain {leakage:.9f}")


def relaxed_response(mass, k, balanced, eta=.5, curvature=1., order=96):
    """Sum all exact interband transitions of {N,K}/2 in the filled ground state."""
    r, mu, measure = momentum_quadrature(order)
    step = k/mass
    norm2 = r*r
    shifted_norm2 = norm2 + 2*step*r*mu + step**2
    d = (1+norm2)**2
    shifted_d = (1+shifted_norm2)**2
    delta_d = (2*step*r*mu+step**2)*(2+norm2+shifted_norm2)
    coupling = sqrt(96*pi*curvature) * mass**(-2.5)  # physical g divided by m⁴
    gap = np.hypot(d, 2*coupling)/2
    shifted_gap = np.hypot(shifted_d, 2*coupling)/2
    gap_difference = delta_d*(shifted_d+d)/(4*(shifted_gap+gap))
    angle_difference = np.arctan2(2*coupling*delta_d, d*shifted_d+4*coupling**2)/2
    if balanced:
        energy_sum = gap_difference
        excitation = shifted_gap+gap
    else:
        energy_sum = (shifted_d+d)/2 - 2*eta + gap_difference
        excitation = shifted_d + coupling**2/(shifted_gap+shifted_d/2) + coupling**2/(gap+d/2)
    vertex = energy_sum*np.sin(angle_difference)/2
    return mass**7 * np.sum(measure*vertex**2/excitation)


def check_energy_placement():
    k = 1.
    eta = .5
    expected_original = 2-1.5*eta+9*eta**2/16
    for mass in (8., 16., 32., 64.):
        original = relaxed_response(mass,k,False,eta)/k**2
        balanced = relaxed_response(mass,k,True)*mass**2/k**4
        print(f"m={mass:g}, static lapse response/k² {original:.9f}, "
              f"balanced response × m²/k⁴ {balanced:.9f}")
    np.testing.assert_allclose(original, expected_original, rtol=.001)
    np.testing.assert_allclose(balanced, .9, rtol=.001)

    # Finite matrix validation of the energy-sum-times-overlap vertex.
    # Compare its spectral perturbation against diagonalizing the perturbed filled sea.
    d = np.array([4., 9., 17.])
    eye = np.eye(len(d))
    profile = np.array([[0., 1., .2], [1., 0., .4], [.2, .4, 0.]])
    lapse = np.kron(np.eye(2),profile)
    coupling = .35
    for balanced in (False,True):
        center = 0*d if balanced else d/2-.75
        h = np.block([[np.diag(center+d/2),coupling*eye],
                      [coupling*eye,np.diag(center-d/2)]])
        levels, basis = np.linalg.eigh(h)
        vertex = (h@lapse+lapse@h)/2
        block = (basis.T @ vertex @ basis)[3:,:3]
        spectral = -np.sum(block**2/(levels[3:,None]-levels[None,:3]))
        def ground(s):
            return np.linalg.eigvalsh(h+s*vertex)[:3].sum()
        eps = .002
        direct = (ground(eps)-2*ground(0)+ground(-eps))/(2*eps**2)
        np.testing.assert_allclose(direct,spectral,rtol=3e-5,atol=1e-9)


def check_moving_vacuum():
    # Coefficient of Tr[(δP_-)K[N]], including the changes of eigenvectors
    # at both momenta. Test distinct metric tensors perpendicular/parallel to k.
    r, mu, measure = momentum_quadrature(100)
    for mass in (8.,16.,32.,64.):
        step = 1/mass
        momentum_difference = 2*step*r*mu+step**2
        b = 1+r*r
        other = b+momentum_difference
        d, shifted_d = b**2, other**2
        coupling = sqrt(96*pi)*mass**(-2.5)
        s, shifted_s = np.hypot(d,2*coupling)/2, np.hypot(shifted_d,2*coupling)/2
        divided_energy = (b+other)*(d+shifted_d)/(4*(s+shifted_s))
        twice_angle = np.arctan2(2*coupling*momentum_difference*(b+other),
                                 d*shifted_d+4*coupling**2)
        kernel = mass**7 * divided_energy*np.sin(twice_angle/2)**2
        vertices = np.array([r*r*(1-mu**2)/2 + step**2/4,
                             r*mu*(r*mu+step) + step**2/4])
        response = (measure*kernel*vertices).sum(axis=(1,2))
        # Symmetric Gaussian pulse τ=m^(-7/2), so τ m⁴=√m.
        pulse = np.exp(-mass*(s+shifted_s)**2/2)
        filtered = (measure*kernel*vertices*pulse).sum(axis=(1,2))
        print(f"m={mass:g}, missing transverse/longitudinal forces {response}, "
              f"after short pulse {filtered}")
    np.testing.assert_allclose(response, [1.,3.],rtol=.0005)
    assert np.max(abs(filtered)) < 1e-12

    # Independent six-level experiment. Differentiate the occupied projector
    # by diagonalizing two perturbed real Laplacians, with a nondiagonal lapse.
    a = np.diag([.2,1.,2.3])
    variation = np.array([[.4,.3,-.2],[.3,0.,.6],[-.2,.6,-.1]])
    n = np.array([[1.,.4,0.],[.4,.5,.2],[0.,.2,.8]])
    lapse = np.kron(np.eye(2),n)
    g = .8
    def occupied(x):
        b = x+np.eye(3)
        d = b@b
        k = np.block([[d/2,g*np.eye(3)],[g*np.eye(3),-d/2]])
        _, u = np.linalg.eigh(k)
        return u[:,:3]@u[:,:3].T,k
    projector,k = occupied(a)
    eps = 1e-5
    dp = (occupied(a+eps*variation)[0]-occupied(a-eps*variation)[0])/(2*eps)
    kn = (lapse@k+k@lapse)/2
    eigen = np.diag(a)
    d = (1+eigen)**2
    s = np.hypot(d,2*g)/2
    theta = np.arctan2(2*g,d)/2
    ii,jj = np.where(~np.eye(3,dtype=bool))
    expected = -np.sum(variation[ii,jj]*n[jj,ii]*(s[ii]-s[jj])/
                       (eigen[ii]-eigen[jj])*np.sin(theta[ii]-theta[jj])**2)
    assert abs(expected)>.001
    np.testing.assert_allclose(np.trace(dp@kn),expected,atol=2e-10)
    complement = np.eye(6)-projector
    pinched = projector@kn@projector+complement@kn@complement
    assert abs(np.trace(dp@pinched))<2e-10


def check_finite_range_lapse():
    """One spatial Fourier component on the full three-dimensional cubic mesh."""
    from scipy.fft import dct
    from numpy.polynomial.chebyshev import chebval

    side, mass = 56, 8.
    spacing = 2*pi/side
    upper = 12/spacing**2
    line = 4*np.sin(pi*np.arange(side)/side)**2/spacing**2
    a = line[:,None,None]+line[None,:,None]+line[None,None,:]
    d = (a+mass**2)**2
    coupling = sqrt(96*pi*mass**3)
    band = np.hypot(d,2*coupling)
    theta = np.arctan2(2*coupling,d)/2
    def shifted(values):
        return np.roll(values, (1,2,0), axis=(0,1,2))
    offdiag = (band-shifted(band))*np.sin(theta-shifted(theta))/4
    original = np.linalg.norm(offdiag)
    samples = 512
    nodes = np.cos(pi*(np.arange(samples)+.5)/samples)
    spectral = upper*(nodes+1)/2
    coeff = dct(1/np.hypot((spectral+mass**2)**2,2*coupling),type=2)/samples
    coeff[0] /= 2
    errors = []
    for degree in (12,24,48):
        eigen_sign = band*chebval(2*a/upper-1,coeff[:degree+1])
        sign_error = np.max(abs(eigen_sign-1))
        relative = np.linalg.norm(offdiag*(1-(eigen_sign+shifted(eigen_sign))**2/4))/original
        assert relative <= 2*sign_error+sign_error**2+1e-15
        errors.append(relative)
        print(f"Polynomial degree {degree}, local clock interband leakage / bare {relative:.3g}")
    assert errors[-1] < 1e-7 and errors[-1] < errors[1] < errors[0]


def check_temporal_stiffness():
    r, mu, measure = momentum_quadrature(96)
    # Average (pᵀhp)^2 over the azimuth: h=I or diag(1,−1,0).
    contractions = np.array([r**4*np.ones_like(mu), r**4*(1-mu**2)**2/2])
    for mass in (8.,16.,32.,64.):
        g = sqrt(96*pi*mass**3)
        b = mass**2*(1+r**2)
        gap = np.hypot(b**2,2*g)
        # |<+|δK|−>|² for δA=−pᵀh p, omitting that last squared factor.
        stress_vertex2 = (2*g*b/gap)**2
        # Difference of the imaginary-frequency and static response divided
        # by frequency², at frequency one (the units of the slow clock).
        integrand = mass**7 * stress_vertex2 / (gap*(gap**2+1))
        scaled = mass**6*(measure*integrand*contractions).sum(axis=(1,2))
        print(f"m={mass:g}, temporal stiffness × m⁶ (trace, shear) {scaled}")
    np.testing.assert_allclose(scaled,[15/64,4/64],rtol=3e-6)


if __name__ == "__main__":
    curvature_response()
    check_energy_placement()
    check_moving_vacuum()
    check_finite_range_lapse()
    check_temporal_stiffness()
