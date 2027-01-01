"""Time resolution of a scalar lattice lapse and autonomous positive-energy pointer."""

import numpy as np
from scipy.integrate import quad


VOLUME = (2*np.pi)**3
COEFFICIENT = 1/(240*np.pi**2)  # hbar=1; variance per unit volume


def direct_spherical_spectrum(q, energy, improvement):
    """Polar integration in the lab; angular delta supplies the Jacobian below."""
    if energy <= q:
        return 0.

    def radial(k):
        l = energy-k
        cosine = (k*k + q*q - l*l)/(2*k*q)
        numerator = k*l + k*q*cosine - k*k - 2*improvement*q*q
        return 2*np.pi*numerator**2/q

    return quad(radial, (energy-q)/2, (energy+q)/2)[0] / (8*VOLUME)


def check_transverse_fields():
    def polarizations(n, tangent):
        transverse = np.cross(n, tangent)
        electric = np.stack((tangent, transverse))
        magnetic = np.cross(n, electric)
        plus = (np.outer(tangent, tangent)-np.outer(transverse, transverse))/np.sqrt(2)
        cross = (np.outer(tangent, transverse)+np.outer(transverse, tangent))/np.sqrt(2)
        return electric, magnetic, np.stack((plus.ravel(), cross.ravel()))

    electric, magnetic, tt = polarizations([0, 0, 1], np.array([1., 0., 0.]))
    for z in (-.98, -.41, 0., .37, .99):
        s = np.sqrt(1-z*z)
        e, b, projected = polarizations([s, 0, z], np.array([z, 0., -s]))
        np.testing.assert_allclose(electric@e.T + magnetic@b.T, (1+z)*np.eye(2), atol=3e-16)
        np.testing.assert_allclose(np.sum((tt@projected.T)**2), (1+6*z*z+z**4)/4)
    def ratio(energy):
        def integrand(mu):
            z = 1-2*(energy**2-1)/(energy**2-mu**2)
            return (1-mu**2)**2 * (1+6*z*z+z**4)/4
        return 15/16 * quad(integrand, -1., 1.)[0]
    values = [ratio(e) for e in (1.5, 3., 10., 100.)]
    print("TT / scalar density at frequency ratios 1.5,3,10,100:", values)
    assert min(values) >= .25 and abs(values[-1]-2) < .001


def lattice_response(n, q, time):
    """Midpoint bond, actual free normal frequencies, sine dispersion, all pairs."""
    a = 2*np.pi/n
    modes = np.arange(-(n//2), n//2+1)
    transverse = 2/a*np.sin(a*modes/2)
    transverse_sq = transverse[:, None]**2 + transverse[None, :]**2
    result = np.zeros_like(time)
    virtual = 0.
    for k in modes:
        u, v = 2/a*np.sin(a*np.array([k,k-q])/2)
        wk, wj = np.sqrt(u*u+transverse_sq), np.sqrt(v*v+transverse_sq)
        # Rationalize the small midpoint difference rather than subtracting O(k²) terms.
        difference = u-v
        ratio = np.divide(u+v, wk+wj, out=np.zeros_like(wk), where=(wk+wj>0))
        numerator = difference**2 * (1-ratio**2)/2
        norm = wk*wj
        pair = np.divide(numerator**2, norm, out=np.zeros_like(wk), where=(norm>0))
        total_frequency = wk+wj
        for i, width in enumerate(time):
            result[i] += np.sum(pair*np.exp(-(width*total_frequency)**2))
        virtual -= np.sum(pair/(.7+total_frequency))
    return result/(8*VOLUME), virtual/(8*VOLUME)


def check_lattice():
    q = 1
    limit = COEFFICIENT*q**4*np.sqrt(np.pi)/2
    joint_errors = []
    virtual_readings = []
    labels = np.arange(-24, 25)
    kx, ky, kz = np.meshgrid(labels, labels, labels, indexing="ij")
    k = np.sqrt(kx**2+ky**2+kz**2)
    j = np.sqrt((kx-q)**2+ky**2+kz**2)
    good = k*j > 0
    numerator = (k*j - (kx*(kx-q)+ky**2+kz**2))[good]
    torus = .25*np.sum(numerator**2/(k*j)[good]*np.exp(-(.25*(k+j)[good])**2))/(8*VOLUME)
    for n in (31, 63, 127, 191):
        a = 2*np.pi/n
        times = np.array([.25, .27*np.sqrt(a)])
        variances, virtual = lattice_response(n, q, times)
        scaled = times*variances
        virtual_readings.append((n, virtual))
        joint_errors.append(abs(scaled[-1]/limit-1))
        print(f"n={n}, simultaneous T={times[-1]:.5f}, "
              f"T Var / universal limit={scaled[-1]/limit:.6f}; "
              f"fixed-T torus result={scaled[0]:.8f}, "
              f"fixed-T torus continuum={torus:.8f}")
    assert joint_errors[-1] < .15 and joint_errors[-1] < joint_errors[0]
    np.testing.assert_allclose(scaled[0], torus, rtol=.001)
    for (smaller, x), (larger, y) in zip(virtual_readings, virtual_readings[1:]):
        slope = -(y-x)/np.log(larger/smaller)/COEFFICIENT
        print(f"Native virtual loop {smaller} to {larger}, measured / predicted log slope {slope:.6f}")
    assert abs(slope-1) < .04


def check_autonomous_pointer():
    mass, q = 1., 1.
    lower, upper = 1.6, 2.8
    # Unit-normalized flat momentum density. The bounded spatial switch is a
    # Gaussian of integral one and its squared Fourier modulus is exp(-d²/2).
    def switch_squared(d):
        return np.exp(-d*d/2)

    def momentum_outer(p):
        bound = np.sqrt(p*p-2*mass*q)
        return mass/p*quad(lambda final: switch_squared(final-p), -bound, bound)[0]/(upper-lower)
    target = quad(momentum_outer, lower, upper)[0]

    def energy_outer(energy):
        pmin = np.sqrt(max(0., lower**2-2*mass*energy))
        pmax = np.sqrt(max(0., upper**2-2*mass*energy))
        def outgoing(positive):
            incoming = np.sqrt(positive**2+2*mass*energy)
            return (mass/incoming)**2*(switch_squared(positive-incoming) +
                                        switch_squared(-positive-incoming))/(upper-lower)
        return quad(outgoing, pmin, pmax)[0]
    measured = quad(energy_outer, q, upper**2/(2*mass), points=[lower**2/(2*mass)])[0]
    np.testing.assert_allclose(measured, target, rtol=1e-8)
    assert 0 < measured < 2*mass
    print("Inclusive static-pointer response / scalar spectral density by energy and "
          f"by incoming momentum: {measured:.9f}, {target:.9f}; energy ceiling {upper**2/(2*mass):.3f}")

    # A wavepacket after multiplication by g has arbitrary intermediate kinetic
    # energy. Use a normalized Gaussian momentum distribution for this vector.
    def density(p):
        return np.exp(-p*p)/np.sqrt(np.pi)
    offset = .7
    def subtracted(cutoff):
        def virtual_integral(p):
            intermediate = p*p/(2*mass)+offset
            integral = quad(lambda e: -1/(e+intermediate), q, cutoff)[0]
            return density(p)*(integral+np.log(cutoff))
        return quad(virtual_integral, -8, 8)[0]
    finite = quad(lambda p: density(p)*np.log(q+p*p/(2*mass)+offset), -8, 8)[0]
    for cutoff in (10., 100., 1000.):
        measured = subtracted(cutoff)
        print(f"Vacuum pointer loop after calibration, cutoff {cutoff:g}: {measured:.8f}, "
              f"limiting value {finite:.8f}")
    assert abs(measured-finite) < .0011


def check_repeated_pair_returns():
    # A six-site periodic pointer: multiplication by g does not commute with K.
    size, c, threshold, reference, rate = 6, 2., 1., .7, .85
    eye = np.eye(size)
    kinetic = eye - .5*(np.roll(eye, 1, axis=0)+np.roll(eye,-1,axis=0))
    switch = np.diag([0., .15, .8, 1., .3, .02])
    eigen, modes = np.linalg.eigh(kinetic)
    def function(values):
        return (modes*values) @ modes.T
    shifted = kinetic + c*eye
    limiting = shifted + rate*switch @ function(np.log((threshold+eigen+c)/reference)) @ switch
    inverse = np.linalg.inv(limiting)
    labels, weights = np.polynomial.legendre.leggauss(45)
    for cutoff in (8., 25., 80.):
        energies = (cutoff-threshold)*(labels+1)/2 + threshold
        weights_cut = weights*(cutoff-threshold)/2
        full = np.kron(np.eye(len(energies)+1), shifted)
        full[:size,:size] += rate*np.log(cutoff/reference)*switch@switch
        for i,(energy,weight) in enumerate(zip(energies, weights_cut)):
            block = slice((i+1)*size,(i+2)*size)
            full[block,block] += energy*eye
            full[:size,block] = full[block,:size] = np.sqrt(rate*weight)*switch
        rhs = np.zeros((len(full),size))
        rhs[:size] = eye
        measured = np.linalg.solve(full,rhs)[:size]
        correction = rate*switch @ function(np.log1p((eigen+c)/cutoff)) @ switch
        np.testing.assert_allclose(measured, np.linalg.inv(limiting-correction), atol=2e-10)
        print(f"Repeated pair returns, cutoff {cutoff:g}, vacuum resolvent error "
              f"{np.linalg.norm(measured-inverse,ord=2):.7f}")


if __name__ == '__main__':
    for xi in (0., 1/6, .31):
        expected = COEFFICIENT * (1-10*xi+30*xi**2)
        results = [direct_spherical_spectrum(1., e, xi) for e in (1.01, 2.5, 9., 28.)]
        np.testing.assert_allclose(results, expected, rtol=1e-10)
        print(f"Improvement {xi:.6f}, vacuum density at four energies = {results}")
    check_transverse_fields()
    check_lattice()
    check_autonomous_pointer()
    check_repeated_pair_returns()
