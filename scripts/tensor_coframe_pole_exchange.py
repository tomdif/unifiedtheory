"""Physical pole weights, Weyl matter exchange and a positive log-coframe test."""
import numpy as np
from scipy.linalg import eigh
from tensor_packet_oblique_spring import phase_average
from tensor_packet_shared_path_spring import wilson_spring
from tensor_weyl_ball_modular import PAULI
from tensor_vacuum_exchange import clock_response


def axial_spring(angle, a):
    plus = np.diag([1., -1., 0.])/np.sqrt(2)
    q = np.array([0., 0., angle])
    return phase_average(q, plus, a, -a**3) + 4*wilson_spring(q, plus)


def real_space_check():
    n = 17
    a, width, nu = 1/n, .11, 2.9
    q = 2*np.pi*np.fft.fftfreq(n)
    shift = np.roll(np.eye(n), 1, axis=0)
    derivative = width**2*(2*np.eye(n)-shift-shift.T)/a**2
    # Fourier inversion of the actual compact-port axial Hessian.
    spring = np.array([axial_spring(k, a) for k in q])
    row = np.fft.ifft(spring+a**4).real/a**2
    physical = np.stack([np.roll(row, i) for i in range(n)])
    mismatch = np.hstack((-derivative, np.eye(n)))
    matrix = np.kron(np.eye(2), physical) + nu**2 * mismatch.T @ mismatch
    energies, states = eigh(matrix)
    probe = np.r_[np.exp(2j*np.pi*2*np.arange(n)/n)/np.sqrt(n), np.zeros(n)]
    weights = abs(states.T @ probe)**2
    omega2 = (a**4+spring[2])/a**2
    d = 4*width**2*np.sin(q[2]/2)**2/a**2
    expected = 1/(1+d*d)
    acoustic = np.isclose(energies, omega2, rtol=2e-11)
    optical = np.isclose(energies, omega2+nu**2*(1+d*d), rtol=2e-11)
    np.testing.assert_allclose([weights[acoustic].sum(), weights[optical].sum()],
                               [expected, 1-expected], atol=3e-11)
    print(f"34-coordinate real-space spring, measured acoustic weight {weights[acoustic].sum():.9f}")


def weyl_exchange():
    for n in (16, 32, 64, 128, 256):
        a, width, mu = 1/n, .04, 1.
        p, t = 3*np.pi*a, 2*np.pi*a
        # The x twist avoids zero energy in the filled Weyl sea.
        h0, h1 = [PAULI[0]*np.sin(p) + sign*PAULI[2]*np.sin(t) for sign in (-1, 1)]
        u0, u1 = eigh(h0)[1][:, -1], eigh(h1)[1][:, -1]
        force = abs(np.vdot(u1, PAULI[0] @ u0))*np.sin(p)/np.sqrt(2)
        np.testing.assert_allclose(force, abs(np.sin(p))/np.sqrt(2), atol=1e-14)
        q = 2*t
        omega2 = (axial_spring(q, a)+a**4)/a**2
        d = width**2*4*np.sin(q/2)**2/a**2
        nu = width/a**2
        lock = np.array([-d, 1.])
        matrix = omega2*np.eye(2)+nu**2*np.outer(lock, lock)
        susceptibility = np.linalg.solve(matrix, [1., 0.])[0]/mu
        # Read both virtual oscillator branches and both possible emitters.
        eig, vec = eigh(matrix)
        vertex = force/a*vec[0]/np.sqrt(2*mu*np.sqrt(eig))
        second_order = -2*np.sum(abs(vertex)**2/np.sqrt(eig))
        np.testing.assert_allclose(second_order, -(force/a)**2*susceptibility, rtol=2e-11)
        bare = -force**2/omega2  # unit strain gain, original spin normalization
        print(f"L={n}: bare TT exchange {bare:.7g}, two-copy exchange {second_order:.7g}")
    limit = -(3*np.pi)**2/(2*(4*np.pi)**2*(1+(width*4*np.pi)**4))
    np.testing.assert_allclose(second_order, limit, rtol=.015)


def local_variance():
    width = .10
    for n in (16, 32, 64, 128):
        a = 1/n
        chord2 = (2*np.sin(np.pi*np.fft.fftfreq(n)))**2
        momenta2 = (chord2[:, None, None] + chord2[None, :, None] + chord2[None, None, :])/a**2
        k2 = momenta2.ravel()[1:]  # fixed homogeneous rod
        d = width**2*k2
        weight = 1/(1+d*d)
        acoustic = np.sum(weight/(2*np.sqrt(k2)))
        optical = np.sum((1-weight)/(2*np.sqrt(k2+(width/a**2)**2*(1+d*d))))
        print(f"L={n}: local acoustic variance {acoustic:.7f}, optical variance {optical:.7f}")
        if n == 16:
            first_acoustic, first_optical = acoustic, optical
    assert abs(acoustic/first_acoustic-1)<.2 and optical<first_optical/3


def causal_and_exponential_checks():
    # Infinite-line kernel periodized on the unit torus; slab derivative probe.
    width, distance = .09, .17
    k = 2*np.pi*np.arange(1, 16001)
    slope = 2*np.sum(k*k*np.cos(k*distance)/(1+(width*k)**4))
    image_dist = abs(distance+np.arange(-14, 15))/(np.sqrt(2)*width)
    image = np.sum(np.exp(-image_dist)*(np.cos(image_dist)-np.sin(image_dist)))
    image /= 2*np.sqrt(2)*width**3
    np.testing.assert_allclose(slope, image, rtol=5e-8)
    early_time = .001
    response = 2*np.sum(k*np.sin(k*early_time)*np.cos(k*distance)/(1+(width*k)**4))
    np.testing.assert_allclose(response/early_time, image, rtol=.0001)
    print(f"Separated axial slabs at distance {distance}: initial slope {slope:.6f}, "
          f"response/time at t={early_time}: {response/early_time:.6f}")

    # The diagonal component of a TT mode has projector weight (1-n_x^2)^2/2.
    # Measure the variance of the growing physical low band and its smeared
    # exponential second-moment lower bound in logarithmic units.
    for radius in (5, 10, 20, 40):
        axis = np.arange(-radius, radius+1)
        i, j, k = np.meshgrid(axis, axis, axis, indexing='ij', sparse=True)
        length = np.sqrt(i*i+j*j+k*k)
        included = (length>0)&(length<=radius)
        length = np.where(included, length, 1.)
        weight = (1-(i/length)**2)**2/2
        var = np.sum(np.where(included, weight/(4*np.pi*length), 0.))
        physical_cutoff = 2*np.pi*radius
        lower = .5*var - 3*np.log(physical_cutoff)  # up to a fixed test-volume factor
        print(f"Low band |m|<={radius}: TT variance {var:.5f}, log norm-squared bound {lower:.4f} + const")
        np.testing.assert_allclose(var/radius**2, 2/15, rtol=.07)
    assert lower>50


def massive_clock_tomography():
    # Six distinct elastic matter preparations at the same spacelike transfer.
    mass, transverse = 1.3, .8
    beams = transverse*np.array([[0, 0], [1, 0], [-1, 0], [0, 1], [0, -1], [1, 1]])
    def tensor(px, py, half_transfer):
        energy = np.sqrt(mass**2+px**2+py**2+half_transfer**2)
        avg = np.array([energy, px, py])
        return (np.outer(avg, avg)+half_transfer**2*np.diag([-1, 1, 1]))/energy
    def beam_matrix(half_transfer):
        fields = [tensor(*p, half_transfer) for p in beams]
        return np.array([t[np.triu_indices(3)] for t in fields]).T
    t = .31
    fields = beam_matrix(t)
    assert np.linalg.matrix_rank(fields) == 6
    assert np.linalg.matrix_rank(beam_matrix(mass/np.sqrt(2)), tol=1e-11) == 5
    pressure = np.array([0., 0., 0., .5, 0., .5])
    density = np.array([1., 0., 0., 0., 0., 0.])
    def action(row, stiffness):
        rho, jx, jy, xx, xy, yy = row
        s = np.array([[xx, xy, 0.], [xy, yy, 0.], [0., 0., 0.]])
        return 2*(2*t)**2*clock_response(np.array([0., 0., 1.]), 2*t, 0., rho,
                                         [jx, jy, 0.], xx+yy, s, stiffness,
                                         return_action=True)
    pure_pressure, pure_density = (np.linalg.solve(fields, v) for v in (pressure, density))
    for stiffness in (12., 120., 1200.):
        forms = np.array([action(row, stiffness) for row in fields.T])
        measured = np.array([[(action(i+j, stiffness)-forms[x]-forms[y])/2
                              for y,j in enumerate(fields.T)] for x,i in enumerate(fields.T)])
        pp = pure_pressure @ measured @ pure_pressure
        dp = pure_density @ measured @ pure_pressure
        np.testing.assert_allclose(pp, (.25+1/6)/stiffness, atol=4e-11)
        np.testing.assert_allclose(dp, .5+.25/stiffness, atol=4e-11)
        print(f"Six massive beams at stiffness {stiffness:g}: pressure-pressure {pp:.9f}, "
              f"density-pressure {dp:.9f}")


if __name__ == '__main__':
    real_space_check()
    weyl_exchange()
    local_variance()
    causal_and_exponential_checks()
    massive_clock_tomography()
