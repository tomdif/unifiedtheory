"""Compare a positive coframe curl readout against independent Levi-Civita curvature."""
import numpy as np
from scipy.linalg import eigh


EPS = np.zeros((3, 3, 3))
for a, b, c in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
    EPS[a, b, c], EPS[a, c, b] = 1, -1


def derivative(values, axis):
    if axis == 2:
        return np.zeros_like(values)
    count = values.shape[axis]
    shape = [1]*values.ndim
    shape[axis] = count
    freq = np.fft.fftfreq(count, 1/count).reshape(shape)
    return np.fft.ifft(1j*freq*np.fft.fft(values, axis=axis), axis=axis).real


def diagnostic(e, return_fields=False):
    det = np.linalg.det(e)
    inv = np.linalg.inv(e)
    q = e.swapaxes(-1, -2) @ e
    inverse = np.linalg.inv(q)
    dq = np.stack([derivative(q, a) for a in range(3)], axis=-3)
    lowered = (dq + dq.swapaxes(-3, -2) - np.moveaxis(dq, -3, -1))/2
    gamma = np.einsum("...kl,...ijl->...kij", inverse, lowered)
    trace = np.einsum("...kik->...i", gamma)
    ricci = np.einsum("...l,...lij->...ij", trace, gamma)-np.einsum(
        "...kjl,...lik->...ij", gamma, gamma)
    for i in range(3):
        ricci += derivative(gamma[..., i, :, :], i)
        ricci[..., :, i] -= derivative(trace, i)
    scalar = np.einsum("...ij,...ij->...", inverse, ricci)
    de = np.stack([derivative(e, a) for a in range(3)], axis=-3)
    curl = np.einsum("kij,...iaj->...ak", EPS, de)
    twist = (curl @ e.swapaxes(-1, -2))/det[..., None, None]
    tr = np.trace(twist, axis1=-2, axis2=-1)
    symmetric = (twist+twist.swapaxes(-1, -2))/2-tr[..., None, None]*np.eye(3)/3
    skew = (twist-twist.swapaxes(-1, -2))/2
    selected = np.sum(symmetric**2, axis=(-2, -1))
    discarded = np.sum(skew**2, axis=(-2, -1))+tr**2/6
    frame_vector = -np.einsum("iad,...ad->...i", EPS, twist)
    vector = np.einsum("...ia,...a->...i", inv, frame_vector)
    divergence = sum(derivative(det*vector[..., i], i) for i in range(3))/det
    error = np.max(abs(scalar+selected-discarded-2*divergence))
    if return_fields:
        return scalar, twist
    return np.mean(-scalar*det), np.mean(selected*det), np.mean(discarded*det), error


def check():
    grid = np.arange(36)*2*np.pi/36
    x, y = np.meshgrid(grid, grid, indexing="ij")
    n = np.array([1., -1., 0.])/np.sqrt(2)
    wave = (np.cos(x)[..., None, None]*np.diag([0., 1., -1.])
            + np.cos(y)[..., None, None]*np.diag([1., 0., -1.])
            + np.cos(x+y)[..., None, None]*(np.outer(n, n)-np.diag([0., 0., 1.])))
    values, vectors = np.linalg.eigh(wave)

    def coframe(a):
        return (vectors*np.exp(.5*a*values)[..., None, :]) @ vectors.swapaxes(-1, -2)

    defects, cubics = [], []
    for a in (.16, .08, .04):
        pos, neg = [diagnostic(coframe(s)) for s in (a, -a)]
        assert max(pos[3], neg[3]) < 4e-12
        assert abs(pos[1]-pos[0]-pos[2]) < 2e-15
        defects.append(pos[2]/a**4)
        cubics.append((np.array(pos[:2])-np.array(neg[:2]))/(2*a**3))
    assert min(defects) > .001 and max(defects)/min(defects) < 1.12
    assert min(abs(cubics[-1])) > .01 and abs(cubics[-1][0]-cubics[-1][1]) < .0005
    print("TT quartic excess divided by amplitude^4", np.array(defects))
    print("Odd cubic estimates from Ricci and the positive coframe reading", np.array(cubics))

    # A rotated, conformally rescaled, curved frame tests the pointwise
    # divergence and trace terms separately from the integrated TT result.
    angle = .31*np.sin(x+y)
    rot = np.zeros_like(wave)
    rot[..., 0, 0] = rot[..., 1, 1] = np.cos(angle)
    rot[..., 1, 0], rot[..., 0, 1], rot[..., 2, 2] = np.sin(angle), -np.sin(angle), 1.
    generic = (rot @ coframe(.19))*np.exp(.12*np.cos(x-2*y))[..., None, None]
    measured = diagnostic(generic)
    assert measured[2] > .01 and measured[3] < 5e-11
    print(f"Nonlinear rotated-frame pointwise Ricci identity error {measured[3]:.3g}")

    # e=dX for a periodic shear of coordinates; derivative of its row
    # covectors is zero although its metric has nonconstant entries.
    exact = np.broadcast_to(np.eye(3), wave.shape).copy()
    exact[..., 0, 1] = .35*np.cos(y)
    flat = diagnostic(exact)
    assert max(abs(np.array(flat))) < 1e-12


def lattice_pin(e, h):
    volume = np.linalg.det(e)
    de = np.stack([(np.roll(e, -1, axis=i)-e)/h if i < 2 else np.zeros_like(e)
                   for i in range(3)], axis=-3)
    curl = np.einsum("kij,...iaj->...ak", EPS, de)
    raw = curl @ e.swapaxes(-1, -2)
    tensor = (raw+raw.swapaxes(-1, -2))/2-np.trace(
        raw, axis1=-1, axis2=-2)[..., None, None]*np.eye(3)/3
    x_sq = h*h*np.sum(tensor**2, axis=(-2, -1))/volume
    # 1-1/sqrt(1+x^2) via a cancellation-free form.
    root = np.sqrt(1+x_sq)
    return x_sq/(root*(root+1))


def joint_check():
    grid = np.arange(32)*2*np.pi/32
    x, y = np.meshgrid(grid, grid, indexing="ij")
    phi = .2*np.cos(x)
    conformal = np.exp(phi)[..., None, None]*np.eye(3)
    assert np.max(lattice_pin(conformal, grid[1])) == 0.
    reference_at_origin = 2*.2*np.exp(-.4)
    assert reference_at_origin > .26
    print(f"Exact conformal spin energy zero, Einstein G_00 at its crest {reference_at_origin:.8f}")

    # Independent six-state diagonalization for the absolute comparison-pin energy.
    candidate = np.r_[1., [.12, -.19, .23, .08, -.11]]
    candidate /= np.linalg.norm(candidate)
    pin = 2*np.eye(6)-np.diag([1., 0., 0., 0., 0., 0.])-np.outer(candidate, candidate)
    assert abs(np.linalg.eigvalsh(pin)[0]-(1-candidate[0])) < 1e-15

    # Time-dependent shape spin (gap 1) and comparison spin (gap 2J).
    # The TT coordinate is normalized in a proper orthonormal frame.
    gain, bare_mass, k = .65, .0001, .004
    speeds = []
    for strain in (.3, -.3, 0.):
        p = 2*np.sin(k/2)*np.exp(-strain)
        gram = 1/8
        t_port = p/2
        gaps = np.array([1., 2*gain])
        slopes = np.array([np.sqrt(gram), gain*t_port])
        force = np.diag(np.r_[2*gram+2*gain*t_port**2, gaps**2])
        force[0, 1:] = force[1:, 0] = -np.sqrt(2*gaps)*slopes
        z = eigh(force, np.diag([bare_mass, 1., 1.]), eigvals_only=True)[0]
        speed = np.sqrt(z)/k
        matter_delta = 1+gain*p**2
        speed_matter = np.sqrt(matter_delta*(matter_delta-1))/k
        assert abs(speed/speed_matter-1) < .0004
        speeds.append(speed)
    assert abs(speeds[0]/speeds[1]-np.exp(-.6)) < 2e-5
    print(f"Sheared TT speed ratio from joint spin dynamics {speeds[0]/speeds[1]:.8f}")


def irreducible(t):
    trace = np.einsum("...aac->...c", t)
    identity = np.eye(t.shape[-1])
    vector = (np.einsum("ab,...c->...abc", identity, trace)-
              np.einsum("ac,...b->...abc", identity, trace))/(len(identity)-1)
    axial = (t+np.moveaxis(t, -1, -3)+np.moveaxis(t, -3, -1))/3
    rest = t-vector-axial
    return np.stack([np.sum(part**2, axis=(-1, -2, -3)) for part in (rest, axial, vector)], axis=-1)


def clock_channels(e, clock, h=None):
    if h is None:
        diff = derivative
    else:
        def diff(field, axis):
            if axis == 2:
                return np.zeros_like(field)
            return (np.roll(field, -1, axis=axis)-field)/h
    de = np.stack([diff(e, i) for i in range(3)], axis=-3)
    inv = np.linalg.inv(e)
    t = np.zeros((*clock.shape, 4, 4, 4))
    t[..., 1:, 1:, 1:] = np.einsum("...ib,...jc,...iaj->...abc", inv, inv,
                                      de-de.swapaxes(-3, -1))
    clock_grad = np.stack([diff(clock, i) for i in range(3)], axis=-1)/clock[..., None]
    t[..., 0, 1:, 0] = np.einsum("...ia,...i->...a", inv, clock_grad)
    t[..., 0, 0, 1:] = -t[..., 0, 1:, 0]
    norms = irreducible(t)
    measure = clock*np.linalg.det(e)
    if h is None:
        return np.mean(measure*(norms[..., 0]/2-norms[..., 1]/4-norms[..., 2]))
    # Exact finite energies with gaps J, 4J and J for the three detectors.
    u, a, v = np.moveaxis(norms*(h*h*measure[..., None]/2), -1, 0)
    root = np.sqrt(1+u)
    plus = u/(root*(1+root))
    axial = -2*a/(4+np.sqrt(16+4*a))
    vector = -2*v/(1+np.sqrt(1+4*v))
    return 2*np.mean(plus+axial+vector)/h**2


def signed_check():
    for derivative_axis, expected in [(2, [4/3, 8/3, 0.]), (0, [4/3, 0., 2/3])]:
        rotation = np.zeros((4, 4))
        rotation[0, 1], rotation[1, 0] = 1, -1
        jet = np.zeros((4, 4, 4))
        jet[:, derivative_axis, :] = rotation
        tested = irreducible(jet-jet.swapaxes(1, 2))
        np.testing.assert_allclose(tested, expected, atol=1e-14)
    errors = []
    for count in (24, 48, 96):
        x, y = np.meshgrid(np.arange(count)*2*np.pi/count, np.arange(count)*2*np.pi/count, indexing="ij")
        e = np.broadcast_to(np.eye(3), (*x.shape, 3, 3)).copy()
        e[..., 0, 0] = np.exp(.22*np.cos(x-2*y))
        e[..., 1, 1] = np.exp(-.16*np.sin(x+y))
        e[..., 0, 2] = .15*np.sin(y)
        clock = np.exp(.21*np.cos(x-2*y)+.06*np.cos(y))
        scalar, _ = diagnostic(e, True)
        reference = -np.mean(clock*np.linalg.det(e)*scalar)
        energy = clock_channels(e, clock)
        assert abs(energy-reference) < 3e-11 and abs(reference) > .01
        direction = .6*np.cos(x-2*y)+.3*np.sin(x+y)
        shift = .001
        derivative_clock = (clock_channels(e, clock+shift*direction)-
                            clock_channels(e, clock-shift*direction))/(2*shift)
        assert abs(derivative_clock+np.mean(direction*np.linalg.det(e)*scalar)) < 1e-10
        discrete = clock_channels(e, clock, 2*np.pi/count)
        errors.append(abs(discrete-reference))
    assert errors[-1] < .57*errors[1] < .57**2*errors[0]
    print(f"Signed vacuum curvature {energy:.9f}, lapse derivative {derivative_clock:.9f}")
    print("Exact finite-spin lattice energy errors", np.array(errors))


if __name__ == "__main__":
    check()
    joint_check()
    signed_check()
